# ssz_serialization
# Copyright (c) 2018-2026 Status Research & Development GmbH
# Licensed and distributed under either of
#   * MIT license (license terms in the root directory or at https://opensource.org/licenses/MIT).
#   * Apache v2 license (license terms in the root directory or at https://www.apache.org/licenses/LICENSE-2.0).
# at your option. This file may not be copied, modified, or distributed except according to those terms.

{.push raises: [].}

import
  std/[enumutils, sequtils, typetraits, strformat],
  stew/shims/macros, stew/[assign2, byteutils, bitops2, objects],
  results,
  stint,
  nimcrypto/hash,
  serialization/[case_objects, object_serialization, errors],
  faststreams/textio,
  json_serialization,
  "."/bitseqs

export stint, bitseqs, json_serialization

const
  offsetSize* = 4
  bytesPerChunk* = 32
  bitsPerChunk* = bytesPerChunk * 8

type
  GeneralizedIndex* = uint64

  UintN* = SomeUnsignedInt|UInt128|UInt256
  BasicType* = bool|UintN

  Limit* = int64

  Digest* = MDigest[32 * 8]

template sszActiveFields*(_: openArray[int]) {.pragma.}

template isProgressiveContainer*(T: typedesc): bool =
  T.hasCustomPragmaFixed(sszActiveFields)

func activeFields*(T: typedesc): BitArray[256] {.compileTime.} =
  static: doAssert isProgressiveContainer(T)
  const activeFields = T.getCustomPragmaFixed(sszActiveFields)
  doAssert activeFields.len > 0 and activeFields[^1] == 1
  doAssert activeFields.allIt it in [0, 1]
  doAssert activeFields.countIt(it == 1) == T.totalSerializedFields
  doAssert activeFields.len <= 256
  let res = block:
    var res: BitArray[256]
    for i, it in activeFields:
      res[i] = it != 0
    res
  res

func isUnion(fields: seq[FieldDescription]): bool =
  if fields.len == 0 or not fields[0].isDiscriminator:
    return false  # Not a case object, or fields before the case
  var branch: NimNode
  for i in 1 ..< fields.len:
    let field = fields[i]
    if field.caseField == nil:
      return false  # Fields after the case
    if field.isDiscriminator:
      return false  # Nested case discriminator
    if field.caseBranch == branch:
      return false  # Multiple fields in the same branch
    branch = field.caseBranch
  true

func isUnion*[T](t: typedesc[T]): bool {.compileTime.} =
  ## Indicate if `T` refers to a tagged SSZ union with a
  ## single selector field of which each value refers to up to one data field
  when T is object:
    const res = T.recordFields.isUnion
    res
  else:
    false

func isUnsupportedCaseObject*[T](t: typedesc[T]): bool {.compileTime.} =
  when T is object:
    const res = T.isCaseObject and not T.isUnion
    res
  else:
    false

func unionSelectorKey*[T](t: typedesc[T]): string {.compileTime.} =
  const res = T.recordFields[0].getOriginalFieldName()
  res

template unionSelectorType*[T](t: typedesc[T]): typedesc =
  T.field(T.unionSelectorKey)

template unionSelector*[T: object](x: T): auto =
  block:
    let selector = x.field(T.unionSelectorKey)
    when sizeof(selector) != 1:
      {.error: "selector out of range: " & $`T` & "." & T.unionSelectorKey.}
    selector

template withUnionValue*[T: object](
    x: T, valParam, body: untyped) =
  x.withFieldPairs(key, valParam):
    when key != T.unionSelectorKey:
      body

template withUnionValue*[T: object](
    x: T, valParam, body, noneBody: untyped) =
  var isSome = false
  x.withUnionValue(valParam):
    doAssert not isSome
    isSome = true
    body
  if not isSome:
    noneBody

# A few index types from here onwards:
# * dataIdx - leaf index starting from 0 to maximum length of collection
# * chunkIdx - leaf data index after chunking starting from 0
# * vIdx - virtual index in Merkle tree - the root is found at index 1, its
#          two children at 2, 3 then 4, 5, 6, 7 etc

template dataPerChunk*(T: type): int =
  # How many data items fit in a chunk
  mixin toSszType
  const isCompressed =
    when compiles(typeof toSszType(declval T)):
      (typeof toSszType(declval T)) is BasicType
    else:
      T is BasicType
  when isCompressed:
    bytesPerChunk div sizeof(T)
  else:
    1

template chunkIdx*(T: type, dataIdx: int64): int64 =
  # Given a data index, which chunk does it belong to?
  dataIdx div dataPerChunk(T)

template bitChunkIdx*(dataIdx: int64): int64 =
  # Given a bit index, which chunk does it belong to?
  dataIdx div bitsPerChunk

template maxChunkIdx*(T: type, maxLen: Limit): int64 =
  # Given a number of data items, how many chunks are needed?
  nextPow2(chunkIdx(T, maxLen.int64 + dataPerChunk(T) - 1).uint64).int64

template maxBitChunkIdx*(maxBits: Limit): int64 =
  nextPow2(bitChunkIdx(maxBits.int64 + bitsPerChunk - 1).uint64).int64

template layer*(vIdx: int64): int =
  ## Layer 0 = layer at which the root hash is
  ## We place the root hash at index 1 which simplifies the math and leaves
  ## index 0 for the mixed-in-length
  log2trunc(vIdx.uint64).int

func hashArrayHashesLen[T](t: typedesc[T], maxLen: Limit | static Limit): int =
  int(max(maxChunkIdx(T, maxLen), 2))

func hashListIndicesLen[T](t: typedesc[T], maxLen: Limit | static Limit): int =
  int(layer(max(maxChunkIdx(T, maxLen), 2))) + 1

type
  List*[T; maxLen: static Limit] = distinct seq[T]
  BitList*[maxLen: static Limit] = distinct BitSeq

  # `byte` is an alias for `uint8` in Nim, but the JSON mapping encodes
  # `ProgressiveList`, `List`, and `Vector` of `Byte` as hex strings,
  # while those of `uint8` are encoded as JSON arrays
  # https://github.com/ethereum/consensus-specs/blob/v1.7.0-alpha.13/ssz/simple-serialize.md#json-mapping
  ByteSeq* = distinct seq[byte]
  ByteList*[maxLen: static Limit] = distinct List[byte, maxLen]
  ByteVector*[maxLen: static Limit] = distinct array[maxLen, byte]

  HashArray*[maxLen: static Limit; T] = object
    ## Array implementation that caches the hash of each chunk of data - see
    ## also HashList for more details.
    data*: array[maxLen, T]
    hashes* {.dontSerialize.}: array[hashArrayHashesLen(T, maxLen), Digest]

  HashList*[T; maxLen: static Limit] = object
    ## List implementation that caches the hash of each chunk of data as well
    ## as the combined hash of each level of the Merkle tree using a flattened
    ## list of hashes.
    ##
    ## The Merkle tree of a list is formed by imagining a virtual buffer of
    ## `maxLen` length which is zero-filled where there is no data. Then,
    ## a Merkle tree of hashes is formed as usual - at each level of the tree,
    ## iff the hash is combined from two zero-filled chunks, the hash is not
    ## stored in the `hashes` list - instead, `indices` keeps track of where in
    ## the list each level starts. When the length of `data` changes, the
    ## `hashes` and `indices` structures must be updated accordingly using
    ## `resizeHashes`.
    ##
    ## All mutating operators (those that take `var HashList`) will
    ## automatically invalidate the cache for the relevant chunks - the leaf and
    ## all intermediate chunk hashes up to the root. When large changes are made
    ## to `data`, it might be more efficient to batch the updates then reset
    ## the cache using resetCache` instead.

    data*: List[T, maxLen]
    hashes* {.dontSerialize.}: seq[Digest] ## \
      ## Flattened tree store that skips "empty" branches of the tree - the
      ## starting index in this sequence of each "level" in the tree is found
      ## in `indices`.
    indices* {.dontSerialize.}: array[hashListIndicesLen(T, maxLen), int64] ##\
      ## Holds the starting index in the hashes list for each level of the tree

  HashSeq*[T] = object
    data*: seq[T]
    root* {.dontSerialize.}: Digest ## \
      ## Cached root hash of the entire structure.
    hashes* {.dontSerialize.}: seq[seq[Digest]] ## \
      ## All entries except the last one follow a HashArray-like structure,
      ## while the last one follows a HashList-like structure with indices.
      ## vIdx 0 stores combined hash of current and next tree roots.
    indices* {.dontSerialize.}: seq[int64] ## \
      ## Indices corresponding to last `hashes` entry.

  # Note for readers:
  # We use `array` for `Vector` and
  #        `BitArray` for `BitVector`

  SszError* = object of SerializationError

  MalformedSszError* = object of SszError

  SszSizeMismatchError* = object of SszError
    deserializedType*: cstring
    actualSszSize*: int
    elementSize*: int

  # These are directly supported by the SSZ library - anything that's not
  # covered here needs to create overloads for toSszType / fromSszBytes
  # (basic types) or writeValue / readValue (complex types)
  SszType* =
    BasicType | array | HashArray | List | HashList | seq | HashSeq |
    BitArray | BitList | BitSeq | Digest | object | tuple

template asSeq*(x: List): auto = distinctBase(x)

template init*[T, N](L: type List[T, N], x: seq[T]): auto =
  List[T, N](x)

template `$`*(x: List): auto = $(distinctBase(x))
template len*(x: List): auto = len(distinctBase(x))
template low*(x: List): auto = low(distinctBase(x))
template high*(x: List): auto = high(distinctBase(x))
template `[]`*(x: List, idx: auto): untyped = distinctBase(x)[idx]
template `[]=`*(x: var List, idx: auto, val: auto) = distinctBase(x)[idx] = val
template `==`*(a, b: List): bool = distinctBase(a) == distinctBase(b)

template `&`*(a, b: List): auto = (type(a)(distinctBase(a) & distinctBase(b)))

template items*(x: List): untyped = items(distinctBase(x))
template pairs*(x: List): untyped = pairs(distinctBase(x))
template mitems*(x: var List): untyped = mitems(distinctBase(x))
template mpairs*(x: var List): untyped = mpairs(distinctBase(x))
template contains*(x: List, val: auto): untyped = contains(distinctBase(x), val)

func add*(x: var List, val: auto): bool =
  if x.len < x.maxLen:
    add(distinctBase(x), val)
    true
  else:
    false

func setLen*(x: var List, newLen: int): bool =
  if newLen <= x.maxLen:
    setLen(distinctBase(x), newLen)
    true
  else:
    false

func setLenUninit*(x: var List, newLen: int): bool =
  if newLen <= x.maxLen:
    setLenUninit(distinctBase(x), newLen)
    true
  else:
    false

func setLenUninitialized*(x: var List, newLen: int): bool {.
    deprecated: "Use `setLenUninit` or `setLen` instead".} =
  when List.T is SomeNumber:
    x.setLenUninit(newLen)
  else:
    x.setLen(newLen)

template init*(L: type BitList, x: seq[byte], N: static Limit): auto =
  BitList[N](data: x)

template init*[N](L: type BitList[N], x: seq[byte]): auto =
  L(data: x)

template init*(T: type BitList, len: int): auto = T init(BitSeq, len)
template len*(x: BitList): auto = len(BitSeq(x))
template bytes*(x: BitList): auto = seq[byte](x)
template `[]`*(x: BitList, idx: auto): auto = BitSeq(x)[idx]
template `[]=`*(x: var BitList, idx: auto, val: bool) = BitSeq(x)[idx] = val
template `==`*(a, b: BitList): bool = BitSeq(a) == BitSeq(b)
template setBit*(x: var BitList, idx: Natural) = setBit(BitSeq(x), idx)
template getBit*(x: var BitList, idx: Natural): bool = getBit(BitSeq(x), idx)
template clearBit*(x: var BitList, idx: Natural) = clearBit(BitSeq(x), idx)
template overlaps*(a, b: BitList): bool = overlaps(BitSeq(a), BitSeq(b))
template incl*(a: var BitList, b: BitList) = incl(BitSeq(a), BitSeq(b))
template isSubsetOf*(a, b: BitList): bool = isSubsetOf(BitSeq(a), BitSeq(b))
template isZeros*(x: BitList): bool = isZeros(BitSeq(x))
template countOnes*(x: BitList): int = countOnes(BitSeq(x))
template countZeros*(x: BitList): int = countZeros(BitSeq(x))
template countOverlap*(x, y: BitList): int = countOverlap(BitSeq(x), BitSeq(y))
template `$`*(a: BitList): string = $(BitSeq(a))

template items*(x: BitList): untyped = items(BitSeq(x))
template pairs*(x: BitList): untyped = pairs(BitSeq(x))

template asSeq*(x: ByteSeq | ByteList): auto = distinctBase(x)
template init*(T: typedesc[ByteSeq | ByteList], x: seq[byte]): auto = T(x)
template `$`*(x: ByteSeq | ByteList | ByteVector): auto = $(distinctBase(x))
template len*(x: ByteSeq | ByteList | ByteVector): auto = len(distinctBase(x))
template low*(x: ByteSeq | ByteList | ByteVector): auto = low(distinctBase(x))
template high*(x: ByteSeq | ByteList | ByteVector): auto = high(distinctBase(x))
template `[]`*(x: ByteSeq | ByteList | ByteVector, idx: auto): untyped =
  distinctBase(x)[idx]
template `[]=`*(
    x: var (ByteSeq | ByteList | ByteVector), idx: auto, val: byte) =
  distinctBase(x)[idx] = val
template `==`*(a, b: ByteSeq | ByteList | ByteVector): bool =
  distinctBase(a) == distinctBase(b)
template `&`*(a, b: ByteSeq): auto = ByteSeq(distinctBase(a) & distinctBase(b))
template items*(x: ByteSeq | ByteList | ByteVector): untyped =
  items(distinctBase(x))
template pairs*(x: ByteSeq | ByteList | ByteVector): untyped =
  pairs(distinctBase(x))
template mitems*(x: var (ByteSeq | ByteList | ByteVector)): untyped =
  mitems(distinctBase(x))
template mpairs*(x: var (ByteSeq | ByteList | ByteVector)): untyped =
  mpairs(distinctBase(x))
template contains*(x: ByteSeq | ByteList | ByteVector, val: byte): untyped =
  contains(distinctBase(x), val)
template add*(x: var (ByteSeq | ByteList), val: byte): untyped =
  add(distinctBase(x, recursive = false), byte(val))
template setLen*(x: var (ByteSeq | ByteList), newLen: int): untyped =
  setLen(distinctBase(x, recursive = false), newLen)

template isCached*(v: Digest): bool =
  ## An entry is "in the cache" if it does not start with 8 zero bytes,
  ## which is how `clearCache` and Nim's zero-initialization indicate absence.
  ##
  ## May return false negatives. Treating a missing entry as deliberately
  ## cleared is only acceptable for computed `Digest` entries (internal nodes),
  ## where the chance of false negative is roughly 2^-64 per entry.

  when nimvm:
    v.data.toOpenArray(0, sizeof(uint64) - 1) !=
      default(array[sizeof(uint64), byte])
  else:
    # Checking and resetting the cache status are hotspots - profile before
    # touching!
    var tmp {.noinit.}: uint64
    copyMem(addr tmp, addr v.data[0], sizeof(tmp))
    tmp != 0

template clearCache*(v: var Digest) =
  zeroMem(addr v.data[0], sizeof(uint64))

template maxChunks*(a: HashList|HashArray): int64 =
  ## Layer where data is
  const v = maxChunkIdx(a.T, a.maxLen) # force compile-time eval
  static: doAssert (v mod 2 == 0) or (v == 1)
  when a is HashArray:
    static: doAssert v > 0, "HashArray must have a non-zero length"
  v

template maxDepth*(a: HashList|HashArray): int =
  ## Layer where data is
  static: doAssert a.maxChunks <= high(int64) div 2
  const v = layer(nextPow2(a.maxChunks.uint64).int64) # force compile-time eval
  v

func clearCachesArray[T](
    t: typedesc[T],
    hashes: var openArray[Digest],
    depth: int,
    dataIdx: auto) =
  ## Clear all cache entries after data at dataIdx has been modified
  var idx =
    if depth > 0:
      1 shl (depth - 1) + (chunkIdx(t, dataIdx) shr 1)
    else:
      1
  while idx != 0:
    clearCache(hashes[idx])
    idx = idx shr 1

func clearCaches*(a: var HashArray, dataIdx: auto) =
  a.T.clearCachesArray(a.hashes, a.maxDepth, dataIdx)

func nodesAtLayer*(layer, depth, leaves: int): int =
  ## Given a number of leaves, how many nodes do you need at a given layer
  ## in a binary tree structure?
  let leavesPerNode = 1'i64 shl (depth - layer)
  int((leaves + leavesPerNode - 1) div leavesPerNode)

func cacheNodes*(depth, leaves: int): int =
  ## Total number of nodes needed to cache a tree of a given depth with
  ## `leaves` items in it - chunks that are zero-filled have well-known hash
  ## trees and don't need to be stored in the tree.
  var res = 0
  for i in 0..<depth:
    res += nodesAtLayer(i, depth, leaves)
  res

# Indicates that after growing, the hashes, while they'll be considered cached,
# also do not allow inference that layers nearer the Merkle hash tree have also
# been cleared and that the hash cache clearing must continue to the root.
#
# False positives are possible, but harmless: if a cleared entry coincidentally
# matches this pattern, then it inefficiently recomputes some Merkle tree nodes
# and still creates a correct result.
const uninitSentinel = Digest(data: [
  byte 0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1])

# Aside from these conditions, the specific value of the sentinel is arbitrary.
static:
  doAssert uninitSentinel != default(Digest)
  doAssert not uninitSentinel.isCached

func clearCachesList[T, I](
    t: typedesc[T],
    hashes: var seq[Digest],
    indices: var I,
    depth: int,
    dataIdx: int64) =
  ## Clear each level of the Merkle tree up to the root affected by a data
  ## change at `dataIdx`.
  if hashes.len == 0:
    return
  if hashes.len == 2:
    # The root of a single chunk tree is just the raw data, making `isCached`
    # potentially produce false negatives at higher rate as it is not hashed.
    clearCache(hashes[1])  # Raw data chunk
    clearCache(hashes[0])  # Top list root (mixed in length)
    return

  var
    layer = max(depth - 1, 0)
    idx = 1'i64 shl layer + (chunkIdx(t, dataIdx) shr 1)
  while idx > 0:
    let
      idxInLayer = idx - (1'i64 shl layer)
      layerIdx = idxInLayer + indices[layer]

    if layerIdx < indices[layer + 1]:
      if  (not isCached(hashes[layerIdx])) and
          hashes[layerIdx] != uninitSentinel:
        return

      # Only clear cache when we're actually storing it - ie it hasn't been
      # skipped by the "combined zero hash" optimization
      clearCache(hashes[layerIdx])

    idx = idx shr 1
    layer = layer - 1

  clearCache(hashes[0])

func clearCaches*(a: var HashList, dataIdx: int64) =
  a.T.clearCachesList(a.hashes, a.indices, a.maxDepth, dataIdx)

func clearCache(hashes: var seq[Digest]) =
  # Clear the full Merkle tree, in anticipation of a complete rewrite of the
  # contents
  for c in hashes.mitems(): clearCache(c)

func clearCache*(a: var HashList) =
  clearCache(a.hashes)

func resizeHashes[T, I](
    t: typedesc[T],
    hashes: var seq[Digest],
    indices: var I,
    depth: int,
    dataLen: int) =
  ## Ensure the hash cache is the correct size for the data in the list - must
  ## be called whenever `data` shrinks or grows.
  let
    leaves = int(chunkIdx(T, dataLen + dataPerChunk(T) - 1))
    newSize = 1 + cacheNodes(max(depth, 1), leaves)

  # Growing might be because of add(), addDefault(), or in-place reading of a
  # larger HashList. In-place reading of a smaller HashList causes shrinking.
  if hashes.len == newSize:
    return

  var
    newHashes = newSeq[Digest](newSize)
    newIndices =
      when I is seq:
        newSeq[int64](indices.len)
      else:
        default(I)

  # newSeqWith already does this, just with potentially less efficient `=`
  # rather than assign(): https://github.com/nim-lang/Nim/issues/22554
  for i in 0 ..< newSize:
    assign(newHashes[i], uninitSentinel)

  newIndices[0] = nodesAtLayer(0, depth, leaves)
  for i in 1 .. max(depth, 1):
    newIndices[i] = newIndices[i - 1] + nodesAtLayer(i - 1, depth, leaves)

    # When resizing, copy each layer (truncating when shrinking).
    let copyLen = min(
      indices[i] - indices[i-1], newIndices[i] - newIndices[i - 1])
    for j in 0 ..< copyLen:
      assign(newHashes[newIndices[i - 1] + j], hashes[indices[i - 1] + j])

  swap(hashes, newHashes)
  indices = newIndices

func resizeHashes*(a: var HashList) =
  a.T.resizeHashes(a.hashes, a.indices, a.maxDepth, a.data.len())

func resetCache*(a: var HashList) =
  ## Perform a full reset of the hash cache, for example after data has been
  ## rewritten "manually" without going through the exported operators
  a.hashes.setLen(0)
  a.indices = default(type a.indices)
  a.resizeHashes()

func resetCache*(a: var HashArray) =
  for h in a.hashes.mitems():
    clearCache(h)

func clearCaches*(a: var HashSeq, dataIdx: int64) =
  ## Clear each level of the Merkle tree up to the root affected by a data
  ## change at `dataIdx`.
  var dataLen = 0'i64
  clearCache(a.root)
  for depth in 0 ..< a.hashes.len:
    let maxLen = a.T.valuesPerChunk shl (depth shl 1)
    clearCache(a.hashes[depth][0])
    if dataLen + maxLen > dataIdx:
      if depth < a.hashes.high:
        a.T.clearCachesArray(
          a.hashes[depth], max(depth shl 1, 1), dataIdx - dataLen)
      else:
        a.T.clearCachesList(
          a.hashes[depth], a.indices, max(depth shl 1, 1), dataIdx - dataLen)
      return
    dataLen += maxLen

func valuesPerChunk*[T](x: typedesc[T]): int {.compileTime.} =
  mixin toSszType
  template E: untyped = typeof toSszType(declval T)
  when E is BasicType:
    bytesPerChunk div sizeof(E)
  else:
    1

func totalChunkCount*[T](t: typedesc[T], numItems: int): Limit =
  when T.valuesPerChunk != 1:
    (numItems + static(T.valuesPerChunk - 1)) div T.valuesPerChunk
  else:
    numItems

func totalChunkCount*[T](x: seq[T]|HashSeq[T]): Limit =
  T.totalChunkCount(x.len)

template progressiveRangePreChunked*[T](
    x: openArray[T], firstIdx: Limit): openArray[T] =
  x.toOpenArray(firstIdx.int, min(firstIdx.int shl 2, x.high))

template progressiveRange*[T](x: seq[T], firstIdx: Limit): openArray[T] =
  when T.valuesPerChunk != 1:
    x.toOpenArray(
      T.valuesPerChunk * firstIdx.int,
      min(T.valuesPerChunk * ((firstIdx.int shl 2) or 1) - 1, x.high))
  else:
    x.progressiveRangePreChunked(firstIdx)

func progressiveBottom*(numChunks: Limit): (Limit, Limit) =
  var
    firstIdx = 0.Limit
    depth = 0.Limit
  while numChunks > firstIdx:
    firstIdx = (firstIdx shl 2) or 1
    inc depth
  (firstIdx, depth)

func resizeHashes*(a: var HashSeq) =
  ## Ensure the hash cache is the correct size for the data in the list - must
  ## be called whenever `data` shrinks or grows.
  let
    totalChunkCount = a.data.totalChunkCount
    (firstIdx, maxDepth) = totalChunkCount.progressiveBottom
    oldMaxDepth = a.hashes.len
  if maxDepth != oldMaxDepth:
    clearCache(a.root)
    a.hashes.setLen(maxDepth)
    a.indices.reset()
    if maxDepth > 0:
      for depth in 0 ..< maxDepth - 1:
        let
          maxLen = a.T.valuesPerChunk.Limit shl (depth shl 1)
          hashesLen = a.T.hashArrayHashesLen(maxLen)
        if a.hashes[depth].len != hashesLen:
          a.hashes[depth].reset()
          a.hashes[depth].setLen(hashesLen)
        else:
          clearCache(a.hashes[depth][0])
          if maxDepth > oldMaxDepth and
              oldMaxDepth > 0 and depth == oldMaxDepth - 1:
            # Convert bottom `HashList` to intermediate `HashArray`
            a.T.clearCachesArray(
              a.hashes[depth], max(depth.int shl 1, 1), maxLen - 1)
      a.hashes[^1].reset()
      let maxLen = a.T.valuesPerChunk.Limit shl ((maxDepth - 1) shl 1)
      a.indices.setLen(a.T.hashListIndicesLen(maxLen))
  if maxDepth > 0:
    let dataLen = a.data.progressiveRange(firstIdx shr 2).len
    a.T.resizeHashes(a.hashes[^1], a.indices, (maxDepth.int - 1) shl 1, dataLen)

func resetCache*(a: var HashSeq) =
  ## Perform a full reset of the hash cache, for example after data has been
  ## rewritten "manually" without going through the exported operators
  a.root.reset()
  a.hashes.reset()
  a.indices.reset()
  a.resizeHashes()

func clearCache*(a: var HashSeq) =
  clearCache(a.root)
  for level in a.hashes.mitems():
    clearCache(level)

template len*(a: type HashArray): auto = int(a.maxLen)

func add*(x: var HashList, val: auto): bool =
  if add(x.data, val):
    x.resizeHashes()
    if x.data.len() > 0:
      # Otherwise, adding an empty list to an empty list fails
      clearCaches(x, x.data.len() - 1)
    true
  else:
    false

func addDefault*(x: var HashList): ptr x.T =
  if x.data.len >= x.maxLen:
    return nil

  distinctBase(x.data).setLen(x.data.len + 1)
  x.resizeHashes()
  clearCaches(x, x.data.len() - 1)
  addr x.data[^1]

func add*(x: var HashSeq, val: auto): bool {.discardable.} =
  add(x.data, val)
  x.resizeHashes()
  if x.data.len() > 0:
    # Otherwise, adding an empty list to an empty list fails
    clearCaches(x, x.data.len() - 1)
  true

func addDefault*(x: var HashSeq): ptr x.T =
  distinctBase(x.data).setLen(x.data.len + 1)
  x.resizeHashes()
  clearCaches(x, x.data.len() - 1)
  addr x.data[^1]

template init*[T, N](L: type HashList[T, N], x: seq[T]): auto =
  var tmp = HashList[T, N](data: List[T, N].init(x))
  tmp.resizeHashes()
  tmp

template init*[T](L: type HashSeq[T], x: seq[T]): auto =
  var tmp = HashSeq[T](data: x)
  tmp.resizeHashes()
  tmp

template len*(x: HashArray|HashList|HashSeq): auto = len(x.data)
template low*(x: HashArray|HashList|HashSeq): auto = low(x.data)
template high*(x: HashArray|HashList|HashSeq): auto = high(x.data)
template `[]`*(x: HashArray|HashList|HashSeq, idx: auto): auto = x.data[idx]
template `[]`*(x: var HashArray, idx: auto): auto =
  {.fatal: "Use item / mitem with `var HashXxx` to differentiate read/write access".}
  discard
template `[]`*(x: var HashList, idx: auto): auto =
  {.fatal: "Use item / mitem with `var HashXxx` to differentiate read/write access".}
  discard
template `[]`*(x: var HashSeq, idx: auto): auto =
  {.fatal: "Use item / mitem with `var HashXxx` to differentiate read/write access".}
  discard

template item*(x: HashArray|HashList|HashSeq, idx: auto): auto =
  # We must use a template, or the magic `addr x[idx]` won't work, but
  # we don't want to accidentally return a `var` instance that gets mutated
  # so we avoid overloading the `[]` name
  x.data[idx]

func mitem*(a: var HashArray, b: auto): var a.T =
  # Access mutable item clearing its cache
  clearCaches(a, b.Limit)
  a.data[b]

func `[]=`*(a: var HashArray, b: auto, c: auto) =
  clearCaches(a, b.Limit)
  a.data[b] = c

func mitem*(x: var HashList, idx: auto): var x.T =
  # Access mutable item clearing its cache
  clearCaches(x, idx.int64)
  x.data[idx]

func `[]=`*(x: var HashList, idx: auto, val: auto) =
  clearCaches(x, idx.int64)
  x.data[idx] = val

func mitem*(x: var HashSeq, idx: auto): var x.T =
  clearCaches(x, idx.int64)
  x.data[idx]

func `[]=`*(x: var HashSeq, idx: auto, val: auto) =
  clearCaches(x, idx.int64)
  x.data[idx] = val

template `==`*(a, b: HashArray|HashList|HashSeq): bool = a.data == b.data
template asSeq*(x: HashList): auto = asSeq(x.data)
template asSeq*(x: HashSeq): auto = x.data
template `$`*(x: HashList|HashSeq): auto = $(x.data)

template items*(x: HashArray|HashList|HashSeq): untyped = items(x.data)
template pairs*(x: HashArray|HashList|HashSeq): untyped = pairs(x.data)

template swap*(a, b: var HashList) =
  swap(a.data, b.data)
  swap(a.hashes, b.hashes)
  swap(a.indices, b.indices)

template swap*(a, b: var HashSeq) =
  swap(a.data, b.data)
  swap(a.root, b.root)
  swap(a.hashes, b.hashes)
  swap(a.indices, b.indices)

template clear*(a: var HashList) =
  if not a.data.setLen(0):
    raiseAssert "length 0 should always succeed"
  a.hashes.setLen(0)
  a.indices = default(type a.indices)

template clear*(a: var HashSeq) =
  a.reset()

template fill*(
    a: var HashArray, c: auto, skipCacheReset: static[bool] = false) =
  mixin fill
  fill(a.data, c)
  when not skipCacheReset:
    a.resetCache()

template sum*[maxLen; T](a: var HashArray[maxLen, T]): T =
  mixin sum
  sum(a.data)

template progressiveRange*[T](x: HashSeq[T], firstIdx: Limit): openArray[T] =
  asSeq(x).progressiveRange(firstIdx)

macro unsupportedImpl(
    T: typed, isEnum, isUnsupportedCaseObject: static bool): untyped =
  # TODO: {.fatal.} breaks compilation even in `compiles()` context,
  # so we use this macro instead. It's also much better at figuring
  # out the actual type that was used in the instantiation.
  # File both problems as issues.
  if isEnum:
    error "Nim `enum` types map poorly to SSZ and make it easy to introduce " &
      "security issues because of spurious Defects"
  elif isUnsupportedCaseObject:
    error "SSZ serialization of " & humaneTypeName(T) & " is not supported, " &
      "SSZ only supports unions with a single top-level selector " &
      "over branches with at most one data field, and no extra fields"
  else:
    error "SSZ serialization of " & humaneTypeName(T) & " is not supported, " &
      "overload toSszType and fromSszBytes"

template unsupported*(T: typed): untyped =
  unsupportedImpl(T, T is enum, T.isUnsupportedCaseObject)

template ElemType*(T0: type HashArray): untyped =
  T0.T

template ElemType*(T0: type HashList): untyped =
  T0.T

template ElemType*(T0: type HashSeq): untyped =
  T0.T

template ElemType*(T: type array): untyped =
  type(declval(T)[low(T)])

template ElemType*(T: type seq): untyped =
  type(declval(T)[0])

template ElemType*(T0: type List): untyped =
  T0.T

template ElemType*(T: typedesc[ByteSeq | ByteList | ByteVector]): untyped =
  byte

func supportsBulkCopy*(T: type): bool {.compileTime.} =
  # Bulk copy types are those that match the following requirements:
  # * have no padding / alignment differences compared to their raw SSZ encoding
  # * have no validity constraints (ie bool which must be 0/1)
  # * supportsCopyMem (of course)
  when T is array:
    supportsBulkCopy(ElemType(T))
  elif T is Digest:
    true
  else:
    when cpuEndian == bigEndian:
      T is byte
    else:
      T is UintN

func isFixedSize*(T0: type): bool {.compileTime.} =
  mixin toSszType, enumAllSerializedFields

  type T = type toSszType(declval T0)

  when T is BasicType:
    return true
  elif T is array|HashArray:
    return isFixedSize(ElemType(T))
  elif T is List:
    return false
  elif T.isUnion:
    return false
  elif T.isUnsupportedCaseObject:
    unsupported T0
  elif T is object|tuple:
    enumAllSerializedFields(T):
      when not isFixedSize(FieldType):
        return false
    return true

func fixedPortionSize*(T0: type): int {.compileTime.} =
  mixin enumAllSerializedFields, toSszType

  type T = type toSszType(declval T0)

  when T is BasicType: sizeof(T)
  elif T is array|HashArray:
    template E: untyped = ElemType(T)
    when isFixedSize(E): int(len(T)) * fixedPortionSize(E)
    else: int(len(T)) * offsetSize
  elif T is List:
    0
  elif T.isUnion:
    1
  elif T.isUnsupportedCaseObject:
    unsupported T0
  elif T is object|tuple:
    enumAllSerializedFields(T):
      when isFixedSize(FieldType):
        result += fixedPortionSize(FieldType)
      else:
        result += offsetSize
  else:
    unsupported T0

func minSize*(T0: type): int {.compileTime.} =
  mixin enumAllSerializedFields, toSszType

  type T = type toSszType(declval T0)

  when isFixedSize(T):
    fixedPortionSize(T)
  elif T is array|HashArray:
    template E: untyped = ElemType(T)
    static: doAssert not isFixedSize(E)
    T.len * (offsetSize + minSize(E))
  elif T is List|HashList:
    0
  elif T is BitList:
    1  # Trailing 1-bit
  elif T.isUnion:
    var res = int.high
    for selector in T.unionSelectorType.items():
      var size = 0
      enumAllSerializedFields(T):
        when fieldCaseDiscriminator.len > 0:
          if selector in fieldCaseBranches:
            size = minSize(FieldType)
      res = min(res, size)
    1 + res
  elif T.isUnsupportedCaseObject:
    unsupported T0
  elif T is object:
    var res = fixedPortionSize(T)
    enumAllSerializedFields(T):
      when not isFixedSize(FieldType):
        res += minSize(FieldType)
    res
  else:
    unsupported T0

func maxSize*(T0: type): int64 {.compileTime.} =
  mixin enumAllSerializedFields, toSszType

  type T = type toSszType(declval T0)

  when isFixedSize(T):
    int64 fixedPortionSize(T)
  elif T is array|HashArray:
    template E: untyped = ElemType(T)
    static: doAssert not isFixedSize(E)
    T.len * (offsetSize + maxSize(E))
  elif T is List|HashList:
    template E: untyped = ElemType(T)
    when isFixedSize(E):
      T.maxLen * fixedPortionSize(E)
    else:
      T.maxLen * (offsetSize + maxSize(E))
  elif T is BitList:
    ((T.maxLen + 1) + 7) div 8
  elif T.isUnion:
    var res = 0'i64
    for selector in T.unionSelectorType.items():
      var size = 0'i64
      enumAllSerializedFields(T):
        when fieldCaseDiscriminator.len > 0:
          if selector in fieldCaseBranches:
            size = maxSize(FieldType)
      res = max(res, size)
    1 + res
  elif T.isUnsupportedCaseObject:
    unsupported T0
  elif T is object:
    var res = int64 fixedPortionSize(T)
    enumAllSerializedFields(T):
      when not isFixedSize(FieldType):
        res += maxSize(FieldType)
    res
  else:
    unsupported T0

iterator fieldInfos(RecordType: type): tuple[name: string,
                                             offset: int,
                                             fixedSize: int] =
  mixin enumAllSerializedFields

  var fieldOffset = 0
  enumAllSerializedFields(RecordType):
    const
      isFixed = isFixedSize(FieldType)
      fixedSize = when isFixed: fixedPortionSize(FieldType)
                  else: 0
      fieldSize = when isFixed: fixedSize
                  else: offsetSize

    yield (fieldName, fieldOffset, fixedSize)
    fieldOffset += fieldSize

func getFieldBoundingOffsetsImpl(RecordType: type,
                                 fieldName: string):
     tuple[fieldOffset, nextFieldOffset: int, isFirstOffset: bool] {.compileTime.} =
  when RecordType.isUnsupportedCaseObject:
    unsupported RecordType
  static: doAssert not RecordType.isUnion
  result = (-1, -1, false)
  var isFirstOffset = true

  for f in fieldInfos(RecordType):
    if fieldName == f.name:
      result[0] = f.offset
      if f.fixedSize > 0:
        result[1] = result[0] + f.fixedSize
        return
      result.isFirstOffset = isFirstOffset

    elif result[0] != -1 and f.fixedSize == 0:
      # We have found the next variable sized field
      result[1] = f.offset
      return

    if f.fixedSize == 0:
      isFirstOffset = false

func getFieldBoundingOffsets*(RecordType: type,
                              fieldName: static string):
     tuple[fieldOffset, nextFieldOffset: int, isFirstOffset: bool] {.compileTime.} =
  ## Returns the start and end offsets of a field.
  ##
  ## For fixed-size fields, the start offset points to the first
  ## byte of the field and the end offset points to 1 byte past the
  ## end of the field.
  ##
  ## For variable-size fields, the returned offsets point to the
  ## statically known positions of the 32-bit offset values written
  ## within the SSZ object. You must read the 32-bit values stored
  ## at the these locations in order to obtain the actual offsets.
  ##
  ## For variable-size fields, the end offset may be -1 when the
  ## designated field is the last variable sized field within the
  ## object. Then the SSZ object boundary known at run-time marks
  ## the end of the variable-size field.
  type T = RecordType
  anonConst getFieldBoundingOffsetsImpl(T, fieldName)

template enumerateSubFields*(holder, fieldVar, body: untyped) =
  enumInstanceSerializedFields(holder, _{.used.}, fieldVar): body

method formatMsg*(
  err: ref SszSizeMismatchError,
  filename: string): string {.gcsafe, raises: [].} =
  try:
    &"SSZ size mismatch, element {err.elementSize}, actual {err.actualSszSize}, type {err.deserializedType}, file {filename}"
  except CatchableError:
    "SSZ size mismatch"

proc write0xHex*(
    writer: var JsonWriter, value: openArray[byte]) {.raises: [IOError].} =
  writer.streamElement(s):
    s.write("\"0x")
    s.writeHex(value)
    s.write('"')

func decode0xHex(
    reader: var JsonReader, hex: openArray[char], value: var openArray[byte]
) {.raises: [SerializationError].} =
  if hex.len < 2 or hex[0] != '0' or hex[1] != 'x':
    reader.raiseUnexpectedValue("hex string must start with 0x")
  try:
    hexToByteArrayStrict(hex, value)
  except ValueError as exc:
    reader.raiseUnexpectedValue(exc.msg)

func decode0xHex(
    reader: var JsonReader, hex: openArray[char], maxLen: Limit
): seq[byte] {.raises: [SerializationError].} =
  let len = (hex.len - 2) div 2
  if len > maxLen:
    reader.raiseUnexpectedValue("length exceeds list limit")
  result = newSeqUninit[byte](max(len, 0))
  reader.decode0xHex(hex, result)

proc read0xHex*(
    reader: var JsonReader, value: var openArray[byte]
) {.raises: [IOError, SerializationError].} =
  reader.decode0xHex(reader.parseStringView(), value)

proc readValue*(
    reader: var JsonReader, value: var ByteSeq
) {.raises: [IOError, SerializationError].} =
  value = ByteSeq(
    reader.decode0xHex(reader.parseStringView(), maxLen = int.high))

proc readValue*(
    reader: var JsonReader, value: var ByteList
) {.raises: [IOError, SerializationError].} =
  value = typeof(value)(
    reader.decode0xHex(reader.parseStringView(), value.maxLen))

proc readValue*(
    reader: var JsonReader, value: var ByteVector
) {.raises: [IOError, SerializationError].} =
  reader.read0xHex(distinctBase(value))

proc writeValue*(
    writer: var JsonWriter, value: ByteSeq | ByteList | ByteVector
) {.raises: [IOError].} =
  writer.write0xHex(distinctBase(value))

template readValue*(reader: var JsonReader, value: var List) =
  mixin readValue
  value = typeof(value)(
    readValue(reader, distinctBase(typeof(value), recursive = false)))
  if value.len > value.maxLen:
    value.reset()
    reader.raiseUnexpectedValue("length exceeds list limit")

template writeValue*(writer: var JsonWriter, value: List) =
  writeValue(writer, distinctBase(value, recursive = false))

proc writeValue*(
    writer: var JsonWriter, value: HashList) {.raises: [IOError].} =
  writeValue(writer, value.data)

proc readValue*(reader: var JsonReader, value: var HashList)
               {.raises: [IOError, SerializationError].} =
  readValue(reader, value.data)

proc writeValue*(
    writer: var JsonWriter, value: HashSeq) {.raises: [IOError].} =
  writeValue(writer, value.data)

proc readValue*(reader: var JsonReader, value: var HashSeq)
               {.raises: [IOError, SerializationError].} =
  readValue(reader, value.data)

proc readValue*(
    reader: var JsonReader, value: var (BitSeq | BitList | BitArray)
) {.raises: [IOError, SerializationError].} =
  mixin readSszValue
  try:
    readSszValue(distinctBase(reader.readValue(ByteSeq)), value)
  except SszError as exc:
    reader.raiseUnexpectedValue(exc.msg)

proc writeValue*(
    writer: var JsonWriter, value: BitSeq | BitList | BitArray
) {.raises: [IOError].} =
  writer.write0xHex(value.bytes)
