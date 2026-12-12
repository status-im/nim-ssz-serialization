# ssz_serialization
# Copyright (c) 2018-2026 Status Research & Development GmbH
# Licensed and distributed under either of
#   * MIT license (license terms in the root directory or at https://opensource.org/licenses/MIT).
#   * Apache v2 license (license terms in the root directory or at https://www.apache.org/licenses/LICENSE-2.0).
# at your option. This file may not be copied, modified, or distributed except according to those terms.

{.used.}

import
  std/typetraits,
  unittest2, stew/byteutils,
  json_serialization,
  ../ssz_serialization,
  ../ssz_serialization/merkleization

from nimcrypto/utils import fromHex

# TODO: Move to types?
func `$`*(x: Digest): string =
  x.data.toHex()

type
  SomeEnum = enum
    A, B, C

  Simple = object
    flag: bool
    ignored {.dontSerialize.}: string
    data: array[256, bool]
    data2: HashArray[256, bool]

  NonFixed = object
    data: HashList[uint64, 1024]

  DistinctInt = distinct uint64

  Nested = object
    simple: Simple

template toSszType*(v: DistinctInt): auto = uint64(v)

template fromSszBytes*(T: type DistinctInt, bytes: openArray[byte]): T =
  T fromSszBytes(uint64, bytes)

func `==`(a, b: DistinctInt): bool =
  distinctBase(a) == distinctBase(b)

template reject(stmt) =
  doAssert(not compiles(stmt))

static:
  doAssert isFixedSize(bool) == true
  doAssert isFixedSize(uint64) == true
  doAssert isFixedSize(DistinctInt) == true

  doAssert fixedPortionSize(array[10, bool]) == 10
  doAssert fixedPortionSize(array[SomeEnum, uint64]) == 24
  doAssert fixedPortionSize(array[SomeEnum, DistinctInt]) == 24
  doAssert fixedPortionSize(array[3..5, List[byte, 256]]) == 12

  doAssert minSize(array[10, bool]) == 10
  doAssert minSize(array[SomeEnum, uint64]) == 24
  doAssert minSize(array[SomeEnum, DistinctInt]) == 24
  doAssert minSize(array[3..5, List[byte, 256]]) == 3 * 4

  doAssert maxSize(array[10, bool]) == 10
  doAssert maxSize(array[SomeEnum, uint64]) == 24
  doAssert maxSize(array[SomeEnum, DistinctInt]) == 24
  doAssert maxSize(array[3..5, List[byte, 256]]) == 3 * (4 + 256)

  doAssert isFixedSize(array[20, bool]) == true
  doAssert isFixedSize(Simple) == true
  doAssert isFixedSize(List[bool, 128]) == false

  doAssert minSize(array[20, bool]) == 20
  doAssert minSize(Simple) == 1 + 256 + 256
  doAssert minSize(List[bool, 128]) == 0

  doAssert maxSize(array[20, bool]) == 20
  doAssert maxSize(Simple) == 1 + 256 + 256
  doAssert maxSize(List[bool, 128]) == 128

  doAssert isFixedSize(NonFixed) == false

  doAssert minSize(NonFixed) == 4

  doAssert maxSize(NonFixed) == 4 + 1024 * 8

  doAssert minSize(array[20, BitList[24]]) == 20 * (4 + 1)
  doAssert minSize(HashList[BitList[24], 20]) == 0
  doAssert minSize(HashList[NonFixed, 20]) == 0

  doAssert maxSize(array[20, BitList[24]]) == 20 * (4 + 4)
  doAssert maxSize(HashList[BitList[24], 20]) == 20 * (4 + 4)
  doAssert maxSize(HashList[NonFixed, 20]) == 20 * (4 + (4 + 1024 * 8))

  reject fixedPortionSize(int)
  reject minSize(int)
  reject maxSize(int)
  reject fixedPortionSize(SomeEnum)
  reject minSize(SomeEnum)
  reject maxSize(SomeEnum)

type
  ObjWithFields = object
    f0: uint8
    f1: uint32
    f2: array[20, byte]
    f3: Digest

  CaseObjWithFields = object
    f0: uint8
    case f1: bool
    of false:
      f2: uint32
    of true:
      f3: array[20, byte]

  CaseObjWithTwoCases = object
    case f0: bool
    of false:
      f1: uint32
    of true:
      discard
    case f2: bool
    of false:
      f3: uint32
    of true:
      discard

  CaseObjWithNestedCase = object
    case f0: bool
    of false:
      case f1: bool
      of false:
        f2: uint32
      of true:
        discard
    of true:
      discard

static:
  doAssert fixedPortionSize(ObjWithFields) ==
    1 + 4 + sizeof(array[20, byte]) + (256 div 8)

  doAssert not isUnion(CaseObjWithFields)
  doAssert not isUnion(CaseObjWithTwoCases)
  doAssert not isUnion(CaseObjWithNestedCase)

  reject isFixedSize(CaseObjWithFields)
  reject fixedPortionSize(CaseObjWithFields)
  reject minSize(CaseObjWithFields)
  reject maxSize(CaseObjWithFields)
  reject getFieldBoundingOffsets(CaseObjWithFields, "f2")
  reject sszSize(default(CaseObjWithFields))
  reject SSZ.encode(default(CaseObjWithFields))
  reject SSZ.decode([byte 1, 0, 7, 0, 0, 0], CaseObjWithFields)
  reject hash_tree_root(default(CaseObjWithFields))
  reject hash_tree_root(default(CaseObjWithFields), [2.GeneralizedIndex])
  reject SSZ.encode(default(CaseObjWithTwoCases))
  reject SSZ.encode(default(CaseObjWithNestedCase))

func toDigest[N: static int](x: array[N, byte]): Digest =
  result.data[0 .. N-1] = x

proc readSszBytes*(
    data: openArray[byte], val: var Simple) {.raises: [SszError].} =
  readSszValue(data, val)
  val.ignored = "overloaded"

suite "HashList":
  test "lists with max size":
    let a = [byte 0x01, 0x02, 0x03].toDigest
    let b = [byte 0x04, 0x05, 0x06].toDigest
    let c = [byte 0x07, 0x08, 0x09].toDigest

    var xx: List[uint64, 16]
    check:
      not xx.setLen(17)
      xx.setLen(16)
      not xx.setLenUninit(17)
      xx.setLenUninit(8)
      xx.len == 8
    xx[7] = 7
    check:
      not xx.setLenUninit(17)
      xx.len == 8
      xx.setLenUninit(12)
      xx.len == 12
      xx[7] == 7

    var digests: List[Digest, 4]
    check digests.setLenUninit(1)
    digests[0] = a
    check:
      not digests.setLenUninit(5)
      digests.len == 1
      digests.setLenUninit(3)
      digests.len == 3
      digests[0] == a

    var leaves = HashList[Digest, 1'i64 shl 3]()
    check:
      leaves.add a
      leaves.add b
      leaves.add c
    let root = hash_tree_root(leaves)
    check $root == "5248085b588fab1dd1e03f3cd62201602b12e6560665935964f46e805977e8c5"

    while leaves.len < 1 shl 3:
      check:
        leaves.add c
        hash_tree_root(leaves) == hash_tree_root(leaves.data)

    leaves = default(type leaves)

    while leaves.len < (1 shl 3) - 1:
      check:
        leaves.add c
        leaves.add c
        hash_tree_root(leaves) == hash_tree_root(leaves.data)

    leaves = default(type leaves)

    while leaves.len < (1 shl 3) - 2:
      check:
        leaves.add c
        leaves.add c
        leaves.add c
        hash_tree_root(leaves) == hash_tree_root(leaves.data)

    for i in 0 ..< leaves.data.len - 2:
      leaves[i] = a
      leaves[i + 1] = b
      leaves[i + 2] = c
      check hash_tree_root(leaves) == hash_tree_root(leaves.data)

    var leaves2 = HashList[Digest, 1'i64 shl 48]() # Large number!
    check:
      leaves2.add a
      leaves2.add b
      leaves2.add c
      hash_tree_root(leaves2) == hash_tree_root(leaves2.data)

    var leaves3 = HashList[Digest, 7]() # Non-power-of-2
    check:
      hash_tree_root(leaves3) == hash_tree_root(leaves3.data)
      leaves3.add a
      leaves3.add b
      leaves3.add c
      hash_tree_root(leaves3) == hash_tree_root(leaves3.data)

    # cache invalidation on modification
    leaves3.mitem(0) = b
    check:
      leaves3.data[0] == b
      hash_tree_root(leaves3) == hash_tree_root(leaves3.data)

  template doBasicTypeTest(listImpl: untyped, maxLen: int64) =
    template checkType(typ: untyped): untyped =
      var leaves: typ.listImpl
      while leaves.len < maxLen:
        checkpoint $typ & " - " & $leaves.len
        check:
          leaves.add leaves.len.typ
          hash_tree_root(leaves) == hash_tree_root(leaves.data)

    checkType uint64
    checkType DistinctInt

  test "basictype - HashList":
    template listImpl[T](t: typedesc[T]): auto =
      HashList[T, 1'i64 shl 3]

    doBasicTypeTest listImpl, 1'i64 shl 3

  test "basictype - HashSeq":
    template listImpl[T](t: typedesc[T]): auto =
      HashSeq[T]

    doBasicTypeTest listImpl, 1000

type
  Obj = object
    arr: array[8, Digest]

    li: List[Digest, 8]

  HashObj = object
    arr: HashArray[8, Digest]

    li: HashList[Digest, 8]

suite "hash":
  test "HashArray":
    var
      o = Obj()
      ho = HashObj()

    template mitem(v: array, idx: auto): auto = v[idx]
    template both(body) =
      block:
        template it: auto {.inject.} = o
        body
      block:
        template it: auto {.inject.} = ho
        body

      let htro = hash_tree_root(o)
      let htrho = hash_tree_root(ho)

      check:
        o.arr == ho.arr.data
        o.li == ho.li.data
        htro == htrho

    both: it.arr.mitem(0).data[0] = byte 1

    both: check: it.li.add Digest()

    template checkType(typ: untyped): untyped =
      var y: HashArray[32, typ]
      check: hash_tree_root(y) == hash_tree_root(y.data)
      for i in 0..<y.len:
        y[i] = 42.typ
        check: hash_tree_root(y) == hash_tree_root(y.data)

    checkType uint64
    checkType DistinctInt

  template doFixedTest(listImpl: untyped) =
    template checkType(typ: untyped): untyped =
      type MyList = typ.listImpl
      var
        small, large: MyList

      let
        emptyBytes = SSZ.encode(small)
        emptyRoot = hash_tree_root(small)

      check small.add(10.typ)

      for i in 0..<100:
        check large.add(i.typ)

      let
        sroot = hash_tree_root(small)
        lroot = hash_tree_root(large)

      check:
        sroot == hash_tree_root(small.data)
        lroot == hash_tree_root(large.data)

      var
        sbytes = SSZ.encode(small)
        lbytes = SSZ.encode(large)
        sloaded = SSZ.decode(sbytes, MyList)
        lloaded = SSZ.decode(lbytes, MyList)

      check:
        sroot == hash_tree_root(sloaded)
        lroot == hash_tree_root(lloaded)

      # Here we smoke test that the cache is reset correctly even when reading
      # into an existing instance - the instances are size-swapped so the reader
      # will have some more work to do
      readSszValue(sbytes, lloaded)
      readSszValue(lbytes, sloaded)

      check:
        lroot == hash_tree_root(sloaded)
        sroot == hash_tree_root(lloaded)

      readSszValue(emptyBytes, sloaded)
      check:
        emptyRoot == hash_tree_root(sloaded)

    checkType uint64
    checkType DistinctInt

  test "HashList fixed":
    template listImpl[T](t: typedesc[T]): auto =
      HashList[T, 1024]

    doFixedTest listImpl

  test "HashSeq fixed":
    template listImpl[T](t: typedesc[T]): auto =
      HashSeq[T]

    doFixedTest listImpl

  template doVariableTest[MyList](t: typedesc[MyList]) =
    var
      small, large: MyList

    let
      emptyBytes = SSZ.encode(small)
      emptyRoot = hash_tree_root(small)

    check small.add(NonFixed())

    for i in 0..<100:
      check large.add(NonFixed())

    let
      sroot = hash_tree_root(small)
      lroot = hash_tree_root(large)

    check:
      sroot == hash_tree_root(small.data)
      lroot == hash_tree_root(large.data)

    var
      sbytes = SSZ.encode(small)
      lbytes = SSZ.encode(large)
      sloaded = SSZ.decode(sbytes, MyList)
      lloaded = SSZ.decode(lbytes, MyList)

    check:
      sroot == hash_tree_root(sloaded)
      lroot == hash_tree_root(lloaded)

    # Here we smoke test that the cache is reset correctly even when reading
    # into an existing instance - the instances are size-swapped so the reader
    # will have some more work to do
    readSszValue(sbytes, lloaded)
    readSszValue(lbytes, sloaded)

    check:
      lroot == hash_tree_root(sloaded)
      sroot == hash_tree_root(lloaded)

    readSszValue(emptyBytes, sloaded)
    check:
      emptyRoot == hash_tree_root(sloaded)

    template checkReject(encoded: string): untyped =
      checkpoint encoded
      expect(SszError):
        var x: HashSeq[List[uint64, 1024]]
        readSszBytes(utils.fromHex(encoded), x)
      expect(SszError):
        var x: HashList[List[uint64, 1024], 1024]
        readSszBytes(utils.fromHex(encoded), x)
      expect(SszError):
        var x: List[List[uint64, 1024], 1024]
        readSszBytes(utils.fromHex(encoded), x)

    # < `offsetSize`
    checkReject "00"
    checkReject "0000"
    checkReject "000000"

    # Invalid offsets (too small)
    checkReject "00000000"
    checkReject "01000000"
    checkReject "02000000"
    checkReject "03000000"

    # Invalid offsets (too large)
    checkReject "05000000"
    checkReject "06000000"
    checkReject "07000000"
    checkReject "08000000"
    checkReject "09000000"

    # Invalid offsets (too small) with extra data
    checkReject "0000000000"
    checkReject "0100000000"
    checkReject "0200000000"
    checkReject "0300000000"

    # Valid offset with extra data
    checkReject "0400000000"

    # Invalid offsets (too large) with extra data
    checkReject "0500000000"
    checkReject "0600000000"
    checkReject "0700000000"
    checkReject "0800000000"
    checkReject "0900000000"

    # Invalid second offsets
    checkReject "0800000000000000"
    checkReject "0800000004000000"
    checkReject "0800000007000000"
    checkReject "0800000009000000"

    # Invalid second offsets with extra data
    checkReject "090000000900000000"
    checkReject "0900000009000000FF"
    checkReject "0A0000000A0000000000"
    checkReject "0A0000000A000000FFFF"
    checkReject "0B0000000B000000000000"
    checkReject "0B0000000B000000FFFFFF"

  test "HashList variable":
    doVariableTest HashList[NonFixed, 1024]

  test "HashSeq variable":
    doVariableTest HashSeq[NonFixed]

suite "underlong values":
  template testit(t: auto) =
    test "Underlong SSZ.decode: " & type(t).name():
      let encoded = SSZ.encode(t)
      expect(SszError):
        discard SSZ.decode(encoded[0..^2], type t)

    test "Underlong readSszBytes: " & type(t).name():
      let encoded = SSZ.encode(t)
      var t2: type t
      expect(SszError):
        readSszBytes(encoded[0..^2], t2)

    test "Overlong SSZ.decode: " & type(t).name():
      type S = typeof toSszType(t)
      when S isnot BasicType | BitArray | array | HashArray | BitList | Simple:
        let encoded = SSZ.encode(t)
        expect(SszError):
          discard SSZ.decode(encoded & @[32'u8], type t)
      else:
        skip # TODO Difference between decode and readSszBytes needs revisiting

    test "Overlong readSszBytes: " & type(t).name():
      type S = typeof toSszType(t)
      when S isnot BitList | Simple:
        let encoded = SSZ.encode(t)
        var t2: type t
        expect(SszError):
          readSszBytes(encoded & @[32'u8], t2)
      else:
        skip # TODO Difference between decode and readSszBytes needs revisiting

  # All SszType types
  testit(default(bool))
  testit(default(uint8))
  testit(default(uint16))
  testit(default(uint32))
  testit(default(uint64))
  testit(default(UInt128))
  testit(default(UInt256))
  testit(default(DistinctInt))
  testit(default(array[32, uint8]))
  testit(default(HashArray[32, uint8]))
  testit(List[uint64, 32].init(@[42'u64]))
  testit(List[DistinctInt, 32].init(@[42.DistinctInt]))
  testit(HashList[uint64, 32].init(@[42'u64]))
  testit(HashList[DistinctInt, 32].init(@[42.DistinctInt]))
  testit(@[42'u64])
  testit(HashSeq[uint64].init(@[42'u64]))
  testit(@[42.DistinctInt])
  testit(HashSeq[DistinctInt].init(@[42.DistinctInt]))
  testit(default(BitArray[32]))
  testit(BitList[32].init(10))
  testit(default(Simple))
  # TODO testit((32'u8, )) fails with a semcheck bug

suite "Distinct":
  test "HashArray":
    let
      a = default(HashArray[32, uint64])
      b = default(HashArray[32, DistinctInt])
    check sizeof(a) == sizeof(b)

  test "Digest":
    type
      MockDigest = object
        data: array[32*8, byte]

    var
      x: Digest
      y: MockDigest
      xx: Digest
      yy: MockDigest

    let
      encodedX = SSZ.encode(x)
      encodedY = SSZ.encode(y)

    check encodedX != encodedY

    readSszBytes(encodedX, xx)
    readSszBytes(encodedY, yy)

    check xx == x
    check yy == y

  test "Object with distinct field":
    type
      ObjectWithDistinctField = object
        color: DistinctInt

    let
      obj = ObjectWithDistinctField(color: DistinctInt 123)
      encodedObj = SSZ.encode(obj)

    var xx: ObjectWithDistinctField
    readSszBytes(encodedObj, xx)

    check xx == obj

  test "ByteSeq JSON round-trip":
    let
      obj = ByteSeq @[byte 0xde, 0xad, 0xbe, 0xef]
      encodedObj = Json.encode(obj)

    check:
      encodedObj == "\"0xdeadbeef\""
      Json.encode(distinctBase(obj)) == "[222,173,190,239]"
      Json.encode([obj, obj]) == "[\"0xdeadbeef\",\"0xdeadbeef\"]"
      Json.decode(encodedObj, ByteSeq) == obj

  test "List JSON round-trip and limits":
    let
      list = List[uint8, 2].init(@[1'u8, 2])
      byteList = ByteList[2].init(@[byte 1, 2])
      byteVector = ByteVector[2]([byte 1, 2])

    check:
      Json.encode(list) == "[1,2]"
      Json.encode(byteList) == "\"0x0102\""
      Json.encode(byteVector) == "\"0x0102\""
      Json.decode("[1,2]", List[uint8, 2]) == list
      Json.decode("\"0x0102\"", ByteList[2]) == byteList
      Json.decode("\"0x0102\"", ByteVector[2]) == byteVector
      Json.encode(Json.decode("\"0x0102\"", ByteList[Limit 2])) == "\"0x0102\""

    expect SerializationError:
      discard Json.decode("[1,2,3]", List[uint8, 2])
    expect SerializationError:
      discard Json.decode("[1,2,3]", HashList[uint8, 2])
    expect SerializationError:
      discard Json.decode("\"0x010203\"", ByteList[2])
    expect SerializationError:
      discard Json.decode("\"0x01\"", ByteVector[2])
    expect SerializationError:
      discard Json.decode("\"0x010203\"", ByteVector[2])

  test "Hex JSON strictness":
    check:
      Json.decode("\"0xABcd\"", ByteSeq) == ByteSeq @[byte 0xab, 0xcd]
      Json.decode("\"\\u0030x\\u0061b\"", ByteSeq) == ByteSeq @[byte 0xab]
      Json.decode("\"\\u0030x\\u0061b\"", ByteVector[1]) ==
        ByteVector[1]([byte 0xab])
    for hex in ["\"\"", "\"0102\"", "\"0X01\"", "\"0x0\"", "\"0xzz\"",
                "\" 0x01\"", "\"0x0x01\""]:
      expect SerializationError:
        discard Json.decode(hex, ByteSeq)
      expect SerializationError:
        discard Json.decode(hex, ByteList[2])
      expect SerializationError:
        discard Json.decode(hex, ByteVector[1])
      expect SerializationError:
        discard Json.decode(hex, BitSeq)
      expect SerializationError:
        discard Json.decode(hex, BitList[8])
      expect SerializationError:
        discard Json.decode(hex, BitArray[8])

  test "Bit JSON round-trip and validity":
    var
      bitSeq = BitSeq.init(3)
      bitList = BitList[4].init(3)
      bitArray: BitArray[4]
    bitSeq.setBit(1)
    bitList.setBit(1)
    bitArray.setBit(1)

    check:
      Json.encode(bitSeq) == "\"0x0a\""
      Json.encode(bitList) == "\"0x0a\""
      Json.encode(bitArray) == "\"0x02\""
      Json.decode("\"0x0a\"", BitSeq) == bitSeq
      Json.decode("\"0x0a\"", BitList[4]) == bitList
      Json.decode("\"0x02\"", BitArray[4]) == bitArray
      Json.encode(Json.decode("\"0x10\"", BitList[4])) == "\"0x10\""

    # Empty, or trailing zero byte without termination bit
    for hex in ["\"0x\"", "\"0x00\"", "\"0x0a00\""]:
      expect SerializationError:
        discard Json.decode(hex, BitSeq)
      expect SerializationError:
        discard Json.decode(hex, BitList[16])
    # Too many bits or bytes, wrong size
    for hex in ["\"0x20\"", "\"0x0a01\""]:
      expect SerializationError:
        discard Json.decode(hex, BitList[4])
    for hex in ["\"0x\"", "\"0x12\"", "\"0x0202\""]:
      expect SerializationError:
        discard Json.decode(hex, BitArray[4])

  test "ByteList and ByteVector SSZ":
    type
      ByteFields = object
        list: ByteList[2]
        vector: ByteVector[2]
      BaseFields = object
        list: List[byte, 2]
        vector: array[2, byte]

    let
      obj = ByteFields(
        list: ByteList[2].init(@[byte 1, 2]),
        vector: ByteVector[2]([byte 3, 4]))
      base = BaseFields(
        list: List[byte, 2].init(@[byte 1, 2]),
        vector: [byte 3, 4])

    check:
      SSZ.encode(obj) == SSZ.encode(base)
      SSZ.decode(SSZ.encode(obj), ByteFields) == obj
      hash_tree_root(obj) == hash_tree_root(base)
      hash_tree_root(obj.list) == hash_tree_root(base.list)
      hash_tree_root(obj.vector) == hash_tree_root(base.vector)

    expect SszError:
      discard SSZ.decode(@[byte 1, 2, 3], ByteList[2])
    expect SszError:
      discard SSZ.decode(@[byte 1], ByteVector[2])

  test "ByteSeq and ByteList add / setLen":
    var
      byteSeq: ByteSeq
      byteList: ByteList[2]
    byteSeq.add 1
    byteSeq.setLen 3

    check:
      byteSeq == ByteSeq @[byte 1, 0, 0]
      byteList.add 1
      byteList.setLen 2
      not byteList.add 3
      not byteList.setLen 3
      byteList == ByteList[2].init(@[byte 1, 0])

  test "readSszBytes overload works in nested objects":
    check:
      SSZ.decode(SSZ.encode(Simple()), Simple).ignored != ""
      SSZ.decode(SSZ.encode(Nested()), Nested).simple.ignored != ""

suite "Array index types":
  template roundtrip(T: type, value: T) =
    let encoded = SSZ.encode(value)
    check:
      encoded == SSZ.encode(@value)
      SSZ.decode(encoded, T) == value

  template doTest(I: typed): untyped =
    roundtrip(array[I, uint64], [1'u64, 2, 3])
    roundtrip(array[I, bool], [false, true, true])
    roundtrip(array[I, List[byte, 4]], [
      List[byte, 4].init(@[]), List[byte, 4].init(@[byte 1]),
      List[byte, 4].init(@[byte 2, 3])])

  test "uint64":
    doTest(3'u64)

  test "enum":
    doTest(SomeEnum)

  test "non-0 low":
    doTest(3..5)
