// cl-shanks: what __loc gives.
class val _SourceLoc is SourceLoc
  let _file: String
  let _type: String
  let _method: String
  let _line: USize
  let _pos: USize

  new val create(file': String, type': String, method': String, line': USize,
    pos': USize)
  =>
    _file = file'
    _type = type'
    _method = method'
    _line = line'
    _pos = pos'

  fun file(): String => _file
  fun type_name(): String => _type
  fun method_name(): String => _method
  fun line(): USize => _line
  fun pos(): USize => _pos
