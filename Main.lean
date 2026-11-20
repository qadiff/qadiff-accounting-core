import AccountingCore.Protocol

open AccountingCore.Protocol

private def readRequest (stdin : IO.FS.Stream) : IO (Except String String) := do
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then
      break
    if bytes.size + chunk.size > maxCheckRequestBytes then
      return .error "LIMIT: request exceeds 256 MiB"
    bytes := bytes ++ chunk
  match String.fromUTF8? bytes with
  | some request => return .ok request
  | none => return .error "UTF8: request must be UTF-8"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let result := match ← readRequest stdin with
    | .ok request => response request
    | .error error => errorResponse error
  stdout.putStrLn result.compress
