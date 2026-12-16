module

public import Init.System.IO

@[expose] public section

namespace Togepi

structure Output where
  exitCode : UInt32
  stdout : String
  stderr : String

def spawn (cmd : String) (args : Array String) (input : String := "") : IO Output := do
  let child ← IO.Process.spawn { cmd, args, stdin := .piped, stdout := .piped, stderr := .piped }
  let stdout ← IO.asTask child.stdout.readToEnd
  let stderr ← IO.asTask child.stderr.readToEnd
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  let exitCode ← child.wait
  return ⟨exitCode, ← IO.ofExcept stdout.get, ← IO.ofExcept stderr.get⟩

end Togepi
