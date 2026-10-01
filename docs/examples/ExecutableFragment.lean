import Dovetail.Protocol.Executable.Cost

/-! Run with:
python3 scripts/resource_limited_run.py -- lake env lean --run docs/examples/ExecutableFragment.lean
The program uses an explicit supplied tape, not an OS random generator. -/
open Dovetail Dovetail.Protocol.Executable

def main : IO Unit := do
  for bit in ([0, 1] : List (Fin 2)) do
    let result := runTape randomBitCode [] 4 (Resources.initialConfig []) [bit, 0, 0, 0]
    IO.println s!"seed={bit.val}, result={repr result.result}, work={result.work}, queries={result.queries}"
  let unfinished := runTape randomBitCode [] 0 (Resources.initialConfig []) []
  IO.println s!"fuel=0, result={repr unfinished.result}, work={unfinished.work}"
