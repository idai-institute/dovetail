import Dovetail.Exchange.Auction.Exec

/-! Measurement-only batch runner (not part of the trust path): reads a JSON array of executor inputs
and prints a JSON array of outputs, one per input, using the same `process` as the executor. -/
namespace Dovetail.Exchange.Auction.Batch
open Lean Dovetail.Exchange.Auction.Exec

def serveBatch (code : Code) : IO UInt32 := do
  let text ← readAll (← IO.getStdin)
  match Json.parse text >>= (fun j => j.getArr?) with
  | .error message =>
    IO.eprintln s!"error: {message}"
    pure 1
  | .ok inputs =>
    let outs := inputs.map fun input => match process code input with
      | .ok out => out
      | .error message => Json.mkObj [("error", Json.str message)]
    IO.println (Json.arr outs).compress
    pure 0

end Dovetail.Exchange.Auction.Batch
