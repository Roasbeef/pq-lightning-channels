import PqChain.Shrincs.Vectors
import PqChain.Shrincs.Run
/-!
  # `lake exe pqchain-shrincs`

  Replays `vectors/shrincs.csv` through the Lean signer (see
  `PqChain/Shrincs/Vectors.lean`) and prints one line per row and the time
  each took, then runs the channel with real SHRINCS signatures
  (`PqChain/Shrincs/Run.lean`) and prints one line per check. Exits with
  status 1 if any check fails. The path of the file may
  be given as the first argument; it defaults to `vectors/shrincs.csv`, which
  is where `make chain` runs it from.
-/

open PqChain.Shrincs BtcLean.Shrincs

/-- Run every row, generating each key once for the consecutive rows that
share its seed, layout and mode. -/
def runVectors (rows : List Row) : IO Nat := do
  let mut failures := 0
  let mut key : Option (List UInt8 × Layout × Mode × LayoutKey) := none
  for r in rows do
    let start ← IO.monoMsNow
    let k := match key with
      | some (s, t, m, k) =>
        if s == r.seed && t == r.layout && m == r.mode then some k
        else LayoutKey.generate r.seed r.layout r.mode
      | none => LayoutKey.generate r.seed r.layout r.mode
    match k with
    | none =>
      IO.println s!"FAIL {r.name}: no key for the seed and layout"
      failures := failures + 1
    | some k =>
      key := some (r.seed, r.layout, r.mode, k)
      let errs := checkRow k r
      let ms := (← IO.monoMsNow) - start
      if errs.isEmpty then IO.println s!"ok   {r.name} ({ms} ms)"
      else
        for e in errs do IO.println s!"FAIL {e}"
        failures := failures + errs.length
  return failures

/-- Run the channel with real SHRINCS signatures and print each check. -/
def runChannel : IO Nat := do
  let start ← IO.monoMsNow
  match Run.Keys.generate with
  | none =>
    IO.println "FAIL channel run: a key could not be generated"
    return 1
  | some K =>
    let mut failures := 0
    for (name, ok) in K.report do
      if ok then IO.println s!"ok   channel: {name}"
      else
        IO.println s!"FAIL channel: {name}"
        failures := failures + 1
    let ms := (← IO.monoMsNow) - start
    IO.println s!"{K.report.length} channel checks with real SHRINCS signatures, {failures} failures, {ms} ms"
    return failures

def main (args : List String) : IO UInt32 := do
  let path := args.headD "vectors/shrincs.csv"
  let text ← IO.FS.readFile path
  match parseFile text with
  | .error e =>
    IO.println s!"FAIL {path}: {e}"
    return 1
  | .ok rows =>
    let start ← IO.monoMsNow
    let failures ← runVectors rows
    let ms := (← IO.monoMsNow) - start
    IO.println s!"{rows.length} vectors from btcd, {failures} failures, {ms} ms"
    let channelFailures ← runChannel
    return if failures + channelFailures = 0 then 0 else 1
