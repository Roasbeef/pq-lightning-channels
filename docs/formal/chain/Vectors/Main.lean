import Vectors.Wire
import Vectors.Script
import Vectors.Tx
/-!
  # The vector emitter

  Writes `wire.json`, `script.json` and `tx.json` into the directory given
  as the first argument. Each file is computed by this package's
  definitions from a fixed seed, so a run on an unchanged tree writes the
  same bytes. `make vectors` at the repository root runs this with
  `lake env lean --run` and writes `testdata/vectors`; `make vectors-check`
  writes to a temporary directory and fails if the files differ from the
  committed ones.
-/

open Lean

/-- Write one file, pretty-printed, with a final newline. -/
def writeJson (dir name : String) (j : Json) : IO Unit :=
  IO.FS.writeFile (System.FilePath.mk dir / name) (j.pretty ++ "\n")

/-- Write the three files. -/
def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  writeJson dir "wire.json" (Vectors.Wire.all 1)
  writeJson dir "script.json" (Vectors.Script.all 2)
  writeJson dir "tx.json" (Vectors.Tx.all 3)
