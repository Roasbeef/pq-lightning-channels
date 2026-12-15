import PqChannels.Vectors.Data

/-!
# The differential check

The build fails here if the Lean model with the bound on offers disagrees
with the Go ledger on any recorded call, if the data file is cut short, or if
the bound refused a different number of calls than the generator recorded.
`#eval failures all` lists the cases that disagree.
-/

namespace PqChannels.Ledger.Vectors

#guard all.size == count
#guard (all.filter fun c => c.want.toBool).size == okCount
#guard (all.filter fun c => match c.want with
  | .error .cannotAfford => true
  | _ => false).size == unaffordableCount
#guard failures all == []

end PqChannels.Ledger.Vectors
