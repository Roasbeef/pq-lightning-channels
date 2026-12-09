import PqChannels.Vectors.Data

/-!
# The differential check

The build fails here if the Lean model disagrees with the Go ledger on any
recorded call, or if the data file is cut short. `#eval failures all` lists
the cases that disagree.
-/

namespace PqChannels.Ledger.Vectors

#guard all.size == count
#guard (all.filter fun c => c.want.toBool).size == okCount
#guard failures all == []

end PqChannels.Ledger.Vectors
