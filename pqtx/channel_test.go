package pqtx

import (
	"encoding/hex"
	"testing"

	"github.com/roasbeef/pq-lightning-channels/pqscript"
	"github.com/stretchr/testify/require"
)

// lock returns n as a lock value.
func lock(t *testing.T, n uint32) pqscript.LockValue {
	t.Helper()
	l, err := pqscript.NewLockValue(n)
	require.NoError(t, err)

	return l
}

// TestCommitmentOrder checks the parts of the output order the vectors do
// not pin: a balance equal to the dust limit is kept, two entries with the
// same amount and script are ordered by expiry, and IndexOf follows the
// order.
func TestCommitmentOrder(t *testing.T) {
	var hash [32]byte
	cm := Commitment{
		ToLocal:   1000,
		ToRemote:  999,
		DustLimit: 1000,
		Entries: []Entry{
			{Offered: true, PaymentHash: &hash, Amount: 5000,
				Expiry: lock(t, 700)},
			{Offered: true, PaymentHash: &hash, Amount: 5000,
				Expiry: lock(t, 600)},
		},
	}

	var roles []Role
	for _, c := range cm.Ordered(testRule) {
		roles = append(roles, c.Role)
	}
	require.Equal(t, []Role{
		{Kind: RoleAnchor},
		{Kind: RoleToLocal},
		{Kind: RoleEntry, Entry: 1},
		{Kind: RoleEntry, Entry: 0},
	}, roles)

	i, ok := cm.IndexOf(testRule, Role{Kind: RoleEntry, Entry: 0})
	require.True(t, ok)
	require.Equal(t, 3, i)

	_, ok = cm.IndexOf(testRule, Role{Kind: RoleToRemote})
	require.False(t, ok)
}

// TestObscuringFactor checks the factor against the test vector of BOLT 3,
// appendix C.
func TestObscuringFactor(t *testing.T) {
	open, err := hex.DecodeString("034f355bdcb7cc0af728ef3cceb9615d" +
		"90684bb5b2ca5f859ab0f0b704075871aa")
	require.NoError(t, err)
	accept, err := hex.DecodeString("032c0b7cf95324a07d05398b240174dc" +
		"0c2be444d96b159aa6c7f7b1e668680991")
	require.NoError(t, err)

	require.Equal(t, uint64(0x2bb038521914), ObscuringFactor(open, accept))
}
