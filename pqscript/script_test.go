package pqscript

import (
	"crypto/sha256"
	"testing"

	"github.com/stretchr/testify/require"
)

// TestLockValueBound checks that a lock value must be below 2^31, the bound
// of btclean's LockValue, and that the largest one is accepted.
func TestLockValueBound(t *testing.T) {
	l, err := NewLockValue(1<<31 - 1)
	require.NoError(t, err)
	require.Equal(t, uint32(1<<31-1), l.Uint32())

	_, err = NewLockValue(1 << 31)
	require.ErrorIs(t, err, ErrBadLock)
}

// TestFundingHybridHidesPAgg checks that the hybrid funding leaf holds the
// SHA-256 of P_agg and never the key, and that the leaf changes when the key
// does (rule FO3).
func TestFundingHybridHidesPAgg(t *testing.T) {
	var f FundingKeys
	for i := range f.PAgg {
		f.PAgg[i] = byte(i + 1)
	}

	script := f.Tree().Leaves[1].Script()
	digest := sha256.Sum256(f.PAgg[:])
	require.Len(t, script, 137)
	require.Equal(t, []byte{opDup, opSha256, 32}, script[:3])
	require.Equal(t, digest[:], script[3:35])
	require.Equal(t, []byte{opEqualVerify, opCheckSigVerify}, script[35:37])
	require.NotContains(t, string(script), string(f.PAgg[:]))

	f.PAgg[0] ^= 1
	require.NotEqual(t, script, f.Tree().Leaves[1].Script())
}
