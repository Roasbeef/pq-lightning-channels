package pqscript

import (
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
