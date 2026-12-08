package chanfsm

import (
	"flag"
	"os"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

// update rewrites the transition table in README.md from the code.
var update = flag.Bool("update", false, "rewrite the transition table in "+
	"README.md")

// The markers around the generated table in README.md.
const (
	tableStart = "<!-- transition table: generated, run go test " +
		"./chanfsm/ -run TestReadmeTable -update -->\n"
	tableEnd = "<!-- end of transition table -->\n"
)

// TestReadmeTable checks that README.md holds the table as the code
// renders it, so the document cannot drift from Transitions.
func TestReadmeTable(t *testing.T) {
	readme, err := os.ReadFile("README.md")
	require.NoError(t, err)

	md := Transitions.RenderMarkdown()
	md = md[strings.Index(md, "\n\n")+2:]

	doc := string(readme)
	start := strings.Index(doc, tableStart)
	end := strings.Index(doc, tableEnd)
	require.True(t, start >= 0 && end > start, "markers missing")

	want := doc[:start+len(tableStart)] + "\n" + md + "\n" + doc[end:]
	if *update {
		require.NoError(t, os.WriteFile("README.md", []byte(want),
			0o644))
		return
	}
	require.Equal(t, want, doc, "README.md is stale: run go test "+
		"./chanfsm/ -run TestReadmeTable -update")
}
