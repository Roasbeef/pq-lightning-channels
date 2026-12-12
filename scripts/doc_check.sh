#!/usr/bin/env bash
# Checks the documentation: every relative markdown link resolves, every
# wiki page starts with frontmatter that has the four required keys and a
# known type, and docs/index.md lists every markdown file under docs/ other
# than itself. Lake's .lake directories, which hold fetched dependencies and
# build output and are not tracked, are skipped. Run by make check, from any
# directory.
set -u

cd "$(dirname "$0")/.."
status=0

# Links. Targets are pulled out of ](...), anchors dropped, URLs and bare
# anchors skipped.
while IFS= read -r file; do
	dir=$(dirname "$file")
	while IFS= read -r target; do
		path=${target%%#*}
		[ -z "$path" ] && continue
		case "$path" in
		http://* | https://* | mailto:*) continue ;;
		esac
		if [ ! -e "$dir/$path" ]; then
			echo "broken link: $file -> $target"
			status=1
		fi
	done < <(grep -o '\]([^)]*)' "$file" | sed 's/^](//; s/)$//')
done < <(find . -name '*.md' -not -path './.git/*' -not -path './pmodel/PGenerated/*' -not -path '*/.lake/*')

# Frontmatter of the wiki pages.
while IFS= read -r page; do
	if [ "$(head -n 1 "$page")" != "---" ]; then
		echo "no frontmatter: $page"
		status=1
		continue
	fi
	front=$(awk 'NR == 1 { next } /^---$/ { exit } { print }' "$page")
	for key in title type updated sources; do
		if ! printf '%s\n' "$front" | grep -q "^$key:"; then
			echo "frontmatter lacks $key: $page"
			status=1
		fi
	done
	kind=$(printf '%s\n' "$front" | sed -n 's/^type: *//p')
	case "$kind" in
	overview | concept | implementation | source | questions) ;;
	*)
		echo "unknown frontmatter type '$kind': $page"
		status=1
		;;
	esac
done < <(find docs/wiki -name '*.md' 2>/dev/null)

# The catalog.
if [ ! -f docs/index.md ]; then
	echo "missing docs/index.md"
	status=1
else
	while IFS= read -r doc; do
		rel=${doc#docs/}
		[ "$rel" = "index.md" ] && continue
		if ! grep -qF "($rel)" docs/index.md; then
			echo "not in docs/index.md: $doc"
			status=1
		fi
	done < <(find docs -name '*.md' -not -path '*/.lake/*' | sort)
fi

[ "$status" -eq 0 ] && echo "doc-check: ok"
exit "$status"
