# The SHRINCS specification

Pointer, not a copy.

- Source: https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md,
  read at that commit.
- Read: the overview, performance, rationale and parameters sections
  (docs/design.md). Not read: the algorithms and the state-management
  section.
- Numbers taken from it: the stateful signature range of 548 to 4,619
  bytes, the stateless 5,777 bytes, 1,707,229 SHA-256 compressions for an
  average stateless signature, 547,649,022 compressions to generate a
  depth-20 tree, 34,502,142 at depth 16, and a cheapest key generation of
  309,054 compressions. All are in docs/design.md; the repository's own
  measurements are in the wiki's page on the cost of signing.
- The implementation the Go code uses is a separate source, btcd pull
  request 2707, recorded in
  [2026-12-07-btcd-pr-2707-shrincs.md](2026-12-07-btcd-pr-2707-shrincs.md).
