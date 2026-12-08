#!/usr/bin/env bash
# Extracts the node trace lines from the verbose output of `p check -v`,
# read on standard input, and writes them to standard output.
#
# Every line a node prints starts with "CTRACE <node>". The checker
# prefixes print output with "<PrintLog> ", which this strips along with
# the marker, so each output line is "<node> <in|out|begin> ...". A run
# starts at a "begin" line of each node. pmodel/README.md describes the line
# format.
set -euo pipefail

sed -n 's/^<PrintLog> CTRACE //p'
