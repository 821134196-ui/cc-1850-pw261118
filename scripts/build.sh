#!/bin/sh
# Build the Coq development and the OCaml checker.
# Run from the repository root:  sh scripts/build.sh
# Override the compiler with e.g.  OCAMLOPT=ocamlopt.opt sh scripts/build.sh
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
COQ="$ROOT/coq"
OCAML="$ROOT/ocaml"
OCAMLOPT=${OCAMLOPT:-ocamlopt}

echo "== Coq =="
cd "$COQ"
coqc -Q . "" Lib.v
coqc -Q . "" Tree.v
coqc -Q . "" Decode.v
coqc -Q . "" Publish.v
coqc -Q . "" ExtCheck.v
coqc -Q . "" Extract.v
echo "coq: OK"

echo "== extracted loader =="
cp decode_ext.ml "$OCAML/decode_ext.ml"
cp decode_ext.mli "$OCAML/decode_ext.mli"

echo "== OCaml =="
# The sources only use the OCaml standard library; no opam packages are
# required.  [build.sh] is POSIX sh; on Windows run the commands from
# README.md, which are the same steps one per line.
cd "$OCAML"
"$OCAMLOPT" -c decode_ext.mli
"$OCAMLOPT" -c decode_ext.ml
"$OCAMLOPT" btree.ml store.ml durability.ml checker.ml -o checker
"$OCAMLOPT" btree.ml store.ml durability.ml checker.ml vercheck.ml -o vercheck
"$OCAMLOPT" btree.ml store.ml durability.ml file_suite.ml -o file_suite
"$OCAMLOPT" btree.ml store.ml decode_ext.ml extract_check.ml -o extract_check
echo "ocaml: OK"
