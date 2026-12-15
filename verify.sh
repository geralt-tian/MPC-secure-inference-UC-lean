#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build
lake env lean -DwarningAsError=true Demo.lean
lake env lean -DwarningAsError=true Audit.lean
