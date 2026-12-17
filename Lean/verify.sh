#!/usr/bin/env bash
# Supported verification route: the serial script tested in a fresh project.
set -euo pipefail
cd "$(dirname "$0")"
exec bash verify-serial.sh "$@"
