#!/bin/bash
# Lake 4.36 masks /run/user, but the container has no such mount point.
# Mask all of /run with an empty tmpfs before Lake masks /run/user.
# Pass all original isolation flags to the system bubblewrap.
set -eu
args=()
inserted=0
while [ "$#" -gt 0 ]; do
  if [ "$1" = --tmpfs ] && [ "${2-}" = /run/user ] && [ "$inserted" = 0 ]; then
    args+=(--tmpfs /run)
    inserted=1
  fi
  args+=("$1")
  shift
done
test "$inserted" = 1
exec /usr/bin/bwrap "${args[@]}"
