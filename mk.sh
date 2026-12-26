#!/bin/sh
rm -f build/cl-shanks
make SBCL=${SBCL:-/opt/sbcl/bin/sbcl} > /tmp/mk.log 2>&1 && [ -x build/cl-shanks ] && echo "built" && exit 0
echo "BUILD FAILED"; grep -A7 "caught ERROR\|Unhandled\|READ error" /tmp/mk.log | cut -c1-200 | head -40; exit 1
