"""Launch disposable stdio test peers using this Python, even in paths with spaces."""

import shlex
import sys

# A Unix shebang splits its interpreter path at whitespace. The shell execs
# Python with the literal script path, and Python sees this line as a string.
PREAMBLE = "#!/bin/sh\n" + f"'''exec' {shlex.quote(sys.executable)} \"$0\" \"$@\"\n' '''\n"
