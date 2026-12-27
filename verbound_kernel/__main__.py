"""Allow python3 -m verbound_kernel <subcommand>."""

from .cli import main

if __name__ == "__main__":
    raise SystemExit(main())
