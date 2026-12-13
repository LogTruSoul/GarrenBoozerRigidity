"""Verify the paper in this checkout using the tracked library snapshot."""

import sys

from check_release import ROOT, VENDOR, check_vendor

if __name__ == "__main__":
    check_vendor()
    sys.path.insert(0, str(VENDOR / "scripts"))
    from verify import verify

    verify(ROOT, VENDOR)
