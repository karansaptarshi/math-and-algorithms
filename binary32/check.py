"""Compare each block of binary32 outputs with the supplied reference digests."""
import argparse
import ctypes
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BLOCK = 1 << 20
FUNCTIONS = ("sigmoid", "tanh", "exp")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="Check all 4096 blocks per function")
    args = parser.parse_args()
    if sys.byteorder != "little":
        raise SystemExit("Use a little-endian host for this digest format.")
    # Each block represents one contiguous interval of unsigned bit patterns.
    blocks = range(4096) if args.full else (0, 1008, 1016, 1023, 2047, 2048, 3064, 4095)
    reference = HERE / "upstream"
    for line in (reference / "reference-manifest.sha256").read_text().splitlines():
        expected, relpath = line.split()
        if hashlib.sha256((reference / relpath).read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Reference digest file changed: {relpath}")
    out = (ctypes.c_uint32 * BLOCK)()
    with TemporaryDirectory() as temp:
        for source in ("entry.c", "compact/entry.c"):
            wrapper = Path(temp) / "wrapper.c"
            libpath = Path(temp) / (Path(source).parent.name + "check.so")
            text = '#include <stdint.h>\n#include <stdbool.h>\n#include "entry.c"\n'
            for name in FUNCTIONS:
                text += (f"void run_{name}(uint32_t start, uint32_t *out) {{\n"
                         f"  for (uint32_t i=0; i<{BLOCK}; i++) out[i]=eik_{name}(start+i);\n"
                         "}\n")
            wrapper.write_text(text)
            subprocess.run([os.getenv("CC", "cc"), "-O3", "-std=c11", "-fPIC", "-shared",
                            "-I", str((HERE / source).parent), str(wrapper), "-o", str(libpath)], check=True)
            lib = ctypes.CDLL(str(libpath))
            for name in FUNCTIONS:
                run = getattr(lib, f"run_{name}")
                run.argtypes = [ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
                run.restype = None
                digests = (reference / "reference" / f"{name}.digest").read_bytes()
                if len(digests) != 4096 * 32:
                    raise SystemExit("Unexpected digest count")
                for i in blocks:
                    run(i * BLOCK, out)
                    if hashlib.sha256(out).digest() != digests[32*i:32*(i+1)]:
                        raise SystemExit(f"{source} {name} mismatch in block {i}")
                print(f"{source} {name} matched {len(blocks):,} blocks ({len(blocks)*BLOCK:,} inputs)", flush=True)


if __name__ == "__main__":
    main()
