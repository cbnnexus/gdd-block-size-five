"""Replay the formal reduction in a clean subdirectory. No network or packages."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent

def main():
    path = shutil.which(sys.argv[1] if len(sys.argv)>1 else "lean")
    if path is None:
        raise SystemExit("Pass the path to Lean 4.9.0 as the first argument.")
    lean = str(Path(path).resolve())
    modules = ["Color", "Profile", "Cases", "Reduction", "Local", "Input"]
    with TemporaryDirectory(dir=ROOT) as temp:
        d = Path(temp)
        env = dict(os.environ, LEAN_PATH=temp, TMP=temp, TEMP=temp,
                   CUDA_VISIBLE_DEVICES="-1", PYTHONDONTWRITEBYTECODE="1")
        def call(*cmd, echo=True):
            result = subprocess.run(cmd, cwd=d, env=env, capture_output=True,
                                    encoding="utf-8", timeout=120)
            if result.stderr:
                print(result.stderr, file=sys.stderr)
            if (echo or result.returncode) and result.stdout:
                print(result.stdout.rstrip(),flush=True)
            result.check_returncode()
            if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
                raise RuntimeError("Unfinished Lean proof")
            return result.stdout

        for src in [m+".lean" for m in modules]+["profiles.py","make_plans.py"]:
            shutil.copyfile(ROOT/src,d/src)
        call(lean,"--version")
        call(sys.executable,"-B","profiles.py",echo=False)
        if (ROOT/"profiles.txt").exists():
            if (ROOT/"profiles.txt").read_text() != (d/"profiles.txt").read_text():
                raise RuntimeError("Stored profiles.txt differs from fresh generation")
        call(sys.executable,"-B","make_plans.py")
        if (ROOT/"Cases.lean").read_text(encoding="utf-8") != (d/"Cases.lean").read_text(encoding="utf-8"):
            raise RuntimeError("Cannot regenerate Cases.lean")
        for m in modules[:-1]:
            print("Building",m,flush=True)
            call(lean,"-j1","-o",m+".olean",m+".lean")
        out = call(lean,"-j1","--run","Input.lean")
        if "'Profiles.searchReduction' depends on axioms" not in out or "profiles.txt matches Lean" not in out:
            raise RuntimeError("Incomplete Lean run")
        print("Reduction complete. This does not run or prove the C++ exclusions.")

if __name__ == "__main__":
    main()

