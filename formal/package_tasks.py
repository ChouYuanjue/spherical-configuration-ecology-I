"""Compatibility entry point for the whole release."""
from pathlib import Path
import runpy
runpy.run_path(str(Path(__file__).resolve().parents[1]/'scripts'/'release.py'),run_name='__main__')
