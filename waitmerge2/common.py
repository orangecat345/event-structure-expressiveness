"""Helpers for the offline replay. Treat archived files as read-only."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent

def need(ok, why):
    if not ok:
        raise ValueError(why)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read_json(name):
    return json.loads((HERE / name).read_bytes())

def write(name, data):
    path = HERE / name
    if path.is_relative_to(HERE):
        raise ValueError("Replay must use a temporary folder")
    path.write_bytes((data.rstrip()+'\n').encode())
