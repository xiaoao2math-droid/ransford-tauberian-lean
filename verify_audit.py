#!/usr/bin/env python3
"""Verify that every explicitly requested axiom audit was printed and is standard."""
from pathlib import Path
import re, sys
root=Path(__file__).resolve().parent
logs=root/"logs"
allowed={"propext","Classical.choice","Quot.sound"}
count=0
sources=sorted(list(root.glob("Ransford*.lean"))+list(root.glob("Revised*.lean")))
for p in sources:
    stem=p.stem
    path=logs/(stem+".log")
    if not path.exists():
        path=logs/(stem.removeprefix("Ransford")+"-check.log")
    output=path.read_text()
    src=p.read_text()
    expect=len(re.findall(r"^#print axioms",src,re.M))
    if re.search(r"(?:^|\s)(?:error:|warning:)|sorryAx",output):
        raise SystemExit(f"Unexpected diagnostic in {path.name}")
    actual=0
    for line in output.splitlines():
        if "depends on axioms:" in line:
            axioms=line.split("depends on axioms:",1)[1].strip().strip("[]")
            if not set(a.strip() for a in axioms.split(",") if a.strip())<=allowed:
                raise SystemExit(f"Unexpected axiom: {line}")
            actual+=1
        elif "does not depend on any axioms" in line: actual+=1
    if actual!=expect: raise SystemExit(f"{stem}: expected {expect} audits, found {actual}")
    count+=actual
print(f"Verified {len(sources)} source files and {count} explicit audit declarations")
