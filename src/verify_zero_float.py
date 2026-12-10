"""
Unified AST-pure Zero-Float Exact-Q Verification Harness & Manifest Generator
for Complex Polydisc Slicing Resilience in l_p^n(C) (p >= 20, Exact Slope c_* = 1/(6 ln 2)).

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
import sys

FORBIDDEN_IMPORTS = {"math", "numpy", "scipy", "mpmath", "decimal", "fractions", "cmath", "statistics"}
FORBIDDEN_CALLS = {"float", "complex", "round"}


def audit_zero_float_ast(filepath: str) -> dict:
    """C01: Strict AST purity audit guaranteeing zero floats, zero binary /, zero **, zero float imports."""
    with open(filepath, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=filepath)
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.Pow)):
            violations.append(f"line {node.lineno}: forbidden binary operator {type(node.op).__name__}")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            violations.append(f"line {node.lineno}: forbidden augassign {type(node.op).__name__}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(f"line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
    sha256 = hashlib.sha256(src.encode("utf-8")).hexdigest()
    return {
        "file": os.path.basename(filepath),
        "sha256": sha256,
        "lines": len(src.splitlines()),
        "violations": violations,
        "ast_pure": len(violations) == 0,
    }


def sha256_file(filepath: str) -> str:
    h = hashlib.sha256()
    with open(filepath, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    src_dir = os.path.dirname(os.path.abspath(__file__))
    root_dir = os.path.dirname(src_dir)
    cert_dir = os.path.join(root_dir, "certificates")
    os.makedirs(cert_dir, exist_ok=True)

    core_files = [
        os.path.join(src_dir, "fp_iv.py"),
        os.path.join(src_dir, "cert_complex_polydisc.py"),
        os.path.join(src_dir, "verify_zero_float.py"),
    ]
    ast_reports = [audit_zero_float_ast(p) for p in core_files]
    for rep in ast_reports:
        if not rep["ast_pure"]:
            print(f"AST AUDIT FAILED for {rep['file']}:", rep["violations"][:10], flush=True)
            sys.exit(1)
        print(f"C01 AST PURE: {rep['file']} ({rep['lines']} lines, sha256={rep['sha256'][:16]}...)", flush=True)

    cert_path = os.path.join(cert_dir, "complex_polydisc_certificate.json")
    if not os.path.exists(cert_path):
        print("Certificate not generated yet (AST audit passed).", flush=True)
        return

    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    assert cert["all_verified"] is True
    assert all(r["ok"] is True for r in cert["modules_1_2_3"])
    assert all(r["ok"] is True for r in cert["module_4_regime_ii"])
    assert all(r["ok"] is True for r in cert["module_5_p0_brackets"])

    manifest = {
        "schema": "airr-exact-q-certificate-manifest-v1",
        "c01_ast_audit": ast_reports,
        "complex_polydisc_summary": {
            "domain_u": cert["domain_u"],
            "domain_p": cert["domain_p"],
            "n_slabs": cert["n_slabs"],
            "n_m3_slabs": sum(1 for r in cert["modules_1_2_3"] if r["m3_checked"]),
            "n_p0_brackets": len(cert["module_5_p0_brackets"]),
            "certificate_sha256": sha256_file(cert_path),
        },
        "all_verified": True,
    }
    manifest_path = os.path.join(cert_dir, "zero_float_manifest.json")
    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
    print(f"UNIFIED MANIFEST WRITTEN: {manifest_path}", flush=True)


if __name__ == "__main__":
    main()
