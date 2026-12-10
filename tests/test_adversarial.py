"""
Adversarial Verification & Independent Cross-Check Suite for
Complex Polydisc Slicing Resilience in l_p^n(C) (p >= 20, Exact Slope c_* = 1/(6 ln 2)).

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

from fp_iv import FP, LN2_IV, PI_IV, exp_iv, gamma_pt_iv, log_iv, q_to_iv, sqrt_iv
from verify_zero_float import audit_zero_float_ast


def _parse_q(s: str) -> tuple[int, int]:
    num_s, den_s = s.split("/")
    return int(num_s), int(den_s)


def test_c01_ast_purity_all_core_files() -> None:
    for fname in ("fp_iv.py", "cert_complex_polydisc.py", "verify_zero_float.py"):
        rep = audit_zero_float_ast(os.path.join(ROOT, "src", fname))
        assert rep["ast_pure"] is True, f"AST violation in {fname}: {rep['violations']}"
        assert len(rep["violations"]) == 0


def test_fp_iv_soundness_constants_and_specials() -> None:
    assert PI_IV[0] <= math.pi * FP <= PI_IV[1]
    assert LN2_IV[0] <= math.log(2.0) * FP <= LN2_IV[1]
    g15 = gamma_pt_iv(q_to_iv(3, 2))
    assert g15[0] <= math.gamma(1.5) * FP <= g15[1]
    g2 = gamma_pt_iv(q_to_iv(11, 10))
    assert g2[0] <= math.gamma(1.1) * FP <= g2[1]
    e1 = exp_iv(q_to_iv(1, 1))
    assert e1[0] <= math.e * FP <= e1[1]
    l2 = log_iv(q_to_iv(2, 1))
    assert l2[0] <= math.log(2.0) * FP <= l2[1]
    s2 = sqrt_iv(q_to_iv(2, 1))
    assert s2[0] <= math.sqrt(2.0) * FP <= s2[1]


def test_certificate_contiguous_and_all_verified() -> None:
    cert_path = os.path.join(ROOT, "certificates", "complex_polydisc_certificate.json")
    assert os.path.exists(cert_path), "Certificate JSON missing"
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    assert cert["all_verified"] is True
    assert cert["n_slabs"] == 50

    m123 = cert["modules_1_2_3"]
    m4 = cert["module_4_regime_ii"]
    p0s = cert["module_5_p0_brackets"]
    assert len(m123) == 50
    assert len(m4) == 50
    assert len(p0s) == 13

    # Verify strict gap-free contiguity from 0/100000 to 5000/100000 (u in [0, 1/20])
    cur_num, cur_den = 0, 100000
    for r123, r4 in zip(m123, m4):
        assert r123["ok"] is True, f"M123 failed on slab {r123['idx']}"
        assert r4["ok"] is True, f"M4 failed on slab {r4['idx']}"
        assert r123["u_lo"] == r4["u_lo"] and r123["u_hi"] == r4["u_hi"]
        lo_n, lo_d = _parse_q(r123["u_lo"])
        hi_n, hi_d = _parse_q(r123["u_hi"])
        assert lo_n * cur_den == cur_num * lo_d, f"Gap at slab {r123['idx']}"
        assert hi_n * lo_d > lo_n * hi_d
        cur_num, cur_den = hi_n, hi_d
    assert cur_num * 20 == cur_den

    # Verify Module 3 covers exact [40/1000, 50/1000] (p in [20, 25])
    m3_slabs = [r for r in m123 if r["m3_checked"]]
    assert len(m3_slabs) == 10
    assert m3_slabs[0]["u_lo"] == "4000/100000"
    assert m3_slabs[-1]["u_hi"] == "5000/100000"
    assert all(r["m3_ok"] is True for r in m3_slabs)

    # Verify all 13 critical crossing brackets p_0(n)
    for b in p0s:
        assert b["ok"] is True, f"p0 bracket failed for n={b['n']}"
        lo_n, lo_d = _parse_q(b["p_lo"])
        hi_n, hi_d = _parse_q(b["p_hi"])
        assert hi_n * lo_d > lo_n * hi_d


def test_manifest_sha256_integrity() -> None:
    man_path = os.path.join(ROOT, "certificates", "zero_float_manifest.json")
    cert_path = os.path.join(ROOT, "certificates", "complex_polydisc_certificate.json")
    assert os.path.exists(man_path), "Manifest JSON missing"
    with open(man_path, "r", encoding="utf-8") as f:
        man = json.load(f)
    assert man["all_verified"] is True
    with open(cert_path, "rb") as f:
        actual_sha = hashlib.sha256(f.read()).hexdigest()
    assert man["complex_polydisc_summary"]["certificate_sha256"] == actual_sha


def test_lean_build_and_zero_classical_axioms() -> None:
    lean_dir = os.path.join(ROOT, "lean")
    res = subprocess.run(
        ["lake", "env", "lean", "AuditAxioms.lean"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        check=True,
    )
    out = res.stdout + res.stderr
    assert "sorryAx" not in out
    assert "Classical.choice" not in out
    assert "Lean.ofReduceBool" not in out
    assert "thm_L5_uSlabs_contiguous" in out
    assert "thm_L1_vanishing_n_minus_2" in out
