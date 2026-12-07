"""Pytest suite for exact zero-float verification of Theorems 2.1 through 6.1."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_quantum_marginal_monogamy as vqmm


def test_zero_float_ast_audit() -> None:
    assert vqmm.audit_zero_float_ast(ROOT / "scripts" / "verify_quantum_marginal_monogamy.py")
    assert vqmm.audit_zero_float_ast(Path(__file__))


def test_theorem_2_1_three_qubit_duality_and_heron_ceiling() -> None:
    res = vqmm.verify_theorem_2_1()
    assert res["regime_I_tau3"] == "1/4"
    assert res["regime_II_tau3"] == "7/20"
    assert res["regime_II_L"] == "37/100"
    assert res["regime_II_cBC2"] == "1/100"


def test_theorem_3_1_polygon_deficit_critical_exponent_and_dicke_frontier() -> None:
    res = vqmm.verify_theorem_3_1()
    assert res["dicke_states_verified"] == "14"


def test_theorem_4_1_unconditional_shadow_dual_certificates() -> None:
    res = vqmm.verify_theorem_4_1()
    assert res["HS4_P2"] == "1/3"
    assert res["n8_d2_P4_lb"] == "3/35"
    assert res["n8_d3_P4_lb"] == "17/945"
    assert res["n12_d3_P6_lb"] == "13/6237"


def test_theorem_5_1_swap_shadow_tsallis2_triangle_and_envelope() -> None:
    res = vqmm.verify_theorem_5_1()
    assert res["qubit_qutrit_I2"] == "83/225"
    assert res["qubit_qutrit_AL1"] == "14/75"
    assert res["qubit_qutrit_AL2"] == "58/75"
    assert res["qubit_qubit_I2"] == "4179/10000"


def test_theorem_6_1_tripartite_polygamy_purification_and_separability_witness() -> None:
    res = vqmm.verify_theorem_6_1()
    assert res["qubit_bell_mixed_SSA"] == "-1/4"
    assert res["qutrit_bell_mixed_SSA"] == "-4/9"
    assert res["asymmetric_232_SSA"] == "-1/4"
    assert res["B_AC_separable_SSA"] == "5/9"
    assert res["HS4_reduced_I3"] == "0"
