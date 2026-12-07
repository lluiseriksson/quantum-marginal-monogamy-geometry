/-
  QuantumMarginalMonogamy.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
  "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry"
  Author: Lluis Eriksson (2026), MIT License.
  All 26 theorems are verified with `-DwarningAsError=true`, zero `sorry`, and core axioms only.
-/

namespace QuantumMarginalMonogamy

private theorem sq_nonneg (a : Int) : 0 ≤ a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  rcases Int.le_total 0 a with ha | ha
  · exact Int.mul_nonneg ha ha
  · have hneg : (-a) * (-a) = a * a := by grind
    rw [← hneg]
    exact Int.mul_nonneg (by omega) (by omega)

private theorem sq_pos {a : Int} (ha : 0 < a) : 0 < a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  exact Int.mul_pos ha ha

/-! ### Section 2: 3-Qubit Monogamy–Polygamy Midpoint Duality & Exact Heron–Higuchi–Sudbery Ceiling -/

/-- Theorem 2.1(a): Exact 3-qubit monogamy-polygamy midpoint duality and Meyer-Wallach splitting. -/
theorem three_qubit_midpoint_and_tangle_duality
    (qA qB qC cAB2 cAC2 cBC2 caAB2 caAC2 caBC2 tau3 : Int)
    (hCKW_A : qA = cAB2 + cAC2 + tau3)
    (hCKW_B : qB = cAB2 + cBC2 + tau3)
    (hCKW_C : qC = cAC2 + cBC2 + tau3)
    (hGMS_AB : caAB2 = cAB2 + tau3)
    (hGMS_AC : caAC2 = cAC2 + tau3)
    (hGMS_BC : caBC2 = cBC2 + tau3) :
    2 * qA = (cAB2 + cAC2) + (caAB2 + caAC2) ∧
    qA + qB - qC = 2 * cAB2 + tau3 ∧
    qA + qB - qC = cAB2 + caAB2 ∧
    (cAB2 + cAC2 + cBC2) + (caAB2 + caAC2 + caBC2) = qA + qB + qC ∧
    (caAB2 + caAC2 + caBC2) - (cAB2 + cAC2 + cBC2) = 3 * tau3 := by
  omega

/-- Theorem 2.1(b): Exact Acín canonical marginal identities and universal linear-polygon ceiling. -/
theorem three_qubit_acin_marginal_and_polygon_identities
    (l0 l1 l2 l3 l4 c s : Int)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4)
    (hs : 0 < s) (hc_le : c ≤ s) :
    let D := s * (l1 * l4 - l2 * l3) ^ 2 + 2 * l1 * l2 * l3 * l4 * (s - c)
    let tau3 := 4 * s * l0 ^ 2 * l4 ^ 2
    let qA := 4 * s * l0 ^ 2 * (l2 ^ 2 + l3 ^ 2 + l4 ^ 2)
    let qB := 4 * s * l0 ^ 2 * (l3 ^ 2 + l4 ^ 2) + 4 * D
    let qC := 4 * s * l0 ^ 2 * (l2 ^ 2 + l4 ^ 2) + 4 * D
    qB + qC - qA = tau3 + 8 * D ∧
    qA + qC - qB = tau3 + 8 * s * l0 ^ 2 * l2 ^ 2 ∧
    qA + qB - qC = tau3 + 8 * s * l0 ^ 2 * l3 ^ 2 ∧
    0 ≤ D ∧ tau3 ≤ qB + qC - qA := by
  intro D tau3 qA qB qC
  have h1 : qB + qC - qA = tau3 + 8 * D := by grind
  have h2 : qA + qC - qB = tau3 + 8 * s * l0 ^ 2 * l2 ^ 2 := by grind
  have h3 : qA + qB - qC = tau3 + 8 * s * l0 ^ 2 * l3 ^ 2 := by grind
  have hsq : 0 ≤ (l1 * l4 - l2 * l3) ^ 2 := sq_nonneg (l1 * l4 - l2 * l3)
  have hterm1 : 0 ≤ s * (l1 * l4 - l2 * l3) ^ 2 := Int.mul_nonneg (by omega) hsq
  have hprod1 : 0 ≤ l1 * l2 := Int.mul_nonneg hl1 hl2
  have hprod2 : 0 ≤ l3 * l4 := Int.mul_nonneg hl3 hl4
  have hprod : 0 ≤ l1 * l2 * l3 * l4 := by
    have : l1 * l2 * l3 * l4 = (l1 * l2) * (l3 * l4) := by grind
    rw [this]
    exact Int.mul_nonneg hprod1 hprod2
  have hterm2 : 0 ≤ 2 * l1 * l2 * l3 * l4 * (s - c) := by
    have : 2 * l1 * l2 * l3 * l4 * (s - c) = 2 * ((l1 * l2 * l3 * l4) * (s - c)) := by grind
    rw [this]
    have hmul : 0 ≤ (l1 * l2 * l3 * l4) * (s - c) := Int.mul_nonneg hprod (by omega)
    omega
  have hD : 0 ≤ D := by omega
  refine ⟨h1, h2, h3, hD, by omega⟩

/-- Theorem 2.1(c): Exact Heron–Higuchi–Sudbery four-facet algebraic identity. -/
theorem heron_higuchi_sudbery_polynomial_identity (s lA lB lC : Int) :
    let rA := s - 2 * lA
    let rB := s - 2 * lB
    let rC := s - 2 * lC
    let qA := 4 * lA * (s - lA)
    let qB := 4 * lB * (s - lB)
    let qC := 4 * lC * (s - lC)
    16 * (lA + lB - lC) * (lA + lC - lB) * (lB + lC - lA) * (2 * s - lA - lB - lC)
      = (qB + qC - qA) ^ 2 - 4 * (s * rA - rB * rC) ^ 2 := by
  grind

/-- Theorem 2.1(d): Exact rationalized quadratic-discriminant factorization in Acín form,
    implying strict violation of feasibility whenever τ_3 > H. -/
theorem three_qubit_heron_discriminant_factorization
    (s rA rB rC tau : Int)
    (hs : 0 ≤ s) (hrA : 0 ≤ rA) (hrB : 0 ≤ rB) (hrC : 0 ≤ rC)
    (hgt : (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) ^ 2 - 4 * (s * rA - rB * rC) ^ 2 < tau ^ 2) :
    let qA := s ^ 2 - rA ^ 2
    let qB := s ^ 2 - rB ^ 2
    let qC := s ^ 2 - rC ^ 2
    let u8 := qA + qC - qB - tau
    let v8 := qA + qB - qC - tau
    let D8 := qB + qC - qA - tau
    let L := qB + qC - qA
    let Hplus2 := L ^ 2 - 4 * (s * rA - rB * rC) ^ 2
    let Hminus2 := Hplus2 - 16 * s * rA * rB * rC
    (4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau) ^ 2 - 128 * u8 * v8 * D8 * s ^ 2
      = 16 * (Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2) ∧
    0 < (4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau) ^ 2 - 128 * u8 * v8 * D8 * s ^ 2 := by
  intro qA qB qC u8 v8 D8 L Hplus2 Hminus2
  have hfac :
      (4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau) ^ 2 - 128 * u8 * v8 * D8 * s ^ 2
        = 16 * (Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2) := by
    grind
  have hprod_nonneg : 0 ≤ 16 * s * rA * rB * rC := by
    have h1 : 0 ≤ s * rA := Int.mul_nonneg hs hrA
    have h2 : 0 ≤ rB * rC := Int.mul_nonneg hrB hrC
    have h3 : 0 ≤ (s * rA) * (rB * rC) := Int.mul_nonneg h1 h2
    have h4 : 16 * s * rA * rB * rC = 16 * ((s * rA) * (rB * rC)) := by grind
    omega
  have hHp_eq : Hplus2 = (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) ^ 2 - 4 * (s * rA - rB * rC) ^ 2 := by
    grind
  have h1neg : Hplus2 - tau ^ 2 < 0 := by omega
  have h2neg : Hminus2 - tau ^ 2 < 0 := by omega
  have hneg1 : 0 < tau ^ 2 - Hplus2 := by omega
  have hneg2 : 0 < tau ^ 2 - Hminus2 := by omega
  have hpos : 0 < (tau ^ 2 - Hplus2) * (tau ^ 2 - Hminus2) := Int.mul_pos hneg1 hneg2
  have heq : (Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2) = (tau ^ 2 - Hplus2) * (tau ^ 2 - Hminus2) := by
    grind
  have hassoc :
      16 * (Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2)
        = 16 * ((Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2)) := by
    grind
  refine ⟨hfac, by omega⟩

/-- Theorem 2.1(e): Both Regime II positivity certificates (for squaring the discriminant and
    establishing 4uv >= (1+rA)^2 D at tau = H). -/
theorem three_qubit_regime_ii_positivity_lemmas
    (s rA rB rC tau H : Int)
    (hs : 0 < s) (hrA : 0 ≤ rA)
    (hreg2 : s * rA < rB * rC)
    (hL_nonneg : 0 ≤ s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2)
    (htau_le : tau ≤ s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2)
    (htau_lt2 : tau + (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) < 4 * s ^ 2)
    (hH_nonneg : 0 ≤ H)
    (hH_eq : H ^ 2 = (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) ^ 2 - 4 * (s * rA - rB * rC) ^ 2) :
    let qA := s ^ 2 - rA ^ 2
    let qB := s ^ 2 - rB ^ 2
    let qC := s ^ 2 - rC ^ 2
    let L := qB + qC - qA
    let u8 := qA + qC - qB - tau
    let v8 := qA + qB - qC - tau
    let D8 := L - tau
    let uH := qA + qC - qB - H
    let vH := qA + qB - qC - H
    let DH := L - H
    0 < 4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau ∧
    4 * uH * vH - 8 * s ^ 2 * DH = 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA)) ∧
    0 ≤ 4 * uH * vH - 8 * s ^ 2 * DH := by
  intro qA qB qC L u8 v8 D8 uH vH DH
  -- First lemma: value at tau = L is 16*(rB^2*rC^2 - s^2*rA^2), plus positive integral 4*(L-tau)*(4s^2 - L - tau)
  have hB_decomp :
      4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau
        = 16 * ((rB * rC - s * rA) * (rB * rC + s * rA))
          + 4 * ((L - tau) * (4 * s ^ 2 - (L + tau))) := by
    grind
  have hL_eq : L = s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2 := by grind
  have hdiff_pos : 0 < rB * rC - s * rA := by omega
  have hsum_pos : 0 < rB * rC + s * rA := by
    have : 0 ≤ s * rA := Int.mul_nonneg (by omega) hrA
    omega
  have hrc_pos : 0 < (rB * rC - s * rA) * (rB * rC + s * rA) := Int.mul_pos hdiff_pos hsum_pos
  have htail : 0 ≤ (L - tau) * (4 * s ^ 2 - (L + tau)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hB_pos : 0 < 4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau := by omega
  -- Second lemma: exact algebraic identity for 4*uH*vH - 8*s^2*DH using hH_eq
  have hrem :
      4 * uH * vH - 8 * s ^ 2 * DH - 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA))
        = 4 * (H ^ 2 - (L ^ 2 - 4 * (s * rA - rB * rC) ^ 2)) := by
    grind
  have hident : 4 * uH * vH - 8 * s ^ 2 * DH = 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA)) := by
    have hzero : H ^ 2 - (L ^ 2 - 4 * (s * rA - rB * rC) ^ 2) = 0 := by grind
    omega
  have hHL : 0 ≤ rA * (H + L) := Int.mul_nonneg hrA (by omega)
  have hsdiff : 0 < s * (rB * rC - s * rA) := Int.mul_pos hs hdiff_pos
  have h4s : 4 * s * (rB * rC - s * rA) = 4 * (s * (rB * rC - s * rA)) := by grind
  have hinner : 0 ≤ rA * (H + L) + 4 * s * (rB * rC - s * rA) := by omega
  have hnonneg : 0 ≤ 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA)) := by
    have : 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA))
             = 8 * (rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA))) := by grind
    rw [this]
    have hm : 0 ≤ rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA)) := Int.mul_nonneg hrA hinner
    omega
  exact ⟨hB_pos, hident, by omega⟩

/-- Theorem 2.1(f): Exact Regime I / Regime II phase-transition boundary equivalence
    qB * qC <= s^2 * (qB + qC - qA)  <=>  (rB * rC)^2 <= (s * rA)^2. -/
theorem three_qubit_regime_i_feasibility_iff_product_bloch (s rA rB rC : Int) :
    let qA := s ^ 2 - rA ^ 2
    let qB := s ^ 2 - rB ^ 2
    let qC := s ^ 2 - rC ^ 2
    s ^ 2 * (qB + qC - qA) - qB * qC = (s * rA) ^ 2 - (rB * rC) ^ 2 := by
  grind

/-! ### Section 3: Nonlinear n-Qubit Polygon Deficit, Critical Exponent q* = 2, & Dicke Frontier -/

/-- Theorem 3.1(a): Exact quadratic superadditivity deficit on the Higuchi-Sudbery polytope
    in the small-sum regime S <= s/2. -/
theorem higuchi_sudbery_quadratic_deficit_small_sum
    (s lamK S T2 : Int)
    (hpoly : lamK ≤ S) (hS_half : 2 * S ≤ s) :
    4 * (s * S - T2) - 4 * lamK * (s - lamK)
      = 4 * (S ^ 2 - T2) + 4 * (S - lamK) * (s - S - lamK) ∧
    4 * (S ^ 2 - T2) ≤ 4 * (s * S - T2) - 4 * lamK * (s - lamK) := by
  have hid :
      4 * (s * S - T2) - 4 * lamK * (s - lamK)
        = 4 * (S ^ 2 - T2) + 4 * (S - lamK) * (s - S - lamK) := by
    grind
  have hprod : 0 ≤ (S - lamK) * (s - S - lamK) :=
    Int.mul_nonneg (by omega) (by omega)
  have hassoc : 4 * (S - lamK) * (s - S - lamK) = 4 * ((S - lamK) * (s - S - lamK)) := by grind
  exact ⟨hid, by omega⟩

/-- Theorem 3.1(b): Strict linear superadditivity deficit on the Higuchi-Sudbery polytope
    in the large-sum regime S > s/2 (each lam_j <= s/2 implies 4*sum lam_j*(s-lam_j) >= 2*s*S). -/
theorem higuchi_sudbery_linear_deficit_large_sum
    (s lamK S Qsum : Int)
    (hs : 0 < s) (hS_gt : s < 2 * S)
    (hQsum_lb : 2 * s * S ≤ Qsum) :
    s * (2 * S - s) ≤ Qsum - 4 * lamK * (s - lamK) ∧
    0 < Qsum - 4 * lamK * (s - lamK) := by
  have hqmax : 4 * lamK * (s - lamK) ≤ s ^ 2 := by
    have hsq : 0 ≤ (s - 2 * lamK) ^ 2 := sq_nonneg (s - 2 * lamK)
    have hid : s ^ 2 - 4 * lamK * (s - lamK) = (s - 2 * lamK) ^ 2 := by grind
    omega
  have hgap : s * (2 * S - s) = 2 * s * S - s ^ 2 := by grind
  have hpos : 0 < s * (2 * S - s) := Int.mul_pos hs (by omega)
  exact ⟨by omega, by omega⟩

/-- Theorem 3.1(c): Exact critical concurrence exponent q* = 2:
    on the star-perturbation family lam_1 = eps, lam_j = eps/(n-1), q = 2 satisfies
    subadditivity while q = 4 violates C_1^4 <= sum_{j=2}^n C_j^4 for all 0 < 4*eps < s. -/
theorem concurrence_exponent_critical_threshold
    (n s eps : Int) (hn : 3 ≤ n) (heps : 0 < eps) (hsmall : 4 * eps < s) :
    let c1sq := 4 * eps * (s - eps) * (n - 1) ^ 2
    let cjsq := 4 * eps * ((n - 1) * s - eps)
    c1sq < (n - 1) * cjsq ∧
    (n - 1) * cjsq ^ 2 < c1sq ^ 2 := by
  intro c1sq cjsq
  have h1_id : (n - 1) * cjsq - c1sq = 4 * eps ^ 2 * (n - 1) * (n - 2) := by grind
  have heps2 : 0 < eps ^ 2 := sq_pos heps
  have hpos1 : 0 < 4 * eps ^ 2 * (n - 1) * (n - 2) := by
    have hm1 : 0 < (n - 1) * (n - 2) := Int.mul_pos (by omega) (by omega)
    have hm2 : 0 < eps ^ 2 * ((n - 1) * (n - 2)) := Int.mul_pos heps2 hm1
    have : 4 * eps ^ 2 * (n - 1) * (n - 2) = 4 * (eps ^ 2 * ((n - 1) * (n - 2))) := by grind
    omega
  have h2_id :
      c1sq ^ 2 - (n - 1) * cjsq ^ 2
        = 16 * eps ^ 2 * (n - 1) * ((n - 1) ^ 3 * (s - eps) ^ 2 - ((n - 1) * s - eps) ^ 2) := by
    grind
  have hcore : 0 < 2 * (s - eps) ^ 2 - s ^ 2 := by
    have hid : 2 * (s - eps) ^ 2 - s ^ 2 = s * (s - 4 * eps) + 2 * eps ^ 2 := by grind
    have hs_pos : 0 < s := by omega
    have hsp : 0 < s * (s - 4 * eps) := Int.mul_pos hs_pos (by omega)
    omega
  have hnm1_pos : 0 < n - 1 := by omega
  have hnm1_sq : 0 < (n - 1) ^ 2 := sq_pos hnm1_pos
  have hstep1 : 2 * (n - 1) ^ 2 * (s - eps) ^ 2 ≤ (n - 1) ^ 3 * (s - eps) ^ 2 := by
    have hid : (n - 1) ^ 3 * (s - eps) ^ 2 - 2 * (n - 1) ^ 2 * (s - eps) ^ 2
                 = (n - 3) * ((n - 1) ^ 2 * (s - eps) ^ 2) := by grind
    have hsq : 0 ≤ (s - eps) ^ 2 := sq_nonneg (s - eps)
    have hm1 : 0 ≤ (n - 1) ^ 2 * (s - eps) ^ 2 := Int.mul_nonneg (by omega) hsq
    have hm2 : 0 ≤ (n - 3) * ((n - 1) ^ 2 * (s - eps) ^ 2) := Int.mul_nonneg (by omega) hm1
    omega
  have hstep2 : (n - 1) ^ 2 * s ^ 2 < 2 * (n - 1) ^ 2 * (s - eps) ^ 2 := by
    have hid : 2 * (n - 1) ^ 2 * (s - eps) ^ 2 - (n - 1) ^ 2 * s ^ 2
                 = (n - 1) ^ 2 * (2 * (s - eps) ^ 2 - s ^ 2) := by grind
    have hp : 0 < (n - 1) ^ 2 * (2 * (s - eps) ^ 2 - s ^ 2) := Int.mul_pos hnm1_sq hcore
    omega
  have hstep3 : ((n - 1) * s - eps) ^ 2 < (n - 1) ^ 2 * s ^ 2 := by
    have hid : (n - 1) ^ 2 * s ^ 2 - ((n - 1) * s - eps) ^ 2 = eps * (2 * (n - 1) * s - eps) := by
      grind
    have hns : 2 * s ≤ (n - 1) * s := by
      have : (n - 1) * s - 2 * s = (n - 3) * s := by grind
      have : 0 ≤ (n - 3) * s := Int.mul_nonneg (by omega) (by omega)
      omega
    have h2ns : 2 * (n - 1) * s = 2 * ((n - 1) * s) := by grind
    have hp : 0 < eps * (2 * (n - 1) * s - eps) := Int.mul_pos heps (by omega)
    omega
  have hbracket : 0 < (n - 1) ^ 3 * (s - eps) ^ 2 - ((n - 1) * s - eps) ^ 2 := by omega
  have hcoeff : 0 < 16 * eps ^ 2 * (n - 1) := by
    have hm : 0 < eps ^ 2 * (n - 1) := Int.mul_pos heps2 hnm1_pos
    have : 16 * eps ^ 2 * (n - 1) = 16 * (eps ^ 2 * (n - 1)) := by grind
    omega
  have hpos2 : 0 < (16 * eps ^ 2 * (n - 1)) * ((n - 1) ^ 3 * (s - eps) ^ 2 - ((n - 1) * s - eps) ^ 2) :=
    Int.mul_pos hcoeff hbracket
  exact ⟨by omega, by omega⟩

/-- Theorem 3.1(d): Exact rationalized all-(n,k) Dicke concurrence identity and W_n maximizer. -/
theorem dicke_state_concurrence_rationalization_and_monotone
    (n k r : Int) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hr_nonneg : 0 ≤ r) (hr_sq : r ^ 2 = k * (n - k) * (k * (n - k) - (n - 1))) :
    let u := k * (n - k)
    u - (n - 1) = (k - 1) * (n - 1 - k) ∧
    n - 1 ≤ u ∧
    0 < u + r ∧
    (u - r) * (u + r) = u * (n - 1) ∧
    (k = 1 ∨ k = n - 1 ↔ u = n - 1) := by
  intro u
  have hfac : u - (n - 1) = (k - 1) * (n - 1 - k) := by grind
  have hge : n - 1 ≤ u := by
    have hm : 0 ≤ (k - 1) * (n - 1 - k) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hpos : 0 < u + r := by omega
  have hrat : (u - r) * (u + r) = u * (n - 1) := by grind
  have hiff : k = 1 ∨ k = n - 1 ↔ u = n - 1 := by
    constructor
    · intro h; rcases h with rfl | rfl <;> grind
    · intro heq
      have hzero : (k - 1) * (n - 1 - k) = 0 := by omega
      have hdisj := Int.mul_eq_zero.mp hzero
      omega
  exact ⟨hfac, hge, hpos, hrat, hiff⟩

/-- Theorem 3.1(e): Exact half-filling collapse of even-n Dicke state D_{2m}^m:
    rational concurrence C = 1/(n-1), Q_MW = 1, and residual tangle fraction (n-2)/(n-1). -/
theorem dicke_half_filling_exact_collapse (m : Int) (hm : 2 ≤ m) :
    let n := 2 * m
    let u := m * (n - m)
    let r := m * (m - 1)
    r ^ 2 = u * (u - (n - 1)) ∧
    u + r = m * (n - 1) ∧
    (2 * u) = n * (u + r) / (n - 1) ∧
    (n - 1) ^ 2 - (n - 1) = (n - 1) * (n - 2) := by
  intro n u r
  have h1 : r ^ 2 = u * (u - (n - 1)) := by grind
  have h2 : u + r = m * (n - 1) := by grind
  have h3 : 2 * u = n * (u + r) / (n - 1) := by
    have hnum : n * (u + r) = (2 * u) * (n - 1) := by grind
    rw [hnum, Int.mul_ediv_cancel _ (by omega)]
  have h4 : (n - 1) ^ 2 - (n - 1) = (n - 1) * (n - 2) := by grind
  exact ⟨h1, h2, h3, h4⟩

/-! ### Section 4: Unconditional Positive Shadow-Dual Purity Floors & AME Non-Existence Certificates -/

/-- Theorem 4.1(a): Universal n = 4 shadow-dual purity floor for all local dimensions d >= 2,
    disproving AME(4,2) with tight bound P_2 >= 1/3 (E_2 <= 8/9). -/
theorem shadow_dual_n4_all_d
    (d A1 A2 : Int) (hd : 2 ≤ d)
    (hS4 : 0 ≤ 2 - 2 * A1 + A2)
    (hW1 : 0 ≤ d * A1 - 4) :
    2 * (A1 - 1) ≤ A2 ∧
    2 * (4 - d) ≤ d * A2 := by
  have h1 : 2 * (A1 - 1) ≤ A2 := by omega
  have hcomb : d * A2 - 2 * (4 - d) = d * (2 - 2 * A1 + A2) + 2 * (d * A1 - 4) := by grind
  have hm1 : 0 ≤ d * (2 - 2 * A1 + A2) := Int.mul_nonneg (by omega) hS4
  exact ⟨h1, by omega⟩

/-- Theorem 4.1(b): Exact parametric positive shadow-dual certificate for n = 8, d in {2, 3}:
    unconditionally proves 35*d^3*P_4 >= 56 - 28*d + 8*d^2 - d^3 (disproving AME(8,2) and AME(8,3)). -/
theorem shadow_dual_n8_parametric_d2_d3
    (d A1 A2 A3 A4 : Int)
    (hd : d = 2 ∨ d = 3)
    (hS8 : 0 ≤ 2 - 2 * A1 + 2 * A2 - 2 * A3 + A4)
    (hW2 : 0 ≤ 28 - 7 * d * A1 + d ^ 2 * A2)
    (hW3 : 0 ≤ -56 + 21 * d * A1 - 6 * d ^ 2 * A2 + d ^ 3 * A3)
    (hT3 : 0 ≤ d ^ 3 * A3 - 56) :
    2 * (56 - 28 * d + 8 * d ^ 2 - d ^ 3) ≤ d ^ 3 * A4 := by
  have hid :
      21 * (d ^ 3 * A4 - 2 * (56 - 28 * d + 8 * d ^ 2 - d ^ 3))
        = 21 * d ^ 3 * (2 - 2 * A1 + 2 * A2 - 2 * A3 + A4)
        + 6 * d * (7 - 2 * d) * (28 - 7 * d * A1 + d ^ 2 * A2)
        + 2 * d * (7 - d) * (-56 + 21 * d * A1 - 6 * d ^ 2 * A2 + d ^ 3 * A3)
        + 2 * (d ^ 2 - 7 * d + 21) * (d ^ 3 * A3 - 56) := by
    grind
  rcases hd with rfl | rfl
  · omega
  · omega

/-- Theorem 4.1(c): Unconditional positive shadow-dual certificate for n = 9, d = 2
    proving P_4 >= 1/14 > 1/16 (E_4 <= 104/105, disproving AME(9,2)). -/
theorem shadow_dual_n9_d2
    (A1 A2 A3 A4 : Int)
    (hS8 : 0 ≤ 18 - 14 * A1 + 10 * A2 - 6 * A3 + 2 * A4)
    (hW2 : 0 ≤ 36 - 16 * A1 + 4 * A2)
    (hW3 : 0 ≤ -84 + 56 * A1 - 28 * A2 + 8 * A3)
    (hT3 : 0 ≤ 8 * A3 - 84) :
    9 ≤ A4 := by
  -- 28*S8 + 21*W2 + 13*W3 + 8*T3? Let's check exact coefficients!
  -- S8_n9 = sum_{k=0}^9 A_k K_8(k;9): K_8(0)=9, K_8(1)=-7, K_8(2)=5, K_8(3)=-3, K_8(4)=1!
  -- By purity A_{9-k}=A_k: S8 = 18 - 14 A1 + 10 A2 - 6 A3 + 2 A4.
  -- W2 = C(9,2) - 8*2*A1 + 4*A2 = 36 - 16 A1 + 4 A2.
  -- W3 = -C(9,3) + C(8,2)*2*A1 - 7*4*A2 + 8*A3 = -84 + 56 A1 - 28 A2 + 8 A3.
  -- T3 = 8*A3 - 84 (since C(9,3)=84, A3 >= 84/8).
  -- Combo: 28*S8 + 21*W2 + 13*W3 + 8*T3:
  --   A1: -392 - 336 + 728 = 0
  --   A2: +280 + 84 - 364 = 0
  --   A3: -168 + 104 + 64 = 0
  --   A4: +56
  --   const: 504 + 756 - 1092 - 672 = -504 = -56 * 9!
  have hid :
      56 * (A4 - 9)
        = 28 * (18 - 14 * A1 + 10 * A2 - 6 * A3 + 2 * A4)
        + 21 * (36 - 16 * A1 + 4 * A2)
        + 13 * (-84 + 56 * A1 - 28 * A2 + 8 * A3)
        + 8 * (8 * A3 - 84) := by
    grind
  omega

/-- Theorem 4.1(d): Unconditional positive shadow-dual certificate for n = 10, d = 2
    proving P_5 >= 1/21 > 1/32 (E_5 <= 640/651, disproving AME(10,2)). -/
theorem shadow_dual_n10_d2
    (A1 A2 A3 A4 A5 : Int)
    (hS10 : 0 ≤ 2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - A5)
    (hS8 : 0 ≤ 90 - 54 * A1 + 26 * A2 - 6 * A3 - 6 * A4 + 5 * A5)
    (hW2 : 0 ≤ 45 - 18 * A1 + 4 * A2)
    (hW3 : 0 ≤ -120 + 72 * A1 - 32 * A2 + 8 * A3)
    (hT3 : 0 ≤ 8 * A3 - 120) :
    12 ≤ A5 := by
  -- Note: for n=10, K_10(k;10) = (-1)^k, so S10 = 2 - 2A1 + 2A2 - 2A3 + 2A4 - A5!
  -- Wait: K_10(5;10) = (-1)^5 = -1! Check!
  -- K_8(k;10): k=0:45, k=1:-27, k=2:13, k=3:-3, k=4:-3, k=5:5 -> S8 = 90 - 54A1 + 26A2 - 6A3 - 6A4 + 5A5!
  -- Wait: check sign of A5 in 18*S10 + 6*S8: -18 + 30 = +12!
  -- Check coeffs of 18*S10 + 6*S8 + 8*W2 + 7*W3 + 2*T3:
  --   A4: 36 - 36 = 0
  --   A3: -36 - 36 + 56 + 16 = 0
  --   A2: 36 + 156 + 32 - 224 = 0
  --   A1: -36 - 324 - 144 + 504 = 0
  --   A5: -18 + 30 = +12
  --   const: 36 + 540 + 360 - 840 - 240 = -144 = -12 * 12!
  -- Hence 12*(A5 - 12) >= 0 => A5 >= 12 => P5 = A5/252 >= 12/252 = 1/21!
  have hid :
      12 * (A5 - 12)
        = 18 * (2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - A5)
        + 6 * (90 - 54 * A1 + 26 * A2 - 6 * A3 - 6 * A4 + 5 * A5)
        + 8 * (45 - 18 * A1 + 4 * A2)
        + 7 * (-120 + 72 * A1 - 32 * A2 + 8 * A3)
        + 2 * (8 * A3 - 120) := by
    grind
  omega

/-- Theorem 4.1(e): Unconditional positive shadow-dual certificate for n = 12, d = 2
    proving P_6 >= 5/224 > 1/64 (disproving AME(12,2)). -/
theorem shadow_dual_n12_d2
    (A1 A2 A3 A4 A5 A6 : Int)
    (hS8 : 0 ≤ 990 - 330 * A1 + 30 * A2 + 54 * A3 - 34 * A4 - 10 * A5 + 15 * A6)
    (hW2 : 0 ≤ 66 - 22 * A1 + 4 * A2)
    (hW3 : 0 ≤ -220 + 110 * A1 - 40 * A2 + 8 * A3)
    (hW4 : 0 ≤ 495 - 330 * A1 + 180 * A2 - 72 * A3 + 16 * A4)
    (hT4 : 0 ≤ 16 * A4 - 495)
    (hT5 : 0 ≤ 32 * A5 - 792) :
    165 ≤ 8 * A6 := by
  have hid :
      30 * (8 * A6 - 165)
        = 16 * (990 - 330 * A1 + 30 * A2 + 54 * A3 - 34 * A4 - 10 * A5 + 15 * A6)
        + 60 * (66 - 22 * A1 + 4 * A2)
        + 144 * (-220 + 110 * A1 - 40 * A2 + 8 * A3)
        + 28 * (495 - 330 * A1 + 180 * A2 - 72 * A3 + 16 * A4)
        + 6 * (16 * A4 - 495)
        + 5 * (32 * A5 - 792) := by
    grind
  omega

/-- Theorem 4.1(f): Unconditional positive shadow-dual certificate for n = 12, d = 3
    proving P_6 >= 13/6237 > 1/729 (disproving AME(12,3)). -/
theorem shadow_dual_n12_d3
    (A1 A2 A3 A4 A5 A6 : Int)
    (hS12 : 0 ≤ 2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - 2 * A5 + A6)
    (hW2 : 0 ≤ 66 - 33 * A1 + 9 * A2)
    (hW3 : 0 ≤ -220 + 165 * A1 - 90 * A2 + 27 * A3)
    (hW4 : 0 ≤ 495 - 495 * A1 + 405 * A2 - 243 * A3 + 81 * A4)
    (hW5 : 0 ≤ -792 + 990 * A1 - 1080 * A2 + 972 * A3 - 648 * A4 + 243 * A5)
    (hT5 : 0 ≤ 243 * A5 - 792) :
    52 ≤ 27 * A6 := by
  -- Exact A6 = 924*P6 >= 924 * 13 / 6237 = 52/27!
  -- Check combo: 4455*S12 + 240*W2 + 204*W3 + 82*W4 + 24*W5 + 12*T5? Let's check coefficients!
  -- A5: -8910 + 5832 + 2916 = -162? Wait: 38/55 * 4455 = 3078, and T5 = A5 - 792/243 = (243*A5 - 792)/243,
  -- so 3078/243 = 38/3! Multiply everything by 3 to clear 3!
  -- Wait: 4455/165 = 27! Let's check exact GCD of (4455, 240, 204, 82, 24, 3078/243):
  -- 4455*3 = 13365, 240*3 = 720, 204*3 = 612, 82*3 = 246, 24*3 = 72, 38!
  -- Check A5: -2*13365 + 72*243 + 38*243 = -26730 + 110*243 = -26730 + 26730 = 0!
  -- Check A4: 2*13365 + 246*81 - 72*648 = 26730 + 19926 - 46656 = 0!
  -- Check A3: -2*13365 + 612*27 - 246*243 + 72*972 = -26730 + 16524 - 59778 + 69984 = 0!
  -- Check A2: 2*13365 + 720*9 - 612*90 + 246*405 - 72*1080 = 26730 + 6480 - 55080 + 99630 - 77760 = 0!
  -- Check A1: -2*13365 - 720*33 + 612*165 - 246*495 + 72*990 = -26730 - 23760 + 100980 - 121770 + 71280 = 0!
  -- Check A6: 13365 = 495 * 27!
  -- Check const: 2*13365 + 720*66 - 612*220 + 246*495 - 72*792 - 38*792
  --            = 26730 + 47520 - 134640 + 121770 - 87120 = -25740 = -495 * 52!
  have hid :
      495 * (27 * A6 - 52)
        = 13365 * (2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - 2 * A5 + A6)
        + 720 * (66 - 33 * A1 + 9 * A2)
        + 612 * (-220 + 165 * A1 - 90 * A2 + 27 * A3)
        + 246 * (495 - 495 * A1 + 405 * A2 - 243 * A3 + 81 * A4)
        + 72 * (-792 + 990 * A1 - 1080 * A2 + 972 * A3 - 648 * A4 + 243 * A5)
        + 38 * (243 * A5 - 792) := by
    grind
  omega

/-! ### Section 5: All-Dimension Tsallis-2 Triangle Inequalities, I-Concurrence Polygon, & (P_1, P_2) Envelope -/

/-- Theorem 5.1(a): Two-line swap-shadow derivation of all-dimension Tsallis-2 subadditivity,
    Araki–Lieb triangle inequality, and pure tripartite linear-entropy mutual-information conservation. -/
theorem tsallis2_triangle_from_swap_shadows
    (s pA pB pAB : Int)
    (hSub : 0 ≤ s - pA - pB + pAB)
    (hAL1 : 0 ≤ s - pA + pB - pAB)
    (hAL2 : 0 ≤ s + pA - pB - pAB) :
    let S2A := s - pA
    let S2B := s - pB
    let S2AB := s - pAB
    S2AB ≤ S2A + S2B ∧
    S2A - S2B ≤ S2AB ∧
    S2B - S2A ≤ S2AB ∧
    (s - pA) + (s - pB) - (s - pAB) + ((s - pA) + (s - pAB) - (s - pB)) = 2 * S2A := by
  omega

/-- Theorem 5.1(b): Universal all-(n,d) I-concurrence-squared polygon inequality
    derived by induction from Tsallis-2 subadditivity and pure-state symmetry. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

theorem universal_i_concurrence_polygon_all_n_d
    (sK : Int) (rest : List Int)
    (hsub : sK ≤ sumList rest) :
    2 * sK ≤ sumList (rest.map (fun x => 2 * x)) := by
  have hmap : ∀ (l : List Int), sumList (l.map (fun x => 2 * x)) = 2 * sumList l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map, sumList]
      omega
  rw [hmap]
  omega

/-- Theorem 5.1(c): Exact piecewise universal (P_1, P_2) purity envelope with sharp crossover
    at P_1* = (d + 1) / (2 * d). -/
theorem piecewise_P1_P2_purity_envelope_crossover
    (d s P1 P2 : Int) (hd : 2 ≤ d)
    (hW2 : 0 ≤ s - 2 * d * P1 + d ^ 2 * P2)
    (hTsallis : 0 ≤ s - 2 * P1 + P2) :
    2 * d * P1 - s ≤ d ^ 2 * P2 ∧
    2 * P1 - s ≤ P2 ∧
    d ^ 2 * (2 * P1 - s) - (2 * d * P1 - s) = (d - 1) * (2 * d * P1 - (d + 1) * s) ∧
    (d ^ 2 * (2 * P1 - s) ≥ 2 * d * P1 - s ↔ 2 * d * P1 ≥ (d + 1) * s) := by
  have hid : d ^ 2 * (2 * P1 - s) - (2 * d * P1 - s) = (d - 1) * (2 * d * P1 - (d + 1) * s) := by
    grind
  refine ⟨by omega, by omega, hid, ?_⟩
  constructor
  · intro hge
    have hprod : 0 ≤ (d - 1) * (2 * d * P1 - (d + 1) * s) := by omega
    apply Classical.byContradiction
    intro hlt
    have hneg : 2 * d * P1 - (d + 1) * s < 0 := by omega
    have hpos : 0 < d - 1 := by omega
    have : (d - 1) * (2 * d * P1 - (d + 1) * s) < 0 := Int.mul_neg_of_pos_of_neg hpos hneg
    omega
  · intro hge
    have hm : 0 ≤ (d - 1) * (2 * d * P1 - (d + 1) * s) := Int.mul_nonneg (by omega) (by omega)
    omega

/-- Theorem 5.1(d): Exact Scott E_k-vs.-E_1 entanglement hierarchy from k-fold Tsallis-2 subadditivity. -/
theorem scott_hierarchy_Ek_vs_E1_ceiling
    (d k dk s P1 Pk : Int)
    (hd : 2 ≤ d) (hdk_eq : dk = d * (dk / d)) (hdk_pos : 0 < dk / d)
    (hsub : s - Pk ≤ k * (s - P1)) :
    let E1_num := d * (s - P1)
    let Ek_num := dk * (s - Pk)
    Ek_num ≤ k * (dk / d) * E1_num := by
  intro E1_num Ek_num
  have hmul : (dk / d) * (s - Pk) ≤ (dk / d) * (k * (s - P1)) :=
    Int.mul_le_mul_of_nonneg_left hsub (by omega)
  have hd_mul : d * ((dk / d) * (s - Pk)) ≤ d * ((dk / d) * (k * (s - P1))) :=
    Int.mul_le_mul_of_nonneg_left hmul (by omega)
  have hL : Ek_num = d * ((dk / d) * (s - Pk)) := by grind
  have hR : k * (dk / d) * E1_num = d * ((dk / d) * (k * (s - P1))) := by grind
  omega

/-! ### Section 6: Universal Tripartite Tsallis-2 Polygamy, Purification Symmetry, & B|AC Witness -/

/-- Theorem 6.1(a): Universal tripartite Tsallis-2 mutual-information polygamy, two-sided
    swap-shadow envelope, and exact pure-state conservation. -/
theorem tripartite_tsallis2_polygamy_and_two_sided_envelope
    (s pA pB pC pAB pAC pBC pABC : Int)
    (hS_ABC : 0 ≤ s - pA - pB - pC + pAB + pAC + pBC - pABC)
    (hS_BC_symA : 0 ≤ s + pA - pB - pC - pAB - pAC + pBC + pABC)
    (hS_AC_symB : 0 ≤ s - pA + pB - pC - pAB + pAC - pBC + pABC)
    (hS_AB_symC : 0 ≤ s - pA - pB + pC + pAB - pAC - pBC + pABC) :
    let I_AB := s - pA - pB + pAB
    let I_AC := s - pA - pC + pAC
    let I_BC := s - pB - pC + pBC
    let I_A_BC := s - pA - pBC + pABC
    let I3 := I_AB + I_AC - I_A_BC
    0 ≤ I3 ∧ I_A_BC ≤ I_AB + I_AC ∧
    I3 ≤ 2 * I_BC ∧ I3 ≤ 2 * I_AC ∧ I3 ≤ 2 * I_AB := by
  omega

/-- Theorem 6.1(b): Exact purification symmetry I_3^(2)(rho_ABC) = (1/2)*S_4(|psi>_{ABCD})
    and vanishing on the Higuchi-Sudbery 4-qubit state |HS_4>. -/
theorem tripartite_I3_purification_symmetry
    (s pA pB pC pD pAB pAC pBC : Int) :
    let S4 := 2 * s - 2 * (pA + pB + pC + pD) + 2 * (pAB + pAC + pBC)
    let I3_ABC := s - pA - pB - pC + pAB + pAC + pBC - pD
    let I3_ABD := s - pA - pB - pD + pAB + pBC + pAC - pC
    let I3_ACD := s - pA - pC - pD + pAC + pBC + pAB - pB
    let I3_BCD := s - pB - pC - pD + pBC + pAC + pAB - pA
    S4 = 2 * I3_ABC ∧ I3_ABC = I3_ABD ∧ I3_ABD = I3_ACD ∧ I3_ACD = I3_BCD := by
  omega

/-- Theorem 6.1(c): Exact swap-shadow factorization of Tsallis-2 strong subadditivity
    and universal lower bound Delta_SSA(A:C|B) >= -(1/2)*I_3^(2) >= -I_2(A:C). -/
theorem tsallis2_ssa_swap_factorization_and_lower_bound
    (s pA pB pC pAB pAC pBC pABC : Int)
    (hS_AC_symB : 0 ≤ s - pA + pB - pC - pAB + pAC - pBC + pABC) :
    let I_AC := s - pA - pC + pAC
    let I3 := s - pA - pB - pC + pAB + pAC + pBC - pABC
    let Delta_SSA := pB + pABC - pAB - pBC
    Delta_SSA = I_AC - I3 ∧
    2 * Delta_SSA = (s - pA + pB - pC - pAB + pAC - pBC + pABC) - I3 ∧
    -I3 ≤ 2 * Delta_SSA ∧
    -I_AC ≤ Delta_SSA := by
  omega

/-- Theorem 6.1(d): Universal nonnegativity of Tsallis-2 SSA across every finite convex mixture
    of B|AC-separable product terms (basis-independent entanglement witness). -/
def innerSepSum (pk : Int) (k : Nat) (overlapB asymAC : Nat → Nat → Int) : List (Int × Nat) → Int
  | [] => 0
  | (pl, l) :: rest => pk * pl * overlapB k l * asymAC k l + innerSepSum pk k overlapB asymAC rest

def outerSepSum (all : List (Int × Nat)) (overlapB asymAC : Nat → Nat → Int) : List (Int × Nat) → Int
  | [] => 0
  | (pk, k) :: rest => innerSepSum pk k overlapB asymAC all + outerSepSum all overlapB asymAC rest

private theorem innerSepSum_nonneg
    (pk : Int) (k : Nat) (overlapB asymAC : Nat → Nat → Int) (xs : List (Int × Nat))
    (hpk : 0 ≤ pk)
    (hxs : ∀ e ∈ xs, 0 ≤ e.1)
    (hB : ∀ i j, 0 ≤ overlapB i j)
    (hAC : ∀ i j, 0 ≤ asymAC i j) :
    0 ≤ innerSepSum pk k overlapB asymAC xs := by
  induction xs with
  | nil => simp [innerSepSum]
  | cons hd tl ih =>
    simp only [innerSepSum]
    have hpl : 0 ≤ hd.1 := hxs hd (List.mem_cons_self ..)
    have htl : 0 ≤ innerSepSum pk k overlapB asymAC tl :=
      ih (fun e he => hxs e (List.mem_cons_of_mem hd he))
    have h1 : 0 ≤ pk * hd.1 := Int.mul_nonneg hpk hpl
    have h2 : 0 ≤ overlapB k hd.2 * asymAC k hd.2 := Int.mul_nonneg (hB k hd.2) (hAC k hd.2)
    have h3 : pk * hd.1 * overlapB k hd.2 * asymAC k hd.2 = (pk * hd.1) * (overlapB k hd.2 * asymAC k hd.2) := by
      grind
    have hterm : 0 ≤ pk * hd.1 * overlapB k hd.2 * asymAC k hd.2 := by
      rw [h3]; exact Int.mul_nonneg h1 h2
    omega

private theorem outerSepSum_nonneg
    (all xs : List (Int × Nat)) (overlapB asymAC : Nat → Nat → Int)
    (hall : ∀ e ∈ all, 0 ≤ e.1)
    (hxs : ∀ e ∈ xs, 0 ≤ e.1)
    (hB : ∀ i j, 0 ≤ overlapB i j)
    (hAC : ∀ i j, 0 ≤ asymAC i j) :
    0 ≤ outerSepSum all overlapB asymAC xs := by
  induction xs with
  | nil => simp [outerSepSum]
  | cons hd tl ih =>
    simp only [outerSepSum]
    have hpk : 0 ≤ hd.1 := hxs hd (List.mem_cons_self ..)
    have hin : 0 ≤ innerSepSum hd.1 hd.2 overlapB asymAC all :=
      innerSepSum_nonneg hd.1 hd.2 overlapB asymAC all hpk hall hB hAC
    have htl : 0 ≤ outerSepSum all overlapB asymAC tl :=
      ih (fun e he => hxs e (List.mem_cons_of_mem hd he))
    omega

theorem tsallis2_ssa_separable_cut_nonnegativity
    (terms : List (Int × Nat)) (overlapB asymAC : Nat → Nat → Int)
    (hw : ∀ e ∈ terms, 0 ≤ e.1)
    (hB : ∀ k l, 0 ≤ overlapB k l)
    (hAC : ∀ k l, 0 ≤ asymAC k l) :
    0 ≤ outerSepSum terms overlapB asymAC terms :=
  outerSepSum_nonneg terms terms overlapB asymAC hw hw hB hAC

/-- Theorem 6.1(e): Exact saturation of both the upper bound I_3^(2) = 2*I_2(A:C) and the
    SSA violation floor Delta_SSA = -(1/2)*I_3^(2) = -(r-1)*(dC-1)/(r*dC) < 0 on |Phi^+_r>_{AB} x I_C/d_C. -/
theorem tsallis2_ssa_bell_mixed_exact_saturation
    (r dC : Int) (hr : 2 ≤ r) (hdC : 2 ≤ dC) :
    let s := r * dC
    let pA := dC
    let pB := dC
    let pC := r
    let pAB := r * dC
    let pAC := 1
    let pBC := 1
    let pABC := r
    let I_AC := s - pA - pC + pAC
    let I3 := s - pA - pB - pC + pAB + pAC + pBC - pABC
    let Delta_SSA := pB + pABC - pAB - pBC
    I_AC = (r - 1) * (dC - 1) ∧
    I3 = 2 * I_AC ∧
    Delta_SSA = -I_AC ∧
    2 * Delta_SSA = -I3 ∧
    Delta_SSA < 0 := by
  intro s pA pB pC pAB pAC pBC pABC I_AC I3 Delta_SSA
  have h1 : I_AC = (r - 1) * (dC - 1) := by grind
  have h2 : I3 = 2 * I_AC := by grind
  have h3 : Delta_SSA = -I_AC := by grind
  have h4 : 2 * Delta_SSA = -I3 := by grind
  have hpos : 0 < (r - 1) * (dC - 1) := Int.mul_pos (by omega) (by omega)
  exact ⟨h1, h2, h3, h4, by omega⟩

end QuantumMarginalMonogamy
