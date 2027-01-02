/-
Formal verification of the analytic core of the empty-sphere obstruction
(Theorem 5.1 of `paper/main.tex`).

What is verified, in an arbitrary real inner product space:

* `pairing_identity` — Step 4's identity: affine-dependence-weighted sums of
  squared norms are invariant under translation to squared powers with
  respect to any sphere.
* `pair_zero_closed`, `pair_product_zero`, `no_dep_on_sphere` — at most
  three distinct points of a sphere carry no nonzero sum-zero affine
  dependence (the "spherical affine independence" of Step 5).
* `row_crossing` — Step 5 for a single dependence row: the strictly outside
  flanking vertex kills its coefficient, the support is forced onto all
  four relevant columns, and the Radon point lies in the two open segments.
* `empty_sphere_obstruction` — the assembly: the three pairings are
  nonnegative with zero total, hence each vanishes; the first row crosses;
  column cancellation propagates survival to the other two rows; all three
  pairs of opposite edges cross in their open segments.
* `pairing_nonneg_weak` — the pairing terms stay nonnegative under weak
  exteriority alone (no strict flanking); the designated edge columns
  contribute exactly zero.
* `weak_witness_obstruction`, `weak_witness_one_long_edge` — the
  robustness of the obstruction under WEAK witnesses only: no dependence
  row can vanish (a 4-versus-3 support count against `no_dep_on_sphere`),
  every pairing is forced to zero, and a strictly positive pairing of the
  designated row is contradictory.

The knot-theoretic content of Steps 1-3 of the paper (forced piercing
pattern, strict sign matrix, joint normalization producing three
weakly-signed rows summing to zero, one of them nonzero — made the "first"
row by the paper's cyclic relabeling) enters as hypotheses `hs**`, `hdep`,
`hsum`, `hr0`.  The metric hypotheses are the witness-sphere conditions:
edge endpoints on the sphere (`he**`), no vertex in the open interior
(`hext`), flanking vertices strictly outside (`hf*`).
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Segment

set_option maxHeartbeats 1200000

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Polarization identity -/

private theorem sq_expansion (x y : E) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
  have hx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hy : ⟪y, y⟫ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  have h : ‖x - y‖ ^ 2 = ⟪x - y, x - y⟫ := (real_inner_self_eq_norm_sq _).symm
  rw [h, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x,
    hx, hy]
  ring

/-! ### The pairing identity (paper, Step 4) -/

/-- An affine-dependence-weighted sum of squared norms is unchanged by
translating to squared powers with respect to any sphere `(a, R)`. -/
theorem pairing_identity (y : Fin 6 → E) (a : E) (R : ℝ) (r : Fin 6 → ℝ)
    (hsum : ∑ j, r j = 0) (haff : ∑ j, r j • y j = 0) :
    ∑ j, r j * (‖y j - a‖ ^ 2 - R ^ 2) = ∑ j, r j * ‖y j‖ ^ 2 := by
  have expand : ∀ j : Fin 6,
      r j * (‖y j - a‖ ^ 2 - R ^ 2)
        = (r j * ‖y j‖ ^ 2 + r j * (‖a‖ ^ 2 - R ^ 2)) - 2 * (r j * ⟪y j, a⟫) := by
    intro j
    rw [sq_expansion]
    ring
  rw [Finset.sum_congr rfl (fun j _ => expand j), Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have cross : ∑ j : Fin 6, 2 * (r j * ⟪y j, a⟫) = 2 * ⟪∑ j : Fin 6, r j • y j, a⟫ := by
    rw [sum_inner, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [real_inner_smul_left])
  have e1 : ∑ j : Fin 6, 2 * (r j * ⟪y j, a⟫) = 0 := by
    rw [cross, haff, inner_zero_left, mul_zero]
  have e2 : ∑ j : Fin 6, r j * (‖a‖ ^ 2 - R ^ 2) = 0 := by
    rw [← Finset.sum_mul, hsum, zero_mul]
  linarith

/-! ### Dependences among points of a sphere -/

/-- Two distinct points of a sphere carry no nonzero sum-zero affine
dependence. -/
theorem pair_zero_closed (u v : E) (c₁ c₂ : ℝ)
    (hs : c₁ + c₂ = 0) (hlin : c₁ • u + c₂ • v = 0) (huv : u ≠ v) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hc : c₂ = -c₁ := by linarith
  have hsm : c₁ • (u - v) = 0 := by
    have h1 : c₁ • u + c₂ • v = c₁ • u + (-(c₁ • v)) := by rw [hc, neg_smul]
    calc c₁ • (u - v) = c₁ • u - c₁ • v := smul_sub c₁ u v
      _ = c₁ • u + (-(c₁ • v)) := sub_eq_add_neg _ _
      _ = 0 := h1 ▸ hlin
  rcases smul_eq_zero.mp hsm with g | g
  · exact ⟨g, by rw [g] at hs; linarith⟩
  · exact absurd (sub_eq_zero.mp g) huv

/-- Polarization estimate behind affine independence of sphere points: if
`u, v, w` lie on the sphere `(a, R)`, the coefficients of a sum-zero affine
dependence satisfy `c₁ * c₂ = 0`. -/
theorem pair_product_zero (u v w a : E) {R : ℝ}
    (hu : ‖u - a‖ = R) (hv : ‖v - a‖ = R) (hw : ‖w - a‖ = R)
    (c₁ c₂ c₃ : ℝ) (hs : c₁ + c₂ + c₃ = 0)
    (hlin : c₁ • u + c₂ • v + c₃ • w = 0) (huv : u ≠ v) :
    c₁ * c₂ = 0 := by
  have hn : c₁ • (u - a) + c₂ • (v - a) + c₃ • (w - a) = 0 := by
    have e : c₁ • (u - a) + c₂ • (v - a) + c₃ • (w - a)
        = (c₁ • u + c₂ • v + c₃ • w) - ((c₁ + c₂ + c₃) • a) := by
      simp only [smul_sub]
      module
    rw [e, hlin, hs, zero_smul, sub_zero]
  have hxy : c₁ • (u - a) + c₂ • (v - a) = -(c₃ • (w - a)) := by
    rw [eq_neg_iff_add_eq_zero]
    exact hn
  have H : ‖c₁ • (u - a) + c₂ • (v - a)‖ ^ 2 = c₃ ^ 2 * R ^ 2 := by
    rw [hxy, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw]
  have lhs : ‖c₁ • (u - a) + c₂ • (v - a)‖ ^ 2
      = c₁ ^ 2 * R ^ 2 + 2 * c₁ * c₂ * ⟪u - a, v - a⟫ + c₂ ^ 2 * R ^ 2 := by
    have nsq : ‖c₁ • (u - a) + c₂ • (v - a)‖ ^ 2
        = ⟪c₁ • (u - a) + c₂ • (v - a), c₁ • (u - a) + c₂ • (v - a)⟫ :=
      (real_inner_self_eq_norm_sq _).symm
    have pu : ⟪u - a, u - a⟫ = R ^ 2 := by
      rw [real_inner_self_eq_norm_sq (u - a), hu]
    have pv : ⟪v - a, v - a⟫ = R ^ 2 := by
      rw [real_inner_self_eq_norm_sq (v - a), hv]
    rw [nsq, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [pu, pv, real_inner_comm (v - a) (u - a)]
    ring
  have pol : ⟪u - a, v - a⟫ = R ^ 2 - ‖u - v‖ ^ 2 / 2 := by
    have e : ‖u - v‖ ^ 2 = ‖u - a‖ ^ 2 - 2 * ⟪u - a, v - a⟫ + ‖v - a‖ ^ 2 := by
      have h := sq_expansion (u - a) (v - a)
      have hs : (u - a) - (v - a) = u - v := by
        simp only [sub_eq_add_neg]
        abel
      rw [hs] at h
      exact h
    rw [hu, hv] at e
    linarith
  have hpos : (0:ℝ) < ‖u - v‖ ^ 2 := by
    have hne : u - v ≠ 0 := sub_ne_zero_of_ne huv
    have := norm_ne_zero_iff.mpr hne
    positivity
  rw [lhs, pol] at H
  have e2 : ((c₁ + c₂) ^ 2 - c₃ ^ 2) * R ^ 2 = c₁ * c₂ * ‖u - v‖ ^ 2 := by
    have h := H
    ring_nf at h ⊢
    linarith
  have hc3 : c₃ = -(c₁ + c₂) := by linarith
  rw [hc3] at e2
  have e3 : ((c₁ + c₂) ^ 2 - (-(c₁ + c₂)) ^ 2) * R ^ 2 = 0 := by ring
  rw [e3] at e2
  rcases mul_eq_zero.mp e2.symm with h | h
  · exact h
  · exact absurd h (ne_of_gt hpos)

/-- At most three distinct points of a sphere carry no nonzero sum-zero
affine dependence (points only need to be on the sphere when their
coefficient is nonzero). -/
theorem no_dep_on_sphere (u v w a : E) {R : ℝ}
    (c₁ c₂ c₃ : ℝ) (hs : c₁ + c₂ + c₃ = 0)
    (hlin : c₁ • u + c₂ • v + c₃ • w = 0)
    (hu : c₁ ≠ 0 → ‖u - a‖ = R) (hv : c₂ ≠ 0 → ‖v - a‖ = R)
    (hw : c₃ ≠ 0 → ‖w - a‖ = R)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  by_cases h1 : c₁ = 0
  · by_cases h2 : c₂ = 0
    · refine ⟨h1, h2, ?_⟩
      rw [h1, h2] at hs
      simpa using hs
    · have p := pair_zero_closed v w c₂ c₃ (by rw [h1] at hs; linarith)
        (by rw [h1] at hlin; simpa using hlin) hvw
      exact ⟨h1, p.1, p.2⟩
  · by_cases h2 : c₂ = 0
    · have p := pair_zero_closed u w c₁ c₃ (by rw [h2] at hs; linarith)
        (by rw [h2] at hlin; simpa using hlin) huw
      exact ⟨p.1, h2, p.2⟩
    · by_cases h3 : c₃ = 0
      · have p := pair_zero_closed u v c₁ c₂ (by rw [h3] at hs; linarith)
          (by rw [h3] at hlin; simpa using hlin) huv
        exact ⟨p.1, p.2, h3⟩
      · exfalso
        have e := pair_product_zero u v w a (hu h1) (hv h2) (hw h3) c₁ c₂ c₃
          hs hlin huv
        rcases mul_eq_zero.mp e with g | g
        · exact h1 g
        · exact h2 g

/-! ### The one-row crossing lemma (paper, Step 5, single row) -/

/-- Sign-pattern row lemma.  Columns `P₁, P₂` (positive candidates), `F`
(the flanking vertex, nonnegative coefficient), `Z` (zero column) and
`N₁, N₂` (the negative designated edge) enumerate `Fin 6`.  Conclusions:
the two open segments cross, and `r P₁ ≠ 0`, `r N₂ ≠ 0`. -/
theorem row_crossing (y : Fin 6 → E) (a : E) (R : ℝ) (r : Fin 6 → ℝ)
    (hy : Function.Injective y)
    (P₁ P₂ F Z N₁ N₂ : Fin 6)
    (cols : ∀ j : Fin 6, j = P₁ ∨ j = P₂ ∨ j = F ∨ j = Z ∨ j = N₁ ∨ j = N₂)
    (hP₁ : 0 ≤ r P₁) (hP₂ : 0 ≤ r P₂) (hF : 0 ≤ r F) (hZ : r Z = 0)
    (hN₁ : r N₁ ≤ 0) (hN₂ : r N₂ ≤ 0)
    (hP₁P₂ : P₁ ≠ P₂) (hP₁N₁ : P₁ ≠ N₁) (hP₁N₂ : P₁ ≠ N₂)
    (hP₂N₁ : P₂ ≠ N₁) (hP₂N₂ : P₂ ≠ N₂) (hN₁N₂ : N₁ ≠ N₂)
    (hedge₁ : ‖y N₁ - a‖ = R) (hedge₂ : ‖y N₂ - a‖ = R)
    (hext : ∀ j, R ^ 2 ≤ ‖y j - a‖ ^ 2)
    (hflank : R ^ 2 < ‖y F - a‖ ^ 2)
    (hsum : r P₁ + r P₂ + r F + r Z + r N₁ + r N₂ = 0)
    (haff : r P₁ • y P₁ + r P₂ • y P₂ + r F • y F + r Z • y Z
      + r N₁ • y N₁ + r N₂ • y N₂ = 0)
    (hpair0 : ∑ j, r j * (‖y j - a‖ ^ 2 - R ^ 2) = 0)
    (hr : r ≠ 0) :
    (openSegment ℝ (y P₁) (y P₂) ∩ openSegment ℝ (y N₁) (y N₂)).Nonempty
      ∧ r P₁ ≠ 0 ∧ r N₂ ≠ 0 := by
  have hR : 0 ≤ R := by rw [← hedge₁]; exact norm_nonneg _
  -- each pairing term is nonnegative, hence each vanishes
  have term_nonneg : ∀ j : Fin 6, 0 ≤ r j * (‖y j - a‖ ^ 2 - R ^ 2) := by
    intro j
    rcases cols j with g | g | g | g | g | g
    · rw [g]; exact mul_nonneg hP₁ (sub_nonneg.mpr (hext _))
    · rw [g]; exact mul_nonneg hP₂ (sub_nonneg.mpr (hext _))
    · rw [g]; exact mul_nonneg hF (sub_nonneg.mpr (hext _))
    · rw [g, hZ, zero_mul]
    · rw [g]
      have e : ‖y N₁ - a‖ ^ 2 - R ^ 2 = 0 := by rw [hedge₁, sub_self]
      rw [e, mul_zero]
    · rw [g]
      have e : ‖y N₂ - a‖ ^ 2 - R ^ 2 = 0 := by rw [hedge₂, sub_self]
      rw [e, mul_zero]
  have terms_zero : ∀ j, r j * (‖y j - a‖ ^ 2 - R ^ 2) = 0 :=
    fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => term_nonneg i)).mp
      hpair0 j (Finset.mem_univ j)
  -- positive-coefficient points lie on the sphere
  have on_sphere : ∀ j : Fin 6, 0 < r j → ‖y j - a‖ = R := by
    intro j hj
    rcases mul_eq_zero.mp (terms_zero j) with g | g
    · exact absurd g (ne_of_gt hj)
    · exact (sq_eq_sq₀ (norm_nonneg (y j - a)) hR).mp (sub_eq_zero.mp g)
  -- the flanking coefficient vanishes
  have rF : r F = 0 := by
    rcases mul_eq_zero.mp (terms_zero F) with g | g
    · exact g
    · exfalso
      have hlt : 0 < ‖y F - a‖ ^ 2 - R ^ 2 := sub_pos.mpr hflank
      rw [sub_eq_zero.mp g] at hlt
      linarith
  -- reduced equations
  have hsum4 : r P₁ + r P₂ + r N₁ + r N₂ = 0 := by
    rw [hZ, rF] at hsum; simpa using hsum
  have hlin4 : r P₁ • y P₁ + r P₂ • y P₂ + r N₁ • y N₁ + r N₂ • y N₂ = 0 := by
    rw [hZ, rF] at haff; simpa using haff
  -- support forcing: all four coefficients nonzero
  have osP₁ : r P₁ ≠ 0 → ‖y P₁ - a‖ = R := fun g => on_sphere P₁ (lt_of_le_of_ne' hP₁ g)
  have osP₂ : r P₂ ≠ 0 → ‖y P₂ - a‖ = R := fun g => on_sphere P₂ (lt_of_le_of_ne' hP₂ g)
  have osN₁ : r N₁ ≠ 0 → ‖y N₁ - a‖ = R := fun _ => hedge₁
  have osN₂ : r N₂ ≠ 0 → ‖y N₂ - a‖ = R := fun _ => hedge₂
  have hsupp : r P₁ ≠ 0 ∧ r P₂ ≠ 0 ∧ r N₁ ≠ 0 ∧ r N₂ ≠ 0 := by
    by_cases g1 : r P₁ = 0
    · exfalso
      have hs3 : r P₂ + r N₁ + r N₂ = 0 := by
        rw [g1] at hsum4; simpa using hsum4
      have hl3 : r P₂ • y P₂ + r N₁ • y N₁ + r N₂ • y N₂ = 0 := by
        rw [g1] at hlin4; simpa using hlin4
      have t := no_dep_on_sphere (y P₂) (y N₁) (y N₂) a (r P₂) (r N₁) (r N₂)
        hs3 hl3 osP₂ osN₁ osN₂
        (fun h => hP₂N₁ (hy h)) (fun h => hP₂N₂ (hy h)) (fun h => hN₁N₂ (hy h))
      apply hr
      funext j
      rcases cols j with q | q | q | q | q | q <;> rw [q]
      · exact g1
      · exact t.1
      · exact rF
      · exact hZ
      · exact t.2.1
      · exact t.2.2
    · by_cases g2 : r P₂ = 0
      · exfalso
        have hs3 : r P₁ + r N₁ + r N₂ = 0 := by
          rw [g2] at hsum4; simpa using hsum4
        have hl3 : r P₁ • y P₁ + r N₁ • y N₁ + r N₂ • y N₂ = 0 := by
          rw [g2] at hlin4; simpa using hlin4
        have t := no_dep_on_sphere (y P₁) (y N₁) (y N₂) a (r P₁) (r N₁) (r N₂)
          hs3 hl3 osP₁ osN₁ osN₂
          (fun h => hP₁N₁ (hy h)) (fun h => hP₁N₂ (hy h)) (fun h => hN₁N₂ (hy h))
        apply hr
        funext j
        rcases cols j with q | q | q | q | q | q <;> rw [q]
        · exact t.1
        · exact g2
        · exact rF
        · exact hZ
        · exact t.2.1
        · exact t.2.2
      · by_cases g3 : r N₁ = 0
        · exfalso
          have hs3 : r P₁ + r P₂ + r N₂ = 0 := by
            rw [g3] at hsum4; simpa using hsum4
          have hl3 : r P₁ • y P₁ + r P₂ • y P₂ + r N₂ • y N₂ = 0 := by
            rw [g3] at hlin4; simpa using hlin4
          have t := no_dep_on_sphere (y P₁) (y P₂) (y N₂) a (r P₁) (r P₂) (r N₂)
            hs3 hl3 osP₁ osP₂ osN₂
            (fun h => hP₁P₂ (hy h)) (fun h => hP₁N₂ (hy h)) (fun h => hP₂N₂ (hy h))
          apply hr
          funext j
          rcases cols j with q | q | q | q | q | q <;> rw [q]
          · exact t.1
          · exact t.2.1
          · exact rF
          · exact hZ
          · exact g3
          · exact t.2.2
        · by_cases g4 : r N₂ = 0
          · exfalso
            have hs3 : r P₁ + r P₂ + r N₁ = 0 := by
              rw [g4] at hsum4; simpa using hsum4
            have hl3 : r P₁ • y P₁ + r P₂ • y P₂ + r N₁ • y N₁ = 0 := by
              rw [g4] at hlin4; simpa using hlin4
            have t := no_dep_on_sphere (y P₁) (y P₂) (y N₁) a (r P₁) (r P₂) (r N₁)
              hs3 hl3 osP₁ osP₂ osN₁
              (fun h => hP₁P₂ (hy h)) (fun h => hP₁N₁ (hy h)) (fun h => hP₂N₁ (hy h))
            apply hr
            funext j
            rcases cols j with q | q | q | q | q | q <;> rw [q]
            · exact t.1
            · exact t.2.1
            · exact rF
            · exact hZ
            · exact t.2.2
            · exact g4
          · exact ⟨g1, g2, g3, g4⟩
  -- signs of the four coefficients
  have hrP₁ : 0 < r P₁ := lt_of_le_of_ne' hP₁ hsupp.1
  have hrP₂ : 0 < r P₂ := lt_of_le_of_ne' hP₂ hsupp.2.1
  have hrN₁ : r N₁ < 0 := lt_of_le_of_ne hN₁ hsupp.2.2.1
  have hrN₂ : r N₂ < 0 := lt_of_le_of_ne hN₂ hsupp.2.2.2
  -- the Radon point
  have hwpos : (0:ℝ) < r P₁ + r P₂ := by positivity
  have hwN : r N₁ + r N₂ = -(r P₁ + r P₂) := by linarith
  have hwne : r P₁ + r P₂ ≠ 0 := ne_of_gt hwpos
  have hnn : r N₁ + r N₂ ≠ 0 := by
    rw [hwN]; intro h; rw [neg_eq_zero] at h; exact hwne h
  have hlin4' : r P₁ • y P₁ + r P₂ • y P₂ = -(r N₁ • y N₁ + r N₂ • y N₂) := by
    rw [eq_neg_iff_add_eq_zero]
    linear_combination (norm := abel) hlin4
  have step1 : (r P₁ + r P₂) • ((r P₁ / (r P₁ + r P₂)) • y P₁
      + (r P₂ / (r P₁ + r P₂)) • y P₂) = r P₁ • y P₁ + r P₂ • y P₂ := by
    rw [smul_add, ← mul_smul, ← mul_smul]
    congr 1
    · field_simp
    · field_simp
  have step2 : (r N₁ + r N₂) • ((r N₁ / (r N₁ + r N₂)) • y N₁
      + (r N₂ / (r N₁ + r N₂)) • y N₂) = r N₁ • y N₁ + r N₂ • y N₂ := by
    rw [smul_add, ← mul_smul, ← mul_smul]
    congr 1
    · field_simp
    · field_simp
  have h2n : r N₁ + r N₂ < 0 := by rw [hwN]; linarith
  have hposA : (0:ℝ) < r N₁ / (r N₁ + r N₂) := by
    have h := div_pos (neg_pos.2 hrN₁) (neg_pos.2 h2n)
    rwa [neg_div_neg_eq] at h
  have hposB : (0:ℝ) < r N₂ / (r N₁ + r N₂) := by
    have h := div_pos (neg_pos.2 hrN₂) (neg_pos.2 h2n)
    rwa [neg_div_neg_eq] at h
  refine ⟨⟨(r P₁ / (r P₁ + r P₂)) • y P₁ + (r P₂ / (r P₁ + r P₂)) • y P₂,
      ⟨r P₁ / (r P₁ + r P₂), r P₂ / (r P₁ + r P₂),
        div_pos hrP₁ hwpos, div_pos hrP₂ hwpos, by field_simp, rfl⟩,
      ⟨r N₁ / (r N₁ + r N₂), r N₂ / (r N₁ + r N₂),
        hposA, hposB, by field_simp, ?_⟩⟩,
    hsupp.1, hsupp.2.2.2⟩
  apply (smul_right_injective E hwne).eq_iff.mp
  rw [step1, hlin4', show (r P₁ + r P₂) = -(r N₁ + r N₂) from by rw [hwN, neg_neg],
    neg_smul, step2]

/-! ### Assembly (the paper's Theorem 5.1) -/

/-- **The empty-sphere obstruction.**  Six distinct ordered points; three
affine dependence rows with the weak sign pattern of the paper's equation
(5.3), summing to zero columnwise, the first row nonzero (the paper's
cyclically relabeled surviving row); witness spheres through the edges
`y 4 y 5`, `y 0 y 1`, `y 2 y 3` respectively, with no vertex in the open
interior and the flanking vertices `y 0`, `y 2`, `y 4` strictly outside.
Conclusion: all three pairs of opposite edges cross in their open
segments. -/
theorem empty_sphere_obstruction (y : Fin 6 → E) (hy : Function.Injective y)
    (a : Fin 3 → E) (R : Fin 3 → ℝ) (hR : ∀ k, 0 ≤ R k)
    (he45₁ : ‖y 4 - a 0‖ = R 0) (he45₂ : ‖y 5 - a 0‖ = R 0)
    (he01₁ : ‖y 0 - a 1‖ = R 1) (he01₂ : ‖y 1 - a 1‖ = R 1)
    (he23₁ : ‖y 2 - a 2‖ = R 2) (he23₂ : ‖y 3 - a 2‖ = R 2)
    (hext : ∀ k j, R k ≤ ‖y j - a k‖)
    (hf0 : R 0 < ‖y 0 - a 0‖)
    (hf1 : R 1 < ‖y 2 - a 1‖)
    (hf2 : R 2 < ‖y 4 - a 2‖)
    (r : Fin 3 → Fin 6 → ℝ)
    (hs00 : 0 ≤ r 0 0) (hs01 : 0 ≤ r 0 1) (hs02 : 0 ≤ r 0 2) (hs03 : r 0 3 = 0)
    (hs04 : r 0 4 ≤ 0) (hs05 : r 0 5 ≤ 0)
    (hs10 : r 1 0 ≤ 0) (hs11 : r 1 1 ≤ 0) (hs12 : 0 ≤ r 1 2) (hs13 : 0 ≤ r 1 3)
    (hs14 : 0 ≤ r 1 4) (hs15 : r 1 5 = 0)
    (hs20 : 0 ≤ r 2 0) (hs21 : r 2 1 = 0) (hs22 : r 2 2 ≤ 0) (hs23 : r 2 3 ≤ 0)
    (hs24 : 0 ≤ r 2 4) (hs25 : 0 ≤ r 2 5)
    (hdep : ∀ k, ∑ j, r k j = 0 ∧ ∑ j, r k j • y j = 0)
    (hsum : ∀ j, r 0 j + r 1 j + r 2 j = 0)
    (hr0 : r 0 ≠ 0) :
    (openSegment ℝ (y 1) (y 2) ∩ openSegment ℝ (y 4) (y 5)).Nonempty
      ∧ (openSegment ℝ (y 3) (y 4) ∩ openSegment ℝ (y 0) (y 1)).Nonempty
      ∧ (openSegment ℝ (y 5) (y 0) ∩ openSegment ℝ (y 2) (y 3)).Nonempty := by
  -- squared versions of the metric hypotheses
  have hextsq : ∀ k j, R k ^ 2 ≤ ‖y j - a k‖ ^ 2 := by
    intro k j
    nlinarith [hext k j, add_nonneg (norm_nonneg (y j - a k)) (hR k),
      sq_nonneg (‖y j - a k‖ - R k)]
  have hf0sq : R 0 ^ 2 < ‖y 0 - a 0‖ ^ 2 := (sq_lt_sq₀ (hR 0) (norm_nonneg _)).2 hf0
  have hf1sq : R 1 ^ 2 < ‖y 2 - a 1‖ ^ 2 := (sq_lt_sq₀ (hR 1) (norm_nonneg _)).2 hf1
  have hf2sq : R 2 ^ 2 < ‖y 4 - a 2‖ ^ 2 := (sq_lt_sq₀ (hR 2) (norm_nonneg _)).2 hf2
  -- the three pairings
  have hpair : ∀ k : Fin 3, ∑ j, r k j * (‖y j - a k‖ ^ 2 - R k ^ 2)
      = ∑ j, r k j * ‖y j‖ ^ 2 := fun k =>
    pairing_identity y (a k) (R k) (r k) (hdep k).1 (hdep k).2
  -- their total vanishes columnwise
  have total : ∑ k : Fin 3, ∑ j, r k j * (‖y j - a k‖ ^ 2 - R k ^ 2) = 0 := by
    rw [Finset.sum_congr rfl (fun k _ => hpair k), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun j _ => by
      rw [← Finset.sum_mul, Fin.sum_univ_three, hsum j, zero_mul])]
    simp
  -- each pairing is a sum of nonnegative terms
  have ez : ∀ (u : E) (b : E) (s : ℝ) (h : ‖u - b‖ = s),
      ‖u - b‖ ^ 2 - s ^ 2 = 0 := by
    intro u b s h
    rw [h, sub_self]
  have hnneg0 : ∀ j : Fin 6, 0 ≤ r 0 j * (‖y j - a 0‖ ^ 2 - R 0 ^ 2) := by
    intro j
    fin_cases j
    · exact mul_nonneg hs00 (sub_nonneg.mpr (hextsq 0 0))
    · exact mul_nonneg hs01 (sub_nonneg.mpr (hextsq 0 1))
    · exact mul_nonneg hs02 (sub_nonneg.mpr (hextsq 0 2))
    · show 0 ≤ r 0 3 * (‖y 3 - a 0‖ ^ 2 - R 0 ^ 2); rw [hs03, zero_mul]
    · show 0 ≤ r 0 4 * (‖y 4 - a 0‖ ^ 2 - R 0 ^ 2)
      rw [ez (y 4) (a 0) (R 0) he45₁, mul_zero]
    · show 0 ≤ r 0 5 * (‖y 5 - a 0‖ ^ 2 - R 0 ^ 2)
      rw [ez (y 5) (a 0) (R 0) he45₂, mul_zero]
  have hnneg1 : ∀ j : Fin 6, 0 ≤ r 1 j * (‖y j - a 1‖ ^ 2 - R 1 ^ 2) := by
    intro j
    fin_cases j
    · show 0 ≤ r 1 0 * (‖y 0 - a 1‖ ^ 2 - R 1 ^ 2)
      rw [ez (y 0) (a 1) (R 1) he01₁, mul_zero]
    · show 0 ≤ r 1 1 * (‖y 1 - a 1‖ ^ 2 - R 1 ^ 2)
      rw [ez (y 1) (a 1) (R 1) he01₂, mul_zero]
    · exact mul_nonneg hs12 (sub_nonneg.mpr (hextsq 1 2))
    · exact mul_nonneg hs13 (sub_nonneg.mpr (hextsq 1 3))
    · exact mul_nonneg hs14 (sub_nonneg.mpr (hextsq 1 4))
    · show 0 ≤ r 1 5 * (‖y 5 - a 1‖ ^ 2 - R 1 ^ 2); rw [hs15, zero_mul]
  have hnneg2 : ∀ j : Fin 6, 0 ≤ r 2 j * (‖y j - a 2‖ ^ 2 - R 2 ^ 2) := by
    intro j
    fin_cases j
    · exact mul_nonneg hs20 (sub_nonneg.mpr (hextsq 2 0))
    · show 0 ≤ r 2 1 * (‖y 1 - a 2‖ ^ 2 - R 2 ^ 2); rw [hs21, zero_mul]
    · show 0 ≤ r 2 2 * (‖y 2 - a 2‖ ^ 2 - R 2 ^ 2)
      rw [ez (y 2) (a 2) (R 2) he23₁, mul_zero]
    · show 0 ≤ r 2 3 * (‖y 3 - a 2‖ ^ 2 - R 2 ^ 2)
      rw [ez (y 3) (a 2) (R 2) he23₂, mul_zero]
    · exact mul_nonneg hs24 (sub_nonneg.mpr (hextsq 2 4))
    · exact mul_nonneg hs25 (sub_nonneg.mpr (hextsq 2 5))
  -- hence each pairing vanishes (linear in the six sum-atoms)
  have hz0 : ∑ j, r 0 j * (‖y j - a 0‖ ^ 2 - R 0 ^ 2) = 0 := by
    have key : (∑ j, r 0 j * ‖y j‖ ^ 2) + (∑ j, r 1 j * ‖y j‖ ^ 2)
        + (∑ j, r 2 j * ‖y j‖ ^ 2) = 0 := by
      have each : ∀ j : Fin 6, r 0 j * ‖y j‖ ^ 2 + r 1 j * ‖y j‖ ^ 2
          + r 2 j * ‖y j‖ ^ 2 = 0 := by
        intro j
        have := hsum j
        nlinarith [this]
      calc (∑ j, r 0 j * ‖y j‖ ^ 2) + (∑ j, r 1 j * ‖y j‖ ^ 2)
          + (∑ j, r 2 j * ‖y j‖ ^ 2)
          = ∑ j, (r 0 j * ‖y j‖ ^ 2 + r 1 j * ‖y j‖ ^ 2
              + r 2 j * ‖y j‖ ^ 2) := by
            simp only [← Finset.sum_add_distrib]
        _ = 0 := by
            rw [Finset.sum_congr rfl (fun j _ => each j)]
            simp
    have p0 := hpair 0
    have p1 := hpair 1
    have p2 := hpair 2
    have n0 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnneg0 j)
    have n1 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnneg1 j)
    have n2 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnneg2 j)
    linarith
  have hz1 : ∑ j, r 1 j * (‖y j - a 1‖ ^ 2 - R 1 ^ 2) = 0 := by
    have key : (∑ j, r 0 j * ‖y j‖ ^ 2) + (∑ j, r 1 j * ‖y j‖ ^ 2)
        + (∑ j, r 2 j * ‖y j‖ ^ 2) = 0 := by
      have each : ∀ j : Fin 6, r 0 j * ‖y j‖ ^ 2 + r 1 j * ‖y j‖ ^ 2
          + r 2 j * ‖y j‖ ^ 2 = 0 := by
        intro j
        have := hsum j
        nlinarith [this]
      calc (∑ j, r 0 j * ‖y j‖ ^ 2) + (∑ j, r 1 j * ‖y j‖ ^ 2)
          + (∑ j, r 2 j * ‖y j‖ ^ 2)
          = ∑ j, (r 0 j * ‖y j‖ ^ 2 + r 1 j * ‖y j‖ ^ 2
              + r 2 j * ‖y j‖ ^ 2) := by
            simp only [← Finset.sum_add_distrib]
        _ = 0 := by
            rw [Finset.sum_congr rfl (fun j _ => each j)]
            simp
    have p0 := hpair 0
    have p1 := hpair 1
    have p2 := hpair 2
    have n0 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnneg0 j)
    have n1 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnneg1 j)
    have n2 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnneg2 j)
    linarith
  have hz2 : ∑ j, r 2 j * (‖y j - a 2‖ ^ 2 - R 2 ^ 2) = 0 := by
    have key : (∑ j, r 0 j * ‖y j‖ ^ 2) + (∑ j, r 1 j * ‖y j‖ ^ 2)
        + (∑ j, r 2 j * ‖y j‖ ^ 2) = 0 := by
      have each : ∀ j : Fin 6, r 0 j * ‖y j‖ ^ 2 + r 1 j * ‖y j‖ ^ 2
          + r 2 j * ‖y j‖ ^ 2 = 0 := by
        intro j
        have := hsum j
        nlinarith [this]
      calc (∑ j, r 0 j * ‖y j‖ ^ 2) + (∑ j, r 1 j * ‖y j‖ ^ 2)
          + (∑ j, r 2 j * ‖y j‖ ^ 2)
          = ∑ j, (r 0 j * ‖y j‖ ^ 2 + r 1 j * ‖y j‖ ^ 2
              + r 2 j * ‖y j‖ ^ 2) := by
            simp only [← Finset.sum_add_distrib]
        _ = 0 := by
            rw [Finset.sum_congr rfl (fun j _ => each j)]
            simp
    have p0 := hpair 0
    have p1 := hpair 1
    have p2 := hpair 2
    have n0 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnneg0 j)
    have n1 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnneg1 j)
    have n2 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnneg2 j)
    linarith
  -- plus-forms of the per-row equations
  have s0 : r 0 1 + r 0 2 + r 0 0 + r 0 3 + r 0 4 + r 0 5 = 0 := by
    have h := (hdep 0).1
    rw [Fin.sum_univ_six] at h
    linarith
  have l0 : r 0 1 • y 1 + r 0 2 • y 2 + r 0 0 • y 0 + r 0 3 • y 3
      + r 0 4 • y 4 + r 0 5 • y 5 = 0 := by
    have h := (hdep 0).2
    rw [Fin.sum_univ_six] at h
    linear_combination (norm := abel) h
  have s1 : r 1 3 + r 1 4 + r 1 2 + r 1 5 + r 1 0 + r 1 1 = 0 := by
    have h := (hdep 1).1
    rw [Fin.sum_univ_six] at h
    linarith
  have l1 : r 1 3 • y 3 + r 1 4 • y 4 + r 1 2 • y 2 + r 1 5 • y 5
      + r 1 0 • y 0 + r 1 1 • y 1 = 0 := by
    have h := (hdep 1).2
    rw [Fin.sum_univ_six] at h
    linear_combination (norm := abel) h
  have s2 : r 2 5 + r 2 0 + r 2 4 + r 2 1 + r 2 2 + r 2 3 = 0 := by
    have h := (hdep 2).1
    rw [Fin.sum_univ_six] at h
    linarith
  have l2 : r 2 5 • y 5 + r 2 0 • y 0 + r 2 4 • y 4 + r 2 1 • y 1
      + r 2 2 • y 2 + r 2 3 • y 3 = 0 := by
    have h := (hdep 2).2
    rw [Fin.sum_univ_six] at h
    linear_combination (norm := abel) h
  -- row 1 crossing
  have t0 := row_crossing y (a 0) (R 0) (r 0) hy 1 2 0 3 4 5
    (by intro j; fin_cases j <;> simp)
    hs01 hs02 hs00 hs03 hs04 hs05
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    he45₁ he45₂ (fun j => hextsq 0 j) hf0sq s0 l0 hz0 hr0
  -- column cancellation: rows 2 and 3 survive
  have hr11 : r 1 1 ≠ 0 := by
    intro h
    have h1 := hsum 1
    rw [h, hs21] at h1
    exact t0.2.1 (by linarith)
  have hr1ne : r 1 ≠ 0 := by
    intro h
    exact hr11 (congrFun h 1)
  have hr25 : r 2 5 ≠ 0 := by
    intro h
    have h5 := hsum 5
    rw [h, hs15] at h5
    exact t0.2.2 (by linarith)
  have hr2ne : r 2 ≠ 0 := by
    intro h
    exact hr25 (congrFun h 5)
  have t1 := row_crossing y (a 1) (R 1) (r 1) hy 3 4 2 5 0 1
    (by intro j; fin_cases j <;> simp)
    hs13 hs14 hs12 hs15 hs10 hs11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    he01₁ he01₂ (fun j => hextsq 1 j) hf1sq s1 l1 hz1 hr1ne
  have t2 := row_crossing y (a 2) (R 2) (r 2) hy 5 0 4 1 2 3
    (by intro j; fin_cases j <;> simp)
    hs25 hs20 hs24 hs21 hs22 hs23
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    he23₁ he23₂ (fun j => hextsq 2 j) hf2sq s2 l2 hz2 hr2ne
  exact ⟨t0.1, t1.1, t2.1⟩

#print axioms empty_sphere_obstruction
#print axioms row_crossing
#print axioms no_dep_on_sphere
#print axioms pair_product_zero
#print axioms pairing_identity

/-! ### Weak-witness variant

How much of the obstruction survives when the strict flanking hypotheses
are weakened to plain exteriority (`R k ≤ ‖y j - a k‖` for every vertex)?
Appendix B shows the full crossing conclusion can fail; what does hold is
recorded here: (i) every pairing is forced to zero, and (ii) no dependence
row can vanish — a 4-versus-3 support count against `no_dep_on_sphere`.
Where a single edge retains a strict flank, the crossing conclusion for
that edge is recovered by `row_crossing` unchanged.

The combinatorial input is unchanged (sign patterns of equation (5.3),
columnwise sum zero, affine dependences, first row nonzero); only the
metric input weakens. -/

omit [InnerProductSpace ℝ E] in
/-- With only weak exteriority (every point weakly outside the sphere, no
strict flanking anywhere), each pairing term is still nonnegative: the
nonnegative-coefficient columns pair a nonnegative coefficient with a
nonnegative power, the zero column vanishes, and the designated edge
columns lie on the sphere, so their power is exactly zero — no sign
condition is needed on them. -/
theorem pairing_nonneg_weak (y : Fin 6 → E) (b : E) {R : ℝ} (s : Fin 6 → ℝ)
    (P₁ P₂ P₃ Z N₁ N₂ : Fin 6)
    (cols : ∀ j : Fin 6, j = P₁ ∨ j = P₂ ∨ j = P₃ ∨ j = Z ∨ j = N₁ ∨ j = N₂)
    (hP₁ : 0 ≤ s P₁) (hP₂ : 0 ≤ s P₂) (hP₃ : 0 ≤ s P₃) (hZ : s Z = 0)
    (hedge₁ : ‖y N₁ - b‖ = R) (hedge₂ : ‖y N₂ - b‖ = R)
    (hext : ∀ j, R ^ 2 ≤ ‖y j - b‖ ^ 2) :
    ∀ j, 0 ≤ s j * (‖y j - b‖ ^ 2 - R ^ 2) := by
  intro j
  rcases cols j with g | g | g | g | g | g
  · rw [g]; exact mul_nonneg hP₁ (sub_nonneg.mpr (hext _))
  · rw [g]; exact mul_nonneg hP₂ (sub_nonneg.mpr (hext _))
  · rw [g]; exact mul_nonneg hP₃ (sub_nonneg.mpr (hext _))
  · rw [g, hZ, zero_mul]
  · rw [g]
    have e : ‖y N₁ - b‖ ^ 2 - R ^ 2 = 0 := by rw [hedge₁, sub_self]
    rw [e, mul_zero]
  · rw [g]
    have e : ‖y N₂ - b‖ ^ 2 - R ^ 2 = 0 := by rw [hedge₂, sub_self]
    rw [e, mul_zero]

-- The sign-pattern interface keeps all eighteen hypotheses of equation
-- (5.3) so the statement records the full combinatorial input; the six
-- negative-column bounds on designated edge columns are not needed (their
-- powers vanish), hence the local linter suppression.
set_option linter.unusedVariables false in
/-- **The weak-witness obstruction.**  The setting of
`empty_sphere_obstruction` with the strict flanking hypotheses `hf0`,
`hf1`, `hf2` removed: only weak exteriority of every vertex from every
witness sphere is assumed.  Conclusions:

* no dependence row vanishes — the 4-versus-3 non-cancellation count: if
  a row vanishes, the other two are negatives of each other columnwise,
  so at every column where their sign patterns agree (or one is zero) the
  surviving coefficient is pinned to zero, confining the first row's
  support to at most the three columns of opposite allowed signs, while
  `no_dep_on_sphere` forces a nonzero dependence supported on a sphere to
  use at least four columns;
* every pairing vanishes: `∑ j, r k j * (‖y j - a k‖ ^ 2 - R k ^ 2) = 0`
  for each `k`, equivalently `∑ j, r k j * ‖y j‖ ^ 2 = 0` by
  `pairing_identity`. -/
theorem weak_witness_obstruction (y : Fin 6 → E) (hy : Function.Injective y)
    (a : Fin 3 → E) (R : Fin 3 → ℝ)
    (he45₁ : ‖y 4 - a 0‖ = R 0) (he45₂ : ‖y 5 - a 0‖ = R 0)
    (he01₁ : ‖y 0 - a 1‖ = R 1) (he01₂ : ‖y 1 - a 1‖ = R 1)
    (he23₁ : ‖y 2 - a 2‖ = R 2) (he23₂ : ‖y 3 - a 2‖ = R 2)
    (hext : ∀ k j, R k ≤ ‖y j - a k‖)
    (r : Fin 3 → Fin 6 → ℝ)
    (hs00 : 0 ≤ r 0 0) (hs01 : 0 ≤ r 0 1) (hs02 : 0 ≤ r 0 2) (hs03 : r 0 3 = 0)
    (hs04 : r 0 4 ≤ 0) (hs05 : r 0 5 ≤ 0)
    (hs10 : r 1 0 ≤ 0) (hs11 : r 1 1 ≤ 0) (hs12 : 0 ≤ r 1 2) (hs13 : 0 ≤ r 1 3)
    (hs14 : 0 ≤ r 1 4) (hs15 : r 1 5 = 0)
    (hs20 : 0 ≤ r 2 0) (hs21 : r 2 1 = 0) (hs22 : r 2 2 ≤ 0) (hs23 : r 2 3 ≤ 0)
    (hs24 : 0 ≤ r 2 4) (hs25 : 0 ≤ r 2 5)
    (hdep : ∀ k, ∑ j, r k j = 0 ∧ ∑ j, r k j • y j = 0)
    (hsum : ∀ j, r 0 j + r 1 j + r 2 j = 0)
    (hr0 : r 0 ≠ 0) :
    r 0 ≠ 0 ∧ r 1 ≠ 0 ∧ r 2 ≠ 0
      ∧ (∑ j, r 0 j * (‖y j - a 0‖ ^ 2 - R 0 ^ 2) = 0
        ∧ ∑ j, r 1 j * (‖y j - a 1‖ ^ 2 - R 1 ^ 2) = 0
        ∧ ∑ j, r 2 j * (‖y j - a 2‖ ^ 2 - R 2 ^ 2) = 0)
      ∧ (∑ j, r 0 j * ‖y j‖ ^ 2 = 0 ∧ ∑ j, r 1 j * ‖y j‖ ^ 2 = 0
        ∧ ∑ j, r 2 j * ‖y j‖ ^ 2 = 0) := by
  -- nonnegative radii from the edge equations
  have hR0 : 0 ≤ R 0 := by rw [← he45₁]; exact norm_nonneg _
  have hR1 : 0 ≤ R 1 := by rw [← he01₁]; exact norm_nonneg _
  have hR2 : 0 ≤ R 2 := by rw [← he23₁]; exact norm_nonneg _
  have hRk : ∀ k : Fin 3, 0 ≤ R k := by
    intro k
    fin_cases k
    · exact hR0
    · exact hR1
    · exact hR2
  -- squared weak exteriority
  have hextsq : ∀ k j, R k ^ 2 ≤ ‖y j - a k‖ ^ 2 := by
    intro k j
    nlinarith [hext k j, add_nonneg (norm_nonneg (y j - a k)) (hRk k),
      sq_nonneg (‖y j - a k‖ - R k)]
  -- piece (a): termwise nonnegativity of every pairing
  have hnn0 := pairing_nonneg_weak y (a 0) (r 0) 0 1 2 3 4 5
    (by intro j; fin_cases j <;> simp) hs00 hs01 hs02 hs03 he45₁ he45₂
    (fun j => hextsq 0 j)
  have hnn1 := pairing_nonneg_weak y (a 1) (r 1) 2 3 4 5 0 1
    (by intro j; fin_cases j <;> simp) hs12 hs13 hs14 hs15 he01₁ he01₂
    (fun j => hextsq 1 j)
  have hnn2 := pairing_nonneg_weak y (a 2) (r 2) 0 4 5 1 2 3
    (by intro j; fin_cases j <;> simp) hs20 hs24 hs25 hs21 he23₁ he23₂
    (fun j => hextsq 2 j)
  -- pairing identities per row
  have hpair : ∀ k : Fin 3, ∑ j, r k j * (‖y j - a k‖ ^ 2 - R k ^ 2)
      = ∑ j, r k j * ‖y j‖ ^ 2 := fun k =>
    pairing_identity y (a k) (R k) (r k) (hdep k).1 (hdep k).2
  -- norm-side column sum vanishes
  have totalN : (∑ j, r 0 j * ‖y j‖ ^ 2) + (∑ j, r 1 j * ‖y j‖ ^ 2)
      + (∑ j, r 2 j * ‖y j‖ ^ 2) = 0 := by
    have each : ∀ j : Fin 6, r 0 j * ‖y j‖ ^ 2 + r 1 j * ‖y j‖ ^ 2
        + r 2 j * ‖y j‖ ^ 2 = 0 := by
      intro j
      have := hsum j
      nlinarith [this]
    calc (∑ j, r 0 j * ‖y j‖ ^ 2) + (∑ j, r 1 j * ‖y j‖ ^ 2)
        + (∑ j, r 2 j * ‖y j‖ ^ 2)
        = ∑ j, (r 0 j * ‖y j‖ ^ 2 + r 1 j * ‖y j‖ ^ 2
            + r 2 j * ‖y j‖ ^ 2) := by
          simp only [← Finset.sum_add_distrib]
      _ = 0 := by
          rw [Finset.sum_congr rfl (fun j _ => each j)]
          simp
  -- hence each pairing vanishes
  have hz0 : ∑ j, r 0 j * (‖y j - a 0‖ ^ 2 - R 0 ^ 2) = 0 := by
    have n0 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnn0 j)
    have n1 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnn1 j)
    have n2 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnn2 j)
    have p0 := hpair 0
    have p1 := hpair 1
    have p2 := hpair 2
    linarith
  have hz1 : ∑ j, r 1 j * (‖y j - a 1‖ ^ 2 - R 1 ^ 2) = 0 := by
    have n0 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnn0 j)
    have n1 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnn1 j)
    have n2 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnn2 j)
    have p0 := hpair 0
    have p1 := hpair 1
    have p2 := hpair 2
    linarith
  have hz2 : ∑ j, r 2 j * (‖y j - a 2‖ ^ 2 - R 2 ^ 2) = 0 := by
    have n0 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnn0 j)
    have n1 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnn1 j)
    have n2 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hnn2 j)
    have p0 := hpair 0
    have p1 := hpair 1
    have p2 := hpair 2
    linarith
  -- norm-side vanishing
  have n0 : ∑ j, r 0 j * ‖y j‖ ^ 2 = 0 := by rw [← hpair 0]; exact hz0
  have n1 : ∑ j, r 1 j * ‖y j‖ ^ 2 = 0 := by rw [← hpair 1]; exact hz1
  have n2 : ∑ j, r 2 j * ‖y j‖ ^ 2 = 0 := by rw [← hpair 2]; exact hz2
  -- support confinement: every nonzero coefficient of row k sits on sphere k
  have on0 : ∀ j, r 0 j ≠ 0 → ‖y j - a 0‖ = R 0 := by
    intro j hj
    have tz : r 0 j * (‖y j - a 0‖ ^ 2 - R 0 ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn0 i)).mp hz0 j
        (Finset.mem_univ j)
    rcases mul_eq_zero.mp tz with g | g
    · exact absurd g hj
    · exact (sq_eq_sq₀ (norm_nonneg (y j - a 0)) hR0).mp (sub_eq_zero.mp g)
  -- non-vanishing of row 1: rows 0 and 2 become negatives of each other
  have hr1 : r 1 ≠ 0 := by
    intro h
    have hneg : ∀ j, r 2 j = -r 0 j := by
      intro j
      have hj := hsum j
      have h1j : r 1 j = 0 := congrFun h j
      rw [h1j] at hj
      linarith
    -- pins at columns where the sign patterns of rows 0 and 2 agree or vanish
    have p0 : r 0 0 = 0 := by
      have h0 := hneg 0
      linarith [hs00, hs20]
    have p1 : r 0 1 = 0 := by
      have h1 := hneg 1
      rw [hs21] at h1
      linarith
    have p3 : r 0 3 = 0 := hs03
    -- reduced three-column dependence, supported on the sphere
    have s3 : r 0 2 + r 0 4 + r 0 5 = 0 := by
      have hh := (hdep 0).1
      rw [Fin.sum_univ_six] at hh
      rw [p0, p1, p3] at hh
      linarith
    have l3 : r 0 2 • y 2 + r 0 4 • y 4 + r 0 5 • y 5 = 0 := by
      have hh := (hdep 0).2
      rw [Fin.sum_univ_six] at hh
      rw [p0, p1, p3] at hh
      simpa using hh
    have t := no_dep_on_sphere (y 2) (y 4) (y 5) (a 0) (r 0 2) (r 0 4) (r 0 5)
      s3 l3 (fun g => on0 2 g) (fun g => on0 4 g) (fun g => on0 5 g)
      (fun g => (by decide : (2 : Fin 6) ≠ 4) (hy g))
      (fun g => (by decide : (2 : Fin 6) ≠ 5) (hy g))
      (fun g => (by decide : (4 : Fin 6) ≠ 5) (hy g))
    apply hr0
    funext j
    fin_cases j
    · exact p0
    · exact p1
    · exact t.1
    · exact p3
    · exact t.2.1
    · exact t.2.2
  -- non-vanishing of row 2: rows 0 and 1 become negatives of each other
  have hr2 : r 2 ≠ 0 := by
    intro h
    have hneg : ∀ j, r 1 j = -r 0 j := by
      intro j
      have hj := hsum j
      have h2j : r 2 j = 0 := congrFun h j
      rw [h2j] at hj
      linarith
    have p2 : r 0 2 = 0 := by
      have h2 := hneg 2
      linarith [hs02, hs12]
    have p3 : r 0 3 = 0 := hs03
    have p5 : r 0 5 = 0 := by
      have h5 := hneg 5
      rw [hs15] at h5
      linarith
    have s3 : r 0 0 + r 0 1 + r 0 4 = 0 := by
      have hh := (hdep 0).1
      rw [Fin.sum_univ_six] at hh
      rw [p2, p3, p5] at hh
      linarith
    have l3 : r 0 0 • y 0 + r 0 1 • y 1 + r 0 4 • y 4 = 0 := by
      have hh := (hdep 0).2
      rw [Fin.sum_univ_six] at hh
      rw [p2, p3, p5] at hh
      simpa using hh
    have t := no_dep_on_sphere (y 0) (y 1) (y 4) (a 0) (r 0 0) (r 0 1) (r 0 4)
      s3 l3 (fun g => on0 0 g) (fun g => on0 1 g) (fun g => on0 4 g)
      (fun g => (by decide : (0 : Fin 6) ≠ 1) (hy g))
      (fun g => (by decide : (0 : Fin 6) ≠ 4) (hy g))
      (fun g => (by decide : (1 : Fin 6) ≠ 4) (hy g))
    apply hr0
    funext j
    fin_cases j
    · exact t.1
    · exact t.2.1
    · exact p2
    · exact p3
    · exact t.2.2
    · exact p5
  exact ⟨hr0, hr1, hr2, ⟨hz0, hz1, hz2⟩, ⟨n0, n1, n2⟩⟩

set_option linter.unusedVariables false in
/-- Under weak witnesses, a strictly positive first-row pairing
contradicts the vanishing proved by `weak_witness_obstruction`. -/
theorem weak_witness_one_long_edge (y : Fin 6 → E) (hy : Function.Injective y)
    (a : Fin 3 → E) (R : Fin 3 → ℝ)
    (he45₁ : ‖y 4 - a 0‖ = R 0) (he45₂ : ‖y 5 - a 0‖ = R 0)
    (he01₁ : ‖y 0 - a 1‖ = R 1) (he01₂ : ‖y 1 - a 1‖ = R 1)
    (he23₁ : ‖y 2 - a 2‖ = R 2) (he23₂ : ‖y 3 - a 2‖ = R 2)
    (hext : ∀ k j, R k ≤ ‖y j - a k‖)
    (r : Fin 3 → Fin 6 → ℝ)
    (hs00 : 0 ≤ r 0 0) (hs01 : 0 ≤ r 0 1) (hs02 : 0 ≤ r 0 2) (hs03 : r 0 3 = 0)
    (hs04 : r 0 4 ≤ 0) (hs05 : r 0 5 ≤ 0)
    (hs10 : r 1 0 ≤ 0) (hs11 : r 1 1 ≤ 0) (hs12 : 0 ≤ r 1 2) (hs13 : 0 ≤ r 1 3)
    (hs14 : 0 ≤ r 1 4) (hs15 : r 1 5 = 0)
    (hs20 : 0 ≤ r 2 0) (hs21 : r 2 1 = 0) (hs22 : r 2 2 ≤ 0) (hs23 : r 2 3 ≤ 0)
    (hs24 : 0 ≤ r 2 4) (hs25 : 0 ≤ r 2 5)
    (hdep : ∀ k, ∑ j, r k j = 0 ∧ ∑ j, r k j • y j = 0)
    (hsum : ∀ j, r 0 j + r 1 j + r 2 j = 0)
    (hr0 : r 0 ≠ 0)
    (hN0 : 0 < ∑ j, r 0 j * ‖y j‖ ^ 2) : False := by
  have t := weak_witness_obstruction y hy a R he45₁ he45₂ he01₁ he01₂ he23₁ he23₂
    hext r hs00 hs01 hs02 hs03 hs04 hs05 hs10 hs11 hs12 hs13 hs14 hs15 hs20 hs21
    hs22 hs23 hs24 hs25 hdep hsum hr0
  exact (ne_of_gt hN0) t.2.2.2.2.1

#print axioms pairing_nonneg_weak
#print axioms weak_witness_obstruction
#print axioms weak_witness_one_long_edge
