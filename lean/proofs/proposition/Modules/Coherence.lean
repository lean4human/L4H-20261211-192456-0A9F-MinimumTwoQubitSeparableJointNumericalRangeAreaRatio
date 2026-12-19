import Mathlib

open Matrix
open scoped BigOperators ComplexOrder

namespace ZeroA9F

def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A coherence of a normalized positive semidefinite matrix has modulus at most one half. -/
theorem density_coherence_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensity ρ) {p q : ι} (hpq : p ≠ q) : ‖ρ q p‖ ≤ 1/2 := by
  have hdiag (i : ι) := Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := i))
  have hsum : (ρ p p).re + (ρ q q).re ≤ 1 := by
    calc
      _ = ∑ i ∈ ({p,q} : Finset ι), (ρ i i).re := by simp [hpq]
      _ ≤ ∑ i, (ρ i i).re :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (hdiag i).1
      _ = 1 := by
        simpa [Matrix.trace, Matrix.diag] using congrArg Complex.re hρ.2
  let f : Fin 2 → ι := ![p,q]
  have hdet := (Complex.nonneg_iff.mp (hρ.1.submatrix f).det_nonneg).1
  have hstar := hρ.1.isHermitian.apply p q
  have hmul : ρ p q * ρ q p = (Complex.normSq (ρ q p) : ℂ) := by
    rw [← hstar, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rw [Matrix.det_fin_two] at hdet
  change 0 ≤ (ρ p p * ρ q q - ρ p q * ρ q p).re at hdet
  simp only [hmul, Complex.sub_re, Complex.mul_re, ← (hdiag p).2, zero_mul,
    sub_zero, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hdet
  have hsquare : ((ρ p p).re + (ρ q q).re)^2 ≤ 1^2 :=
    pow_le_pow_left₀ (add_nonneg (hdiag p).1 (hdiag q).1) hsum 2
  nlinarith only [hdet, hsquare, sq_nonneg ((ρ p p).re - (ρ q q).re)]

private theorem pureDensity_of_norm {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (hv : ∑ i, ‖v i‖^2 = 1) : IsDensity (Matrix.vecMulVec v (star v)) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_⟩
  rw [Matrix.trace_vecMulVec]
  change (∑ i, v i * star (v i)) = 1
  calc
    _ = ∑ i, star (v i) * v i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ = 1 := by
      simp_rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      exact_mod_cast hv

/-- Every complex coherence in the closed radius-one-half disk is attained by
a normalized pure state supported on the two specified basis vectors. -/
theorem exists_pureDensity_coherence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι} (hpq : p ≠ q) (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ∃ v : ι → ℂ, IsDensity (Matrix.vecMulVec v (star v)) ∧
      (Matrix.vecMulVec v (star v)) q p = z := by
  let D := Real.sqrt (1-4*‖z‖^2)
  let r := (1+D)/2
  let c := Real.sqrt r
  have hD : D^2 = 1-4*‖z‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hprod : r*(1-r) = ‖z‖^2 := by
    dsimp [r]
    nlinarith only [hD]
  have hc : 0 < c := Real.sqrt_pos.2 hr
  have hc2 : c^2 = r := Real.sq_sqrt hr.le
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let u : ι → ℂ := fun i => if i = p then (c : ℂ) else if i = q then z/(c : ℂ) else 0
  have hu (i : ι) : ‖u i‖^2 =
      (if i = p then c^2 else 0) + (if i = q then (‖z‖/c)^2 else 0) := by
    by_cases h₁ : i = p
    · subst i
      simp [u, hpq, Complex.norm_real, abs_of_pos hc]
    · by_cases h₂ : i = q
      · subst i
        simp [u, hpq.symm, Complex.norm_real, abs_of_pos hc]
      · simp [u, h₁, h₂]
  have hsum : ∑ i, ‖u i‖^2 = 1 := by
    simp_rw [hu]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [div_pow, hc2, ← hprod, mul_div_cancel_left₀ _ hr.ne']
    ring
  refine ⟨u, pureDensity_of_norm u hsum, ?_⟩
  change u q * star (u p) = z
  simp [u, hpq.symm, hc0]

end ZeroA9F
