import MagicBalance

open Matrix
open scoped BigOperators ComplexOrder

namespace ZeroA9F

/-- A normalized vector defines a positive semidefinite trace-one dyad. -/
theorem unitVector_dyad_is_density {z : Vec} (hz : unitVector z) :
    (Matrix.vecMulVec z (star z)).PosSemidef ∧ (Matrix.vecMulVec z (star z)).trace = 1 := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star z, ?_⟩
  rw [Matrix.trace_vecMulVec, dotProduct_comm]
  change (∑ i, star (z i) * z i) = 1
  simp_rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum]
  rw [show (∑ i, Complex.normSq (z i)) = 1 from hz, Complex.ofReal_one]

/-- Evaluating the quadratic form agrees with the density-matrix expectation. -/
theorem quadratic_eq_dyad_trace_re (W : Operator) (z : Vec) :
    quadratic W z = (Matrix.vecMulVec z (star z) * W).trace.re := by
  unfold quadratic
  rw [Matrix.trace_mul_comm (Matrix.vecMulVec z (star z)) W, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm (W *ᵥ z) (star z)]

private theorem min_eigenvalue_le_trace (W : Operator) (hW : W.IsHermitian) (lower : ℝ)
    (hlower : ∀ i, lower ≤ hW.eigenvalues i) (ρ : Operator) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    lower ≤ (ρ * W).trace.re := by
  let U : Operator := hW.eigenvectorUnitary
  let D : Operator := Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hW.eigenvalues)
  let T := Uᴴ * ρ * U
  have hdiag : W = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hW.spectral_theorem
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hW.eigenvectorUnitary
  have hT : T.PosSemidef := hρ.conjTranspose_mul_mul_same U
  have htr : T.trace = 1 := by
    dsimp only [T]
    rw [Matrix.trace_mul_cycle, hU, one_mul, ht]
  have hsame : (ρ * W).trace = (T * D).trace := by
    change (ρ * W).trace = (Uᴴ * ρ * U * D).trace
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rw [← Matrix.mul_assoc Uᴴ ρ U]
  have hweights : (∑ i, (T i i).re) = 1 := by
    simpa only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] using congrArg Complex.re htr
  rw [hsame]
  change lower ≤ (∑ i, (T * Matrix.diagonal (fun j => (hW.eigenvalues j : ℂ))) i i).re
  simp only [Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  calc
    lower = ∑ i, (T i i).re * lower := by rw [← Finset.sum_mul, hweights, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hlower i) (Complex.nonneg_iff.mp hT.diag_nonneg).1

/-- A Hermitian quadratic form attains its unit-vector minimum. Its
minimizer also lower-bounds every positive semidefinite trace-one expectation. -/
theorem exists_pure_minimum (W : Operator) (hW : W.IsHermitian) :
    ∃ z : Vec, unitVector z ∧
      (∀ v : Vec, unitVector v → quadratic W z ≤ quadratic W v) ∧
      ∀ ρ : Operator, ρ.PosSemidef → ρ.trace = 1 → quadratic W z ≤ (ρ * W).trace.re := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ hW.eigenvalues Finset.univ_nonempty
  let z : Vec := ⇑(hW.eigenvectorBasis i)
  have hz : unitVector z := by
    unfold unitVector
    simp_rw [Complex.normSq_eq_norm_sq]
    change (∑ j, ‖(hW.eigenvectorBasis i) j‖ ^ 2) = 1
    rw [← EuclideanSpace.norm_sq_eq, hW.eigenvectorBasis.orthonormal.1 i, one_pow]
  have heig : quadratic W z = hW.eigenvalues i := hW.eigenvalues_eq i |>.symm
  have hρ (ρ : Operator) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
      quadratic W z ≤ (ρ * W).trace.re := by
    rw [heig]
    exact min_eigenvalue_le_trace W hW _ (fun j => hi j (Finset.mem_univ j)) ρ hp ht
  refine ⟨z, hz, ?_, hρ⟩
  intro v hv
  obtain ⟨hp, ht⟩ := unitVector_dyad_is_density hv
  rw [quadratic_eq_dyad_trace_re W v]
  exact hρ _ hp ht

end ZeroA9F
