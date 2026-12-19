import Coherence
import SeparableRange

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder ENNReal Kronecker

namespace ZeroA9F

open AreaRatio

private def p : Fin 2 × Fin 2 := (0,0)
private def q : Fin 2 × Fin 2 := (1,1)

private theorem p_ne_q : p ≠ q := by decide

def witnessA : BipartiteMatrix := Matrix.single p q 1 + Matrix.single q p 1
def witnessB : BipartiteMatrix := Matrix.single p q (-Complex.I) + Matrix.single q p Complex.I

theorem witnessA_hermitian : witnessA.IsHermitian := by
  change witnessAᴴ = witnessA
  simp [witnessA, add_comm]

theorem witnessB_hermitian : witnessB.IsHermitian := by
  change witnessBᴴ = witnessB
  simp [witnessB, add_comm]

private theorem trace_coordinates {ρ : BipartiteMatrix} (hρ : ρ.IsHermitian) :
    ((ρ * witnessA).trace.re, (ρ * witnessB).trace.re) =
      Complex.measurableEquivRealProd ((2 : ℂ) * ρ q p) := by
  have h := hρ.apply p q
  simp only [Complex.measurableEquivRealProd_apply, witnessA, witnessB, mul_add, Matrix.trace_add,
    Matrix.trace_mul_single, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← h]
  rw [Complex.star_def]
  apply Prod.ext
  · simp [Complex.add_re, Complex.mul_re]
    ring
  · simp [Complex.add_re, Complex.mul_re, Complex.mul_im]
    ring

/-- The planar image of the closed Euclidean disk of a given radius. -/
def disk (r : ℝ) : Set (ℝ × ℝ) :=
  Complex.measurableEquivRealProd '' Metric.closedBall (0 : ℂ) r

private theorem range_eq_disk (S : Set BipartiteMatrix) (r : ℝ)
    (hS : S ⊆ allStates)
    (hupper : ∀ ρ ∈ S, ‖ρ q p‖ ≤ r/2)
    (hattain : ∀ z : ℂ, ‖z‖ ≤ r/2 → ∃ ρ ∈ S, ρ q p = z) :
    jointRange S witnessA witnessB = disk r := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ρ,hρ,rfl⟩
    refine ⟨(2 : ℂ) * ρ q p, ?_, (trace_coordinates (hS hρ).1.isHermitian).symm⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
    norm_num
    linarith only [hupper ρ hρ]
  · rintro _ ⟨z,hz,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz' : ‖z / (2 : ℂ)‖ ≤ r/2 := by
      rw [norm_div]
      norm_num
      linarith only [hz]
    obtain ⟨ρ,hρ,heq⟩ := hattain (z/2) hz'
    refine ⟨ρ,hρ,?_⟩
    change ((ρ * witnessA).trace.re, (ρ * witnessB).trace.re) = _
    rw [trace_coordinates (hS hρ).1.isHermitian, heq]
    congr 1
    ring

theorem all_jointRange_eq_unit_disk : jointRange allStates witnessA witnessB = disk 1 := by
  apply range_eq_disk _ _ (fun _ h => h)
  · intro ρ hρ
    exact density_coherence_bound hρ p_ne_q
  · intro z hz
    obtain ⟨v,hv,heq⟩ := exists_pureDensity_coherence p_ne_q z hz
    exact ⟨Matrix.vecMulVec v (star v),hv,heq⟩

private theorem sep_coherence_bound {ρ : BipartiteMatrix} (hρ : ρ ∈ separableStates) :
    ‖ρ q p‖ ≤ 1/4 := by
  obtain ⟨m,w,L,R,hw,hsum,heq⟩ := hρ.2
  rw [heq]
  calc
    _ ≤ ∑ i, ‖(w i : ℂ) * L i q.1 p.1 * R i q.2 p.2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, w i * (1/4) := by
      apply Finset.sum_le_sum
      intro i _
      have hL : ‖L i q.1 p.1‖ ≤ 1/2 :=
        density_coherence_bound (hw i).2.1 (by decide)
      have hR : ‖R i q.2 p.2‖ ≤ 1/2 :=
        density_coherence_bound (hw i).2.2 (by decide)
      have hm := mul_le_mul hL hR (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i).1, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw i).1
      linarith only [hm]
    _ = 1/4 := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem sep_coherence_attainment (z : ℂ) (hz : ‖z‖ ≤ 1/4) :
    ∃ ρ ∈ separableStates, ρ q p = z := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨v,hv,hvE⟩ := exists_pureDensity_coherence h01 (1/2) (by norm_num)
  have hz' : ‖(2 : ℂ) * z‖ ≤ 1/2 := by
    rw [norm_mul]
    norm_num
    linarith only [hz]
  obtain ⟨w,hw,hwE⟩ := exists_pureDensity_coherence h01 ((2 : ℂ) * z) hz'
  let L : LocalMatrix := Matrix.vecMulVec v (star v)
  let R : LocalMatrix := Matrix.vecMulVec w (star w)
  let ρ := L ⊗ₖ R
  have hρ : ρ ∈ allStates :=
    ⟨hv.1.kronecker hw.1, by
      change (L ⊗ₖ R).trace = 1
      rw [Matrix.trace_kronecker, hv.2, hw.2, mul_one]⟩
  refine ⟨ρ, ⟨hρ,1,fun _ => 1,fun _ => L,fun _ => R,fun _ => ⟨zero_le_one,hv,hw⟩,?_,?_⟩,?_⟩
  · simp
  · intro i k
    simp [ρ]
  · change L 1 0 * R 1 0 = z
    dsimp only [L, R]
    rw [hvE, hwE]
    ring

theorem sep_jointRange_eq_half_disk : jointRange separableStates witnessA witnessB = disk (1/2) := by
  apply range_eq_disk _ _ separableStates_subset_allStates
  · intro ρ hρ
    have h := sep_coherence_bound hρ
    linarith only [h]
  · intro z hz
    exact sep_coherence_attainment z (by linarith only [hz])

theorem volume_disk (r : ℝ) : volume (disk r) = ENNReal.ofReal r ^ 2 * NNReal.pi := by
  rw [disk, Complex.measurableEquivRealProd.image_eq_preimage_symm,
    ← Complex.measurableEquivRealProd.symm.map_apply,
    (Complex.volume_preserving_equiv_real_prod.symm _).map_eq, Complex.volume_closedBall]

theorem quarter_mem_frozen_ratios :
    (1/4 : ENNReal) ∈ {r : ENNReal | ∃ A B : BipartiteMatrix,
      Matrix.IsHermitian A ∧ Matrix.IsHermitian B ∧ volume (jointRange allStates A B) ≠ 0 ∧
      r = volume (jointRange separableStates A B) / volume (jointRange allStates A B)} := by
  refine ⟨witnessA, witnessB, witnessA_hermitian, witnessB_hermitian, ?_, ?_⟩
  · rw [all_jointRange_eq_unit_disk, volume_disk]
    simp [NNReal.pi_ne_zero]
  · rw [sep_jointRange_eq_half_disk, all_jointRange_eq_unit_disk, volume_disk, volume_disk]
    have hp₀ : (↑NNReal.pi : ENNReal) ≠ 0 := by exact_mod_cast NNReal.pi_ne_zero
    have hpTop : (↑NNReal.pi : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.mul_div_cancel_right hp₀ hpTop]
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2)]
    norm_num
    simp

end ZeroA9F
