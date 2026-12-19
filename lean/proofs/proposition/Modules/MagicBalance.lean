import Mathlib

open Matrix

namespace ZeroA9F

abbrev RealVec := Fin 4 → ℝ
abbrev Vec := Fin 4 → ℂ
abbrev Operator := Matrix (Fin 4) (Fin 4) ℂ

def lift (w : RealVec) : Vec := fun i => (w i : ℂ)

def quadratic (W : Operator) (z : Vec) : ℝ :=
  (dotProduct (star z) (W *ᵥ z)).re

def bilinearNorm (z : Vec) : ℂ := dotProduct z z

def unitVector (z : Vec) : Prop := (∑ i, Complex.normSq (z i)) = 1

def unitReal (w : RealVec) : Prop := (∑ i, w i ^ 2) = 1

def nonnegativeOnIsotropic (W : Operator) : Prop :=
  ∀ z : Vec, bilinearNorm z = 0 → 0 ≤ quadratic W z

theorem exists_common_perpendicular (r : Fin 3 → RealVec) :
    ∃ w : RealVec, unitReal w ∧ ∀ i, (∑ j, r i j * w j) = 0 := by
  let A : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of r
  let F := A.mulVecLin
  have hker : LinearMap.ker F ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (f := F) (by simp)
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let S : ℝ := ∑ j, w j ^ 2
  have hS : 0 < S := by
    obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    unfold S
    exact (sq_pos_of_ne_zero hj).trans_le (Finset.single_le_sum
      (fun x _ => sq_nonneg (w x)) (Finset.mem_univ j))
  let c := (Real.sqrt S)⁻¹
  refine ⟨c • w, ?_, ?_⟩
  · simp only [unitReal, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change c^2*S=1
    rw [show S = (Real.sqrt S)^2 from (Real.sq_sqrt hS.le).symm]
    rw [← mul_pow]
    simp [c, (Real.sqrt_pos.2 hS).ne']
  · intro i
    have hrow : (∑ j, r i j * w j) = 0 := congrFun (LinearMap.mem_ker.mp hw) i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (∑ j, r i j * (c * w j)) = c * ∑ j, r i j * w j by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring, hrow, mul_zero]

theorem quadratic_smul (W : Operator) (z : Vec) (s : ℂ) :
    quadratic W (s • z) = Complex.normSq s * quadratic W z := by
  unfold quadratic
  simp only [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hss : s * star s = (Complex.normSq s : ℂ) := by
    rw [mul_comm]
    exact Complex.normSq_eq_conj_mul_self.symm
  rw [← mul_assoc, hss]
  simp [Complex.mul_re]

private theorem quadratic_expand_real (W : Operator) (z v : Vec) (t : ℝ) :
    quadratic W (z + (t:ℂ) • v) =
      quadratic W z + t *
        ((dotProduct (star z) (W *ᵥ v)).re + (dotProduct (star v) (W *ᵥ z)).re) +
        t^2 * quadratic W v := by
  simp only [quadratic, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem real_bilinear_lift (w : RealVec) (hw : unitReal w) :
    bilinearNorm (lift w) = 1 := by
  simp only [bilinearNorm, dotProduct, lift, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [show (∑ i, w i * w i) = 1 from by simpa only [unitReal,pow_two] using hw]
  norm_num

private theorem bilinear_imag (z : Vec) (w : RealVec)
    (hperp : (∑ i, (z i).re * w i)=0) :
    dotProduct z (lift w) = (dotProduct z (lift w)).im * Complex.I := by
  apply Complex.ext
  · simpa [dotProduct,lift,Complex.re_sum,Complex.mul_re] using hperp
  · simp

private theorem bilinear_shift (z : Vec) (w : RealVec) (t k γ : ℝ)
    (hγ : bilinearNorm z = (γ : ℂ)) (hw : unitReal w)
    (hk : dotProduct z (lift w) = (k:ℂ)*Complex.I) :
    bilinearNorm (z + ((t:ℂ)*Complex.I) • lift w) = (γ-2*k*t-t^2:ℝ) := by
  simp only [bilinearNorm, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  have hw' : dotProduct (lift w) (lift w) = 1 := real_bilinear_lift w hw
  have hz' : dotProduct z z = (γ:ℂ) := hγ
  rw [dotProduct_comm (lift w) z, hk, hw', hz']
  push_cast
  linear_combination (((t:ℂ)*(k:ℂ))*2+(t:ℂ)^2) * Complex.I_mul_I

/-- Along the real hyperplane perpendicular to one real part, a negative
expectation is compensated by one real unit vector. -/
theorem compensate_on_perpendicular (W : Operator) (hW : nonnegativeOnIsotropic W)
    (z : Vec) (w : RealVec) (γ : ℝ) (hγ : bilinearNorm z = (γ:ℂ))
    (hpos : 0 < γ) (hle : γ ≤ 1) (hw : unitReal w)
    (hneg : quadratic W z < 0)
    (hperp : (∑ i, (z i).re * w i)=0) :
    -quadratic W z ≤ quadratic W (lift w) := by
  let k := (dotProduct z (lift w)).im
  have hk : dotProduct z (lift w) = (k:ℂ)*Complex.I := bilinear_imag z w hperp
  let r := Real.sqrt (k^2+γ)
  let p := -k+r
  let q := -k-r
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = k^2+γ := Real.sq_sqrt (by positivity)
  have hp : 0 < p := by
    dsimp [p]
    by_contra! h
    nlinarith
  have hq : q < 0 := by
    dsimp [q]
    by_contra! h
    nlinarith
  have hpq : p*q = -γ := by
    dsimp [p,q]
    nlinarith
  have hrootp : γ-2*k*p-p^2=0 := by
    dsimp [p]
    nlinarith
  have hrootq : γ-2*k*q-q^2=0 := by
    dsimp [q]
    nlinarith
  have hps := hW _ ((bilinear_shift z w p k γ hγ hw hk).trans (by exact_mod_cast hrootp))
  have hqs := hW _ ((bilinear_shift z w q k γ hγ hw hk).trans (by exact_mod_cast hrootq))
  have hf (t : ℝ) : quadratic W (z + ((t:ℂ)*Complex.I) • lift w) =
      quadratic W z + t *
        ((dotProduct (star z) (W *ᵥ (Complex.I • lift w))).re +
          (dotProduct (star (Complex.I • lift w)) (W *ᵥ z)).re)
        + t^2 * quadratic W (lift w) := by
    rw [← smul_smul, quadratic_expand_real, quadratic_smul, Complex.normSq_I, one_mul]
  rw [hf] at hps hqs
  let E := quadratic W z
  let D := quadratic W (lift w)
  let X := (dotProduct (star z) (W *ᵥ (Complex.I • lift w))).re +
      (dotProduct (star (Complex.I • lift w)) (W *ᵥ z)).re
  change 0 ≤ E + p*X + p^2*D at hps
  change 0 ≤ E + q*X + q^2*D at hqs
  have heq : (-q)*(E+p*X+p^2*D)+p*(E+q*X+q^2*D) = (p-q)*(E+γ*D) := by
    linear_combination -(p-q)*D*hpq
  have hsum : 0 ≤ E+γ*D := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (hq.trans hp))
    rw [← heq]
    exact add_nonneg (mul_nonneg (neg_nonneg.mpr hq.le) hps) (mul_nonneg hp.le hqs)
  change -E ≤ D
  have hD : 0 ≤ D := by
    by_contra! h
    have hprod := mul_neg_of_pos_of_neg hpos h
    change E < 0 at hneg
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) hD]

end ZeroA9F
