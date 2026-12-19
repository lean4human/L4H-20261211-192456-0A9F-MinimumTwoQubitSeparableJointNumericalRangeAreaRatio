import MagicBalance

open Matrix

namespace ZeroA9F

private theorem self_norm_smul (z : Vec) (c : ℂ) :
    bilinearNorm (c • z) = c^2 * bilinearNorm z := by
  simp only [bilinearNorm, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem bilinear_bound {z : Vec} (hz : unitVector z) : ‖bilinearNorm z‖ ≤ 1 := by
  unfold bilinearNorm dotProduct
  refine (norm_sum_le _ _).trans_eq ?_
  calc
    (∑ i, ‖z i*z i‖) = ∑ i, Complex.normSq (z i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul, ← pow_two, Complex.sq_norm]
    _ = _ := hz

private theorem unit_smul (z : Vec) (c : ℂ) (hc : Complex.normSq c = 1)
    (hz : unitVector z) : unitVector (c • z) := by
  unfold unitVector at *
  simpa only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, hc, one_mul] using hz

private theorem phase_to_nonnegative (z : Vec) (hz : unitVector z) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ unitVector (c • z) ∧
      ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ bilinearNorm (c • z) = (γ:ℂ) := by
  by_cases hzero : bilinearNorm z = 0
  · refine ⟨1, by simp, by simpa using hz, 0, le_rfl, by norm_num, ?_⟩
    simpa using hzero
  let v := bilinearNorm z
  have hv : v ≠ 0 := hzero
  let γ := ‖v‖
  have hγ : 0 < γ := norm_pos_iff.mpr hv
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (((γ:ℝ):ℂ)/v) zero_lt_two
  have hcn : Complex.normSq c = 1 := by
    have h := congrArg norm hc
    rw [pow_two, norm_mul, ← pow_two, Complex.sq_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hγ.le] at h
    simpa [γ, hv] using h
  refine ⟨c,hcn,unit_smul z c hcn hz,γ,hγ.le,bilinear_bound hz,?_⟩
  rw [self_norm_smul,hc]
  change ((γ:ℂ)/v)*v = γ
  exact div_mul_cancel₀ _ hv

private theorem real_lift_unit (w : RealVec) (hw : unitReal w) : unitVector (lift w) := by
  simpa only [unitVector, unitReal, lift, Complex.normSq_ofReal, pow_two] using hw

private theorem quadratic_sum (W : Fin 3 → Operator) (z : Vec) :
    quadratic (∑ i, W i) z = ∑ i, quadratic (W i) z := by
  simp only [quadratic, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

private theorem quadratic_smul_one_real (w : RealVec) (hw : unitReal w) (s : ℝ) :
    quadratic ((s:ℂ) • (1:Operator)) (lift w) = s := by
  have h : dotProduct (star (lift w)) (lift w) = 1 := by
    simp only [dotProduct, lift, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [show (∑ i, w i*w i)=1 by simpa only [unitReal,pow_two] using hw]
    norm_num
  simp [quadratic, Matrix.smul_mulVec, dotProduct_smul, h]

/-- Three witnesses positive on isotropic vectors have total negative
minimum expectation at most their common scalar sum. -/
theorem triple_negative_min_bound (W : Fin 3 → Operator)
    (hW : ∀ i, nonnegativeOnIsotropic (W i)) (s : ℝ)
    (hs : (∑ i, W i) = (s:ℂ) • (1:Operator))
    (z : Fin 3 → Vec) (hz : ∀ i, unitVector (z i))
    (hmin : ∀ i v, unitVector v → quadratic (W i) (z i) ≤ quadratic (W i) v) :
    -(∑ i, quadratic (W i) (z i)) ≤ s := by
  choose c hc hunit γ hγ₀ hγ₁ hγ using fun i => phase_to_nonnegative (z i) (hz i)
  let z' : Fin 3 → Vec := fun i => c i • z i
  have heq (i : Fin 3) : quadratic (W i) (z' i) = quadratic (W i) (z i) := by
    simp only [z',quadratic_smul,hc,one_mul]
  obtain ⟨w,hw,hperp⟩ := exists_common_perpendicular (fun i j => (z' i j).re)
  have hpoint (i : Fin 3) : -quadratic (W i) (z i) ≤ quadratic (W i) (lift w) := by
    by_cases hneg : quadratic (W i) (z i) < 0
    · have hγp : 0 < γ i := by
        by_contra! h
        have e : γ i = 0 := le_antisymm h (hγ₀ i)
        have hi := hW i (z' i) (by simpa only [e,Complex.ofReal_zero] using hγ i)
        rw [heq i] at hi
        linarith
      rw [← heq i]
      refine compensate_on_perpendicular (W i) (hW i) (z' i) w (γ i)
        (hγ i) hγp (hγ₁ i) hw ?_ (hperp i)
      rwa [heq i]
    · have h := hmin i (lift w) (real_lift_unit w hw)
      linarith
  rw [← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ i, quadratic (W i) (lift w) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = s := by rw [← quadratic_sum,hs,quadratic_smul_one_real w hw]

end ZeroA9F
