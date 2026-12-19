import Mathlib

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace ZeroA9FMagic

abbrev LocalMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev Pair := Fin 2 × Fin 2
abbrev BipartiteMatrix := Matrix Pair Pair ℂ
abbrev Coordinates := Fin 4 → ℂ

/-- The unnormalized magic-coordinate matrix, with row and column the two
local qubit indices. -/
def Q (z : Coordinates) : LocalMatrix :=
  !![z 0 + Complex.I * z 3, z 2 + Complex.I * z 1;
    -z 2 + Complex.I * z 1, z 0 - Complex.I * z 3]

def qform (z : Coordinates) : ℂ := ∑ i, z i ^ 2

noncomputable def magicScale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

noncomputable def magicMatrix (z : Coordinates) : LocalMatrix := magicScale • Q z

noncomputable def magicVec (z : Coordinates) : Pair → ℂ :=
  fun ij => magicMatrix z ij.1 ij.2

def sqNorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)

def tensorVec (a b : Fin 2 → ℂ) : Pair → ℂ := fun ij => a ij.1 * b ij.2

def dyad {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

theorem det_Q (z : Coordinates) : (Q z).det = qform z := by
  rw [Matrix.det_fin_two]
  change (z 0 + Complex.I * z 3) * (z 0 - Complex.I * z 3) -
    (z 2 + Complex.I * z 1) * (-z 2 + Complex.I * z 1) = _
  rw [qform, Fin.sum_univ_four]
  calc
    _ = z 0 ^ 2 + z 2 ^ 2 - Complex.I ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem magicScale_sq : magicScale ^ 2 = 1 / 2 := by
  unfold magicScale
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem det_magicMatrix (z : Coordinates) : (magicMatrix z).det = qform z / 2 := by
  rw [magicMatrix, Matrix.det_smul, Fintype.card_fin, magicScale_sq, det_Q]
  ring

/-- Exact two-by-two rank-one factorization, including the zero matrix. -/
theorem det_zero_iff_product (A : LocalMatrix) :
    A.det = 0 ↔ ∃ a b : Fin 2 → ℂ, ∀ i j, A i j = a i * b j := by
  constructor
  · intro h
    by_cases hz : A = 0
    · exact ⟨0, 0, by simp [hz]⟩
    · have hex : ∃ i j, A i j ≠ 0 := by
        by_contra! hn
        exact hz (Matrix.ext hn)
      obtain ⟨i, j, hij⟩ := hex
      refine ⟨fun k => A k j, fun l => A i l / A i j, ?_⟩
      intro k l
      change A k l = A k j * (A i l / A i j)
      rw [← mul_div_assoc]
      apply (eq_div_iff hij).mpr
      rw [Matrix.det_fin_two] at h
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> try (ring_nf; done)
      all_goals
        first
        | change A 1 1 * A 0 0 = A 1 0 * A 0 1
          linear_combination h
        | change A 1 0 * A 0 1 = A 1 1 * A 0 0
          linear_combination -h
        | change A 0 1 * A 1 0 = A 0 0 * A 1 1
          linear_combination -h
        | change A 0 0 * A 1 1 = A 0 1 * A 1 0
          linear_combination h
  · rintro ⟨a, b, h⟩
    rw [Matrix.det_fin_two, h, h, h, h]
    ring

theorem magicVec_product_iff (z : Coordinates) :
    (∃ a b : Fin 2 → ℂ, magicVec z = tensorVec a b) ↔ qform z = 0 := by
  rw [← show (magicMatrix z).det = 0 ↔ qform z = 0 by
    rw [det_magicMatrix, div_eq_zero_iff]
    norm_num]
  rw [det_zero_iff_product]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,fun i j => congrFun h (i,j)⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,funext fun ij => h ij.1 ij.2⟩

theorem dyad_apply {ι : Type*} (v : ι → ℂ) (i j : ι) :
    dyad v i j = v i * star (v j) := rfl

theorem dyad_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (dyad v).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v

theorem dyad_trace {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (dyad v).trace = (sqNorm v : ℂ) := by
  unfold dyad sqNorm
  rw [Matrix.trace_vecMulVec]
  simp [dotProduct, Complex.mul_conj]

theorem sqNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem sqNorm_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    sqNorm (c • v) = Complex.normSq c * sqNorm v := by
  simp [sqNorm, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

theorem magicScale_normSq : Complex.normSq magicScale = 1 / 2 := by
  unfold magicScale
  rw [map_inv₀, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem magicVec_sqNorm (z : Coordinates) : sqNorm (magicVec z) = sqNorm z := by
  change sqNorm (magicScale • (fun ij : Pair => Q z ij.1 ij.2)) = _
  rw [sqNorm_smul, magicScale_normSq]
  simp [sqNorm, Q, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

theorem dyad_tensorVec (a b : Fin 2 → ℂ) :
    dyad (tensorVec a b) = dyad a ⊗ₖ dyad b := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [dyad_apply, tensorVec, Matrix.kroneckerMap_apply, star_mul]
  ring

theorem sqNorm_tensorVec (a b : Fin 2 → ℂ) :
    sqNorm (tensorVec a b) = sqNorm a * sqNorm b := by
  simp [sqNorm, tensorVec, Fintype.sum_prod_type, map_mul]
  ring

theorem unit_product_dyad (a b : Fin 2 → ℂ)
    (h : sqNorm (tensorVec a b) = 1) :
    ∃ σ τ : LocalMatrix, σ.PosSemidef ∧ σ.trace = 1 ∧
      τ.PosSemidef ∧ τ.trace = 1 ∧ dyad (tensorVec a b) = σ ⊗ₖ τ := by
  rw [sqNorm_tensorVec] at h
  have ha : sqNorm a ≠ 0 := by intro hz; rw [hz, zero_mul] at h; exact zero_ne_one h
  have hb : sqNorm b ≠ 0 := by intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
  let σ := ((sqNorm a : ℂ)⁻¹) • dyad a
  let τ := ((sqNorm b : ℂ)⁻¹) • dyad b
  refine ⟨σ, τ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (dyad_posSemidef a).smul (by
      rw [← Complex.ofReal_inv]; exact_mod_cast inv_nonneg.mpr (sqNorm_nonneg a))
  · rw [show σ = ((sqNorm a : ℂ)⁻¹) • dyad a from rfl, Matrix.trace_smul, dyad_trace,
      smul_eq_mul, inv_mul_cancel₀ (by exact_mod_cast ha)]
  · exact (dyad_posSemidef b).smul (by
      rw [← Complex.ofReal_inv]; exact_mod_cast inv_nonneg.mpr (sqNorm_nonneg b))
  · rw [show τ = ((sqNorm b : ℂ)⁻¹) • dyad b from rfl, Matrix.trace_smul, dyad_trace,
      smul_eq_mul, inv_mul_cancel₀ (by exact_mod_cast hb)]
  · rw [dyad_tensorVec]
    ext ⟨i,j⟩ ⟨k,l⟩
    have hc : (sqNorm a : ℂ)⁻¹ * (sqNorm b : ℂ)⁻¹ = 1 := by
      rw [mul_comm, ← _root_.mul_inv_rev, ← Complex.ofReal_mul, h]
      norm_num
    simp only [σ, τ, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      _ = 1 * (dyad a i k * dyad b j l) := by ring
      _ = _ := by rw [← hc]; ring

theorem isotropic_unit_dyad (z : Coordinates) (hq : qform z = 0)
    (hn : sqNorm z = 1) :
    ∃ σ τ : LocalMatrix, σ.PosSemidef ∧ σ.trace = 1 ∧
      τ.PosSemidef ∧ τ.trace = 1 ∧ dyad (magicVec z) = σ ⊗ₖ τ := by
  obtain ⟨a,b,h⟩ := (magicVec_product_iff z).mpr hq
  have hn' : sqNorm (tensorVec a b) = 1 := by rw [← h, magicVec_sqNorm, hn]
  rw [h]
  exact unit_product_dyad a b hn'

/-- The normalized magic frame, with physical pair rows and coordinate columns. -/
noncomputable def E : Matrix Pair (Fin 4) ℂ :=
  Matrix.of fun ij k => magicVec (Pi.single k 1) ij

theorem E_mulVec (z : Coordinates) : E *ᵥ z = magicVec z := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [E, magicVec, magicMatrix, Q, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Pi.single_apply] <;> ring

theorem magicScale_star : star magicScale = magicScale := by
  simp [magicScale]

theorem E_adjoint_mul : Eᴴ * E = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, magicVec, magicMatrix, Q, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.single_apply, magicScale_star, Matrix.one_apply]
  all_goals ring_nf
  all_goals norm_num [magicScale_sq, Complex.I_sq]

theorem E_mul_adjoint : E * Eᴴ = (1 : BipartiteMatrix) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [E, magicVec, magicMatrix, Q, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four, Pi.single_apply,
      magicScale_star, Matrix.one_apply]
  all_goals ring_nf
  all_goals norm_num [magicScale_sq, Complex.I_sq]

theorem E_dyad (z : Coordinates) :
    E * dyad z * Eᴴ = dyad (magicVec z) := by
  rw [dyad, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    E_mulVec]
  rfl

/-- The expectation of a dyad is its scalar quadratic form. -/
theorem trace_dyad_mul {ι : Type*} [Fintype ι] (v : ι → ℂ) (W : Matrix ι ι ℂ) :
    (dyad v * W).trace = dotProduct (star v) (W *ᵥ v) := by
  rw [dyad, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    ← Matrix.dotProduct_mulVec]

/-- Transport a physical observable to magic coordinates. This left-hand side
is definitionally the quadratic form from MagicBalance. -/
theorem E_quadratic_trace (W : BipartiteMatrix) (z : Coordinates) :
    (dotProduct (star z) ((Eᴴ * W * E) *ᵥ z)).re =
      (dyad (magicVec z) * W).trace.re := by
  rw [← trace_dyad_mul, ← E_dyad]
  congr 1
  calc
    _ = (((dyad z * Eᴴ) * W) * E).trace := by simp only [Matrix.mul_assoc]
    _ = (E * ((dyad z * Eᴴ) * W)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

end ZeroA9FMagic
