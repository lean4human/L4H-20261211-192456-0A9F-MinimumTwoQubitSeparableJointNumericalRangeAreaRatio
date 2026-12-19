import BalanceTriple
import HalfTranslation
import SeparableRange
import PureMin
import MagicDyad

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal Kronecker
open AreaRatio

namespace ZeroA9F

private noncomputable def observable (A B : AreaRatio.BipartiteMatrix) (f : Form) :
    AreaRatio.BipartiteMatrix :=
  (f (1, 0) : ℂ) • A + (f (0, 1) : ℂ) • B

private theorem observable_hermitian {A B : AreaRatio.BipartiteMatrix}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : Form) :
    (observable A B f).IsHermitian := by
  have h (t : ℝ) (M : AreaRatio.BipartiteMatrix) (hM : M.IsHermitian) :
      ((t : ℂ) • M).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq]
  exact (h _ _ hA).add (h _ _ hB)

private theorem form_coordinates (f : Form) (x : Point) :
    f x = x.1 * f (1, 0) + x.2 * f (0, 1) := by
  have hx : x.1 • ((1, 0) : Point) + x.2 • ((0, 1) : Point) = x := by
    ext <;> simp
  rw [← hx, map_add, map_smul, map_smul]
  simp

private theorem trace_observable (A B ρ : AreaRatio.BipartiteMatrix) (f : Form) :
    (ρ * observable A B f).trace.re = f (expectationPair A B ρ) := by
  rw [form_coordinates]
  simp [observable, expectationPair, Matrix.mul_add, Complex.mul_re,
    add_comm, mul_comm]

private noncomputable def physicalWitness (A B : AreaRatio.BipartiteMatrix) (f : Form) :
    AreaRatio.BipartiteMatrix :=
  (supportValue (jointRange separableStates A B) f : ℂ) • 1 - observable A B f

private noncomputable def magicWitness (A B : AreaRatio.BipartiteMatrix) (f : Form) :
    Operator :=
  ZeroA9FMagic.Eᴴ * physicalWitness A B f * ZeroA9FMagic.E

private theorem magicWitness_hermitian {A B : AreaRatio.BipartiteMatrix}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : Form) :
    (magicWitness A B f).IsHermitian := by
  have hp : (physicalWitness A B f).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ (observable_hermitian hA hB f)
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  simp [magicWitness, Matrix.IsHermitian, Matrix.conjTranspose_mul, hp.eq, Matrix.mul_assoc]

private theorem trace_witness (A B ρ : AreaRatio.BipartiteMatrix) (f : Form)
    (hρ : ρ.trace = 1) :
    (ρ * physicalWitness A B f).trace.re =
      supportValue (jointRange separableStates A B) f - f (expectationPair A B ρ) := by
  rw [physicalWitness, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, trace_observable]
  simp [hρ]

private theorem pullback_trace (ρ W : AreaRatio.BipartiteMatrix) :
    (((ZeroA9FMagic.Eᴴ * ρ * ZeroA9FMagic.E) *
      (ZeroA9FMagic.Eᴴ * W * ZeroA9FMagic.E)).trace) = (ρ * W).trace := by
  set E := ZeroA9FMagic.E
  calc
    _ = (Eᴴ * (ρ * (E * Eᴴ) * W) * E).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * W).trace := by
      rw [show E * Eᴴ = 1 from ZeroA9FMagic.E_mul_adjoint, Matrix.mul_one,
        Matrix.trace_mul_comm (Eᴴ * (ρ * W)) E, ← Matrix.mul_assoc,
        show E * Eᴴ = 1 from ZeroA9FMagic.E_mul_adjoint, Matrix.one_mul]

private theorem pullback_density {ρ : AreaRatio.BipartiteMatrix} (hρ : ρ ∈ allStates) :
    (ZeroA9FMagic.Eᴴ * ρ * ZeroA9FMagic.E).PosSemidef ∧
      (ZeroA9FMagic.Eᴴ * ρ * ZeroA9FMagic.E).trace = 1 := by
  refine ⟨hρ.1.conjTranspose_mul_mul_same _, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ZeroA9FMagic.E_mul_adjoint, Matrix.one_mul]
  exact hρ.2

private theorem magicWitness_on_isotropic_unit (A B : AreaRatio.BipartiteMatrix)
    (f : Form) (z : Vec) (hz : unitVector z) (hz₀ : bilinearNorm z = 0) :
    0 ≤ quadratic (magicWitness A B f) z := by
  have hz' : ZeroA9FMagic.qform z = 0 := by
    simpa [bilinearNorm, ZeroA9FMagic.qform, pow_two, dotProduct] using hz₀
  obtain ⟨σ, τ, hσ, hσtrace, hτ, hτtrace, hproduct⟩ := ZeroA9FMagic.isotropic_unit_dyad z hz' hz
  have hprod : σ ⊗ₖ τ ∈ productStates := ⟨(σ, τ), ⟨⟨hσ, hσtrace⟩, ⟨hτ, hτtrace⟩⟩, rfl⟩
  have hsep : σ ⊗ₖ τ ∈ separableStates := by
    rw [separableStates_eq_convexHull]
    exact subset_convexHull ℝ _ hprod
  have hbdd := ((jointRange_isCompact separableStates_isCompact A B).image f.continuous).bddAbove
  have hb : f (expectationPair A B (σ ⊗ₖ τ)) ≤
      supportValue (jointRange separableStates A B) f :=
    le_csSup hbdd ⟨_, ⟨_, hsep, rfl⟩, rfl⟩
  have he : quadratic (magicWitness A B f) z =
      (ZeroA9FMagic.dyad (ZeroA9FMagic.magicVec z) * physicalWitness A B f).trace.re :=
    ZeroA9FMagic.E_quadratic_trace _ _
  rw [he, hproduct, trace_witness A B _ f hsep.1.2]
  exact sub_nonneg.mpr hb

private theorem magicWitness_on_isotropic (A B : AreaRatio.BipartiteMatrix) (f : Form) :
    nonnegativeOnIsotropic (magicWitness A B f) := by
  intro z hz₀
  set d : ℝ := ∑ i, Complex.normSq (z i)
  have hd : 0 ≤ d := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (z i))
  by_cases hdz : d = 0
  · have hz : z = 0 := by
      funext i
      have hi := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => Complex.normSq (z j))
        (fun j _ => Complex.normSq_nonneg (z j)) (Finset.mem_univ i)
      change Complex.normSq (z i) ≤ d at hi
      rw [hdz] at hi
      exact Complex.normSq_eq_zero.mp (le_antisymm hi (Complex.normSq_nonneg _))
    simp [hz, quadratic]
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hdz)
  let c : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
  have hcd : Complex.normSq c * d = 1 := by
    have hr := Real.sq_sqrt hd
    have hp := Real.sqrt_pos.2 hdpos
    rw [show Complex.normSq c = (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ from
      Complex.normSq_ofReal _]
    calc
      _ = (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ * (Real.sqrt d) ^ 2 := by rw [hr]
      _ = 1 := by field_simp
  have hunit : unitVector (c • z) := by
    change ZeroA9FMagic.sqNorm (c • z) = 1
    rw [ZeroA9FMagic.sqNorm_smul]
    exact hcd
  have hbilin : bilinearNorm (c • z) = 0 := by
    simp [bilinearNorm, dotProduct_smul, smul_dotProduct, show z ⬝ᵥ z = 0 from hz₀]
  have h := magicWitness_on_isotropic_unit A B f (c • z) hunit hbilin
  rw [quadratic_smul] at h
  exact nonneg_of_mul_nonneg_right h (by
    by_contra! hc
    have he : Complex.normSq c = 0 :=
      le_antisymm hc (Complex.normSq_nonneg c)
    rw [he, zero_mul] at hcd
    exact zero_ne_one hcd)

private theorem witness_sum (A B : AreaRatio.BipartiteMatrix) (f : Fin 3 → Form)
    (hf : ∑ i, f i = 0) :
    (∑ i, magicWitness A B (f i)) =
      (∑ i, (supportValue (jointRange separableStates A B) (f i) : ℝ) : ℝ) •
        (1 : Operator) := by
  have he (p : Point) : (∑ i, f i p) = 0 := by
    have h := congrArg (fun g : Form => g p) hf
    simpa using h
  have ho : (∑ i, observable A B (f i)) = 0 := by
    simp only [observable, Finset.sum_add_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum,
      he, Complex.ofReal_zero, zero_smul, add_zero]
  rw [show (∑ i, magicWitness A B (f i)) =
      ZeroA9FMagic.Eᴴ * (∑ i, physicalWitness A B (f i)) * ZeroA9FMagic.E from by
    simp only [magicWitness, Matrix.mul_sum, Matrix.sum_mul]]
  simp only [physicalWitness, Finset.sum_sub_distrib, ho, sub_zero, ← Finset.sum_smul,
    ← Complex.ofReal_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ZeroA9FMagic.E_adjoint_mul]
  rfl

private theorem support_bound (A B : AreaRatio.BipartiteMatrix) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    TripleSupportBound (jointRange allStates A B) (jointRange separableStates A B) := by
  intro f₁ f₂ f₃ hf _ hx₁ _ hx₂ _ hx₃
  obtain ⟨ρ₁, hρ₁, rfl⟩ := hx₁
  obtain ⟨ρ₂, hρ₂, rfl⟩ := hx₂
  obtain ⟨ρ₃, hρ₃, rfl⟩ := hx₃
  let f : Fin 3 → Form := ![f₁, f₂, f₃]
  let ρ : Fin 3 → AreaRatio.BipartiteMatrix := ![ρ₁, ρ₂, ρ₃]
  have hρ (i : Fin 3) : ρ i ∈ allStates := by
    fin_cases i
    · exact hρ₁
    · exact hρ₂
    · exact hρ₃
  have hsum : (∑ i, f i) = 0 := by simpa [f, Fin.sum_univ_three, add_assoc] using hf
  let W : Fin 3 → Operator := fun i => magicWitness A B (f i)
  let s : ℝ := ∑ i, supportValue (jointRange separableStates A B) (f i)
  choose z hz hmin htrace using fun i => exists_pure_minimum (W i)
    (magicWitness_hermitian hA hB (f i))
  have hsumW : (∑ i, W i) = (s : ℂ) • (1 : Operator) := by
    exact witness_sum A B f hsum
  have hneg := triple_negative_min_bound W (fun i => magicWitness_on_isotropic A B (f i))
    s hsumW z hz hmin
  have hbound (i : Fin 3) : quadratic (W i) (z i) ≤
      supportValue (jointRange separableStates A B) (f i) -
        f i (expectationPair A B (ρ i)) := by
    obtain ⟨hp, ht⟩ := pullback_density (hρ i)
    have h := htrace i _ hp ht
    change quadratic (W i) (z i) ≤
      (((ZeroA9FMagic.Eᴴ * ρ i * ZeroA9FMagic.E) *
        (ZeroA9FMagic.Eᴴ * physicalWitness A B (f i) * ZeroA9FMagic.E)).trace).re at h
    rwa [pullback_trace, trace_witness A B _ _ (hρ i).2] at h
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)
  rw [Finset.sum_sub_distrib] at hs
  change (∑ i, quadratic (W i) (z i)) ≤
    s - ∑ i, f i (expectationPair A B (ρ i)) at hs
  have ht : (1 / 2 : ℝ) * (∑ i, f i (expectationPair A B (ρ i))) ≤ s := by
    linarith only [hs, hneg]
  simpa [s, f, ρ, Fin.sum_univ_three] using ht

theorem universal_area_ratio (A B : AreaRatio.BipartiteMatrix) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (harea : volume (jointRange allStates A B) ≠ 0) :
    (1 / 4 : ENNReal) ≤ volume (jointRange separableStates A B) /
      volume (jointRange allStates A B) :=
  volume_ratio_of_triple_support (jointRange_convex separableStates_convex A B)
    (jointRange_isCompact separableStates_isCompact A B)
    (jointRange_nonempty separableStates_nonempty A B)
    (support_bound A B hA hB) harea
    (ne_of_lt (jointRange_volume_lt_top allStates_isCompact A B))

end ZeroA9F
