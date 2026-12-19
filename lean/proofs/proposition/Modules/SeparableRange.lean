import CompactDensity
import FiniteConvexCompact

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

namespace AreaRatio

abbrev LocalMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev BipartiteMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def localDensity (ρ : LocalMatrix) : Prop := ρ.PosSemidef ∧ ρ.trace = 1
def allStates : Set BipartiteMatrix := {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

def separableStates : Set BipartiteMatrix :=
  {ρ | ρ ∈ allStates ∧
    ∃ (m : ℕ) (p : Fin m → ℝ) (σ τ : Fin m → LocalMatrix),
      (∀ j : Fin m, 0 ≤ p j ∧ localDensity (σ j) ∧ localDensity (τ j)) ∧
      (∑ j : Fin m, p j) = 1 ∧
      ∀ i k : Fin 2 × Fin 2, ρ i k = ∑ j : Fin m, (p j : ℂ) * σ j i.1 k.1 * τ j i.2 k.2}

def productStates : Set BipartiteMatrix :=
  (fun p : LocalMatrix × LocalMatrix => p.1 ⊗ₖ p.2) ''
    ({ρ | localDensity ρ} ×ˢ {ρ | localDensity ρ})

def expectationPair (A B : BipartiteMatrix) (ρ : BipartiteMatrix) : ℝ × ℝ :=
  ((ρ * A).trace.re, (ρ * B).trace.re)

def jointRange (states : Set BipartiteMatrix) (A B : BipartiteMatrix) : Set (ℝ × ℝ) :=
  expectationPair A B '' states

theorem productState_mem_allStates {σ τ : LocalMatrix}
    (hσ : localDensity σ) (hτ : localDensity τ) : σ ⊗ₖ τ ∈ allStates :=
  ⟨hσ.1.kronecker hτ.1, by rw [Matrix.trace_kronecker, hσ.2, hτ.2, mul_one]⟩

theorem productStates_subset_allStates : productStates ⊆ allStates := by
  rintro _ ⟨⟨σ, τ⟩, ⟨hσ, hτ⟩, rfl⟩
  exact productState_mem_allStates hσ hτ

theorem separableStates_subset_allStates : separableStates ⊆ allStates := fun _ h => h.1

theorem allStates_convex : Convex ℝ allStates := by
  intro ρ hρ σ hσ a b ha hb hab
  refine ⟨(hρ.1.smul ha).add (hσ.1.smul hb), ?_⟩
  simp only [Matrix.trace_add, Matrix.trace_smul, hρ.2, hσ.2]
  change (a : ℂ) * 1 + (b : ℂ) * 1 = 1
  rw [mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

private theorem ensemble_apply (m : ℕ) (p : Fin m → ℝ) (σ τ : Fin m → LocalMatrix)
    (i k : Fin 2 × Fin 2) :
    (∑ j : Fin m, p j • (σ j ⊗ₖ τ j)) i k =
      ∑ j : Fin m, (p j : ℂ) * σ j i.1 k.1 * τ j i.2 k.2 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Complex.real_smul, ← mul_assoc]

theorem separableStates_eq_convexHull :
    separableStates = convexHull ℝ productStates := by
  apply Set.Subset.antisymm
  · rintro ρ ⟨_, m, p, σ, τ, h, hp, hρ⟩
    apply mem_convexHull_of_exists_fintype p (fun j => σ j ⊗ₖ τ j) (fun j => (h j).1) hp
    · exact fun j => ⟨(σ j, τ j), (h j).2, rfl⟩
    · ext i k
      rw [ensemble_apply, hρ]
  · intro ρ hρ
    have hall := convexHull_min productStates_subset_allStates allStates_convex hρ
    obtain ⟨ι, _, w, z, hp, hsum, hz, hrep⟩ := mem_convexHull_iff_exists_fintype.mp hρ
    let m := Fintype.card ι
    let e := Fintype.equivFin ι
    change ∀ j, ∃ q ∈ ({σ : LocalMatrix | localDensity σ} ×ˢ {τ : LocalMatrix | localDensity τ}),
      q.1 ⊗ₖ q.2 = z j at hz
    choose factors hf heq using hz
    let p : Fin m → ℝ := fun j => w (e.symm j)
    let σ : Fin m → LocalMatrix := fun j => (factors (e.symm j)).1
    let τ : Fin m → LocalMatrix := fun j => (factors (e.symm j)).2
    refine ⟨hall, m, p, σ, τ, ?_, ?_, ?_⟩
    · exact fun j => ⟨hp _, hf _⟩
    · rw [← hsum]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    · intro i k
      rw [← ensemble_apply]
      have hfin : (∑ j, p j • (σ j ⊗ₖ τ j)) = ρ := by
        rw [← hrep]
        exact Fintype.sum_equiv e.symm _ _ (fun j => by
          change w (e.symm j) • ((factors (e.symm j)).1 ⊗ₖ (factors (e.symm j)).2) =
            w (e.symm j) • z (e.symm j)
          rw [heq])
      rw [hfin]

theorem separableStates_convex : Convex ℝ separableStates :=
  separableStates_eq_convexHull.symm ▸ convex_convexHull ℝ productStates

theorem localDensity_isCompact : IsCompact ({ρ : LocalMatrix | localDensity ρ}) :=
  Topology3586.isCompact_psd_trace_eq 1

theorem allStates_isCompact : IsCompact allStates := Topology3586.isCompact_psd_trace_eq 1

theorem productStates_isCompact : IsCompact productStates := by
  apply (localDensity_isCompact.prod localDensity_isCompact).image
  change Continuous (fun p : LocalMatrix × LocalMatrix => fun (i j : Fin 2 × Fin 2) =>
    p.1 i.1 j.1 * p.2 i.2 j.2)
  fun_prop

theorem separableStates_isCompact : IsCompact separableStates := by
  rw [separableStates_eq_convexHull]
  exact isCompact_convexHull_of_finiteDimensional productStates_isCompact

theorem productStates_nonempty : productStates.Nonempty := by
  let ρ := ((1 / 2 : ℝ) : ℂ) • (1 : LocalMatrix)
  have hcoef : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hρ : localDensity ρ := by
    refine ⟨Matrix.PosSemidef.one.smul hcoef, ?_⟩
    norm_num [ρ, Matrix.trace_smul, Matrix.trace_one]
  exact ⟨ρ ⊗ₖ ρ, (ρ, ρ), ⟨hρ, hρ⟩, rfl⟩

theorem separableStates_nonempty : separableStates.Nonempty := by
  rw [separableStates_eq_convexHull]
  exact productStates_nonempty.mono (subset_convexHull ℝ _)

def expectationPairLinear (A B : BipartiteMatrix) : BipartiteMatrix →ₗ[ℝ] ℝ × ℝ where
  toFun := expectationPair A B
  map_add' ρ σ := by
    ext <;> simp [expectationPair, add_mul, Matrix.trace_add]
  map_smul' r ρ := by
    ext <;> simp [expectationPair, Matrix.trace_smul, Complex.real_smul, Complex.mul_re]

theorem continuous_expectationPair (A B : BipartiteMatrix) : Continuous (expectationPair A B) := by
  change Continuous (fun ρ : BipartiteMatrix => ((ρ * A).trace.re, (ρ * B).trace.re))
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  fun_prop

theorem jointRange_isCompact {s : Set BipartiteMatrix} (hs : IsCompact s) (A B : BipartiteMatrix) :
    IsCompact (jointRange s A B) := hs.image (continuous_expectationPair A B)

theorem jointRange_convex {s : Set BipartiteMatrix} (hs : Convex ℝ s) (A B : BipartiteMatrix) :
    Convex ℝ (jointRange s A B) := hs.linear_image (expectationPairLinear A B)

theorem jointRange_nonempty {s : Set BipartiteMatrix} (hs : s.Nonempty) (A B : BipartiteMatrix) :
    (jointRange s A B).Nonempty := hs.image _

theorem jointRange_volume_lt_top {s : Set BipartiteMatrix} (hs : IsCompact s) (A B : BipartiteMatrix) :
    volume (jointRange s A B) < ⊤ := (jointRange_isCompact hs A B).measure_lt_top

end AreaRatio
