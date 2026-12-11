import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  let LocalMatrix := Matrix (Fin 2) (Fin 2) ℂ
  let BipartiteMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  let localDensity : LocalMatrix → Prop :=
    fun ρ => Matrix.PosSemidef ρ ∧ Matrix.trace ρ = 1
  let allStates : Set BipartiteMatrix :=
    {ρ | Matrix.PosSemidef ρ ∧ Matrix.trace ρ = 1}
  let separableStates : Set BipartiteMatrix :=
    {ρ | ρ ∈ allStates ∧
      ∃ (m : ℕ) (p : Fin m → ℝ) (σ τ : Fin m → LocalMatrix),
        (∀ j : Fin m, 0 ≤ p j ∧ localDensity (σ j) ∧ localDensity (τ j)) ∧
        (∑ j : Fin m, p j) = 1 ∧
        ∀ i k : Fin 2 × Fin 2,
          ρ i k = ∑ j : Fin m, (p j : ℂ) * σ j i.1 k.1 * τ j i.2 k.2}
  let jointRange : Set BipartiteMatrix → BipartiteMatrix → BipartiteMatrix → Set (ℝ × ℝ) :=
    fun states A B =>
      Set.image
        (fun ρ : BipartiteMatrix =>
          (Complex.re (Matrix.trace (ρ * A)), Complex.re (Matrix.trace (ρ * B)))) states
  let area : Set (ℝ × ℝ) → ENNReal := fun points => MeasureTheory.volume points
  IsLeast {r : ENNReal | ∃ A B : BipartiteMatrix,
    Matrix.IsHermitian A ∧ Matrix.IsHermitian B ∧
    area (jointRange allStates A B) ≠ 0 ∧
    r = area (jointRange separableStates A B) / area (jointRange allStates A B)} (1 / 4)
