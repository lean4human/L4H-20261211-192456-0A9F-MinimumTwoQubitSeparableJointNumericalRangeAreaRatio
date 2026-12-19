import Mathlib

namespace AreaRatio

/-- Compactness of the convex hull follows by bounding the number of points in a
convex combination and using the compact standard simplex for each length. -/
theorem isCompact_convexHull_of_finiteDimensional {E : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let weights (m : ℕ) := {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hweights (m : ℕ) : IsCompact (weights m) := by
    have hrange : Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) => (t.weights : Fin m → ℝ))
        = weights m := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      ext w
      simp [weights]
    rw [← hrange]
    exact isCompact_range (continuous_pi fun i => Convexity.StdSimplex.continuous_weights_apply ℝ i)
  let combinations (m : ℕ) :=
    (fun p : (Fin m → ℝ) × (Fin m → E) => ∑ i, p.1 i • p.2 i) ''
      (weights m ×ˢ Set.pi Set.univ (fun _ : Fin m => s))
  have hcompact (m : ℕ) : IsCompact (combinations m) :=
    ((hweights m).prod (isCompact_univ_pi fun _ => hs)).image (by fun_prop)
  let bound := Module.finrank ℝ E + 2
  have heq : convexHull ℝ s = ⋃ m : Fin bound, combinations m := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hzind, hw, hwone, hsum⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let m := Fintype.card ι
      have hm : m < bound := by
        have h := hzind.card_le_finrank_succ
        have h' := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        dsimp only [m, bound]
        omega
      let e := Fintype.equivFin ι
      let w' : Fin m → ℝ := w ∘ e.symm
      let z' : Fin m → E := z ∘ e.symm
      have hsum' : (∑ j, w' j • z' j) = x := by
        rw [← hsum]
        exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      have hwone' : (∑ j, w' j) = 1 := by
        rw [← hwone]
        exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      refine Set.mem_iUnion.mpr ⟨⟨m, hm⟩, ⟨(w', z'), ⟨⟨fun j => (hw _).le, hwone'⟩, ?_⟩, hsum'⟩⟩
      exact Set.mem_pi.mpr (fun j _ => hz (Set.mem_range_self (e.symm j)))
    · intro hx
      obtain ⟨m, ⟨w, z⟩, ⟨hw, hz⟩, hsum⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2
        (fun i => Set.mem_pi.mp hz i (Set.mem_univ _)) hsum
  rw [heq]
  exact isCompact_iUnion fun m => hcompact m

end AreaRatio
