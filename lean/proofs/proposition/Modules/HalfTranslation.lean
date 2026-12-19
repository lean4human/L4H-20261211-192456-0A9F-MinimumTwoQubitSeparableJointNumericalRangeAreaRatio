import Mathlib

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace ZeroA9F

abbrev Point := ℝ × ℝ
abbrev Form := Point →L[ℝ] ℝ

/-- The support value of a nonempty compact set in a linear direction. -/
noncomputable def supportValue (L : Set Point) (f : Form) : ℝ :=
  sSup (f '' L)

theorem supportValue_attained {L : Set Point} (hL : IsCompact L)
    (hLn : L.Nonempty) (f : Form) :
    ∃ y ∈ L, f y = supportValue L f :=
  (hL.image f.continuous).sSup_mem (hLn.image f)

/-- The balanced support inequalities for three test points. -/
def TripleSupportBound (K L : Set Point) : Prop :=
  ∀ (f₁ f₂ f₃ : Form), f₁ + f₂ + f₃ = 0 →
    ∀ x₁ ∈ K, ∀ x₂ ∈ K, ∀ x₃ ∈ K,
      (1 / 2 : ℝ) * (f₁ x₁ + f₂ x₂ + f₃ x₃) ≤
        supportValue L f₁ + supportValue L f₂ + supportValue L f₃

private def differenceMap : (Point × Point × Point) →L[ℝ] Point × Point :=
  let first := ContinuousLinearMap.fst ℝ Point (Point × Point)
  let rest := ContinuousLinearMap.snd ℝ Point (Point × Point)
  let second := (ContinuousLinearMap.fst ℝ Point Point).comp rest
  let third := (ContinuousLinearMap.snd ℝ Point Point).comp rest
  (first - third).prod (second - third)

@[simp] private theorem differenceMap_apply (x₁ x₂ x₃ : Point) :
    differenceMap (x₁, x₂, x₃) = (x₁ - x₃, x₂ - x₃) := rfl

private theorem exists_translate_three {K L : Set Point}
    (hLc : Convex ℝ L) (hLk : IsCompact L) (hLn : L.Nonempty)
    (htrip : TripleSupportBound K L)
    {x₁ x₂ x₃ : Point} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hx₃ : x₃ ∈ K) :
    ∃ t : Point, (t + (1 / 2 : ℝ) • x₁ ∈ L) ∧
      (t + (1 / 2 : ℝ) • x₂ ∈ L) ∧ (t + (1 / 2 : ℝ) • x₃ ∈ L) := by
  let S : Set (Point × Point) := differenceMap '' (L ×ˢ (L ×ˢ L))
  let z := (1 / 2 : ℝ) • differenceMap (x₁, x₂, x₃)
  have hSconv : Convex ℝ S := (hLc.prod (hLc.prod hLc)).linear_image differenceMap.toLinearMap
  have hScompact : IsCompact S := (hLk.prod (hLk.prod hLk)).image differenceMap.continuous
  have hz : z ∈ S := by
    by_contra h
    obtain ⟨g, b, hsep, hpoint⟩ :=
      geometric_hahn_banach_closed_point hSconv hScompact.isClosed h
    let f₁ : Form := g.comp (ContinuousLinearMap.inl ℝ Point Point)
    let f₂ : Form := g.comp (ContinuousLinearMap.inr ℝ Point Point)
    let f₃ : Form := -(f₁ + f₂)
    have hzero : f₁ + f₂ + f₃ = 0 := add_neg_cancel _
    have hsplit (u v : Point) : g (u,v) = f₁ u + f₂ v := by
      have he : ((u, v) : Point × Point) = (u, 0) + (0, v) :=
        Prod.ext (add_zero u).symm (zero_add v).symm
      conv_lhs => rw [he, map_add]
      rfl
    have hsum (u v w : Point) :
        g (differenceMap (u,v,w)) = f₁ u + f₂ v + f₃ w := by
      rw [differenceMap_apply, hsplit]
      simp only [map_sub, f₃, neg_apply, add_apply]
      abel_nf
    obtain ⟨y₁,hy₁,he₁⟩ := supportValue_attained hLk hLn f₁
    obtain ⟨y₂,hy₂,he₂⟩ := supportValue_attained hLk hLn f₂
    obtain ⟨y₃,hy₃,he₃⟩ := supportValue_attained hLk hLn f₃
    have hy : differenceMap (y₁,y₂,y₃) ∈ S :=
      ⟨(y₁,y₂,y₃), ⟨hy₁,hy₂,hy₃⟩, rfl⟩
    have hry := hsep _ hy
    rw [hsum, he₁, he₂, he₃] at hry
    have hrx : g z = (1 / 2 : ℝ) * (f₁ x₁ + f₂ x₂ + f₃ x₃) := by
      rw [show z = (1 / 2 : ℝ) • differenceMap (x₁,x₂,x₃) by rfl, map_smul, hsum]
      rfl
    rw [hrx] at hpoint
    exact (not_lt_of_ge (htrip f₁ f₂ f₃ hzero x₁ hx₁ x₂ hx₂ x₃ hx₃))
      (lt_trans hry hpoint)
  obtain ⟨⟨y₁,y₂,y₃⟩, ⟨hy₁,hy₂,hy₃⟩, he⟩ := hz
  have h₁ : y₁ - y₃ = (1 / 2 : ℝ) • (x₁ - x₃) := congrArg Prod.fst he
  have h₂ : y₂ - y₃ = (1 / 2 : ℝ) • (x₂ - x₃) := congrArg Prod.snd he
  refine ⟨y₃ - (1 / 2 : ℝ) • x₃, ?_, ?_, ?_⟩
  · have ht : y₃ - (1 / 2 : ℝ) • x₃ + (1 / 2 : ℝ) • x₁ = y₁ := by
      calc
        _ = y₃ + (1 / 2 : ℝ) • (x₁-x₃) := by rw [smul_sub]; abel
        _ = _ := by rw [← h₁]; abel
    rwa [ht]
  · have ht : y₃ - (1 / 2 : ℝ) • x₃ + (1 / 2 : ℝ) • x₂ = y₂ := by
      calc
        _ = y₃ + (1 / 2 : ℝ) • (x₂-x₃) := by rw [smul_sub]; abel
        _ = _ := by rw [← h₂]; abel
    rwa [ht]
  · simpa using hy₃

/-- If the balanced support inequalities hold, a translate of half of K
is contained in L. The conclusion allows arbitrary K, including the empty set. -/
theorem exists_translate_half_subset {K L : Set Point}
    (hLc : Convex ℝ L) (hLk : IsCompact L) (hLn : L.Nonempty)
    (htrip : TripleSupportBound K L) :
    ∃ t : Point, ∀ x ∈ K, t + (1 / 2 : ℝ) • x ∈ L := by
  classical
  let F (x : K) : Set Point := {t | t + (1 / 2 : ℝ) • (x : Point) ∈ L}
  have hF (x : K) : F x = (fun y : Point => -((1 / 2 : ℝ) • (x : Point)) + y) '' L := by
    ext t
    constructor
    · intro ht
      exact ⟨t + (1 / 2 : ℝ) • (x : Point), ht, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      change (-((1 / 2 : ℝ) • (x : Point)) + y) + (1 / 2 : ℝ) • (x : Point) ∈ L
      convert hy using 1
      abel
  have hFc (x : K) : Convex ℝ (F x) := by
    rw [hF]
    exact hLc.translate _
  have hFk (x : K) : IsCompact (F x) := by
    rw [hF]
    exact hLk.image (by fun_prop)
  have hsmall (I : Finset K) (hIc : I.card ≤ Module.finrank ℝ Point + 1) :
      (⋂ i ∈ I, F i).Nonempty := by
    rw [Module.finrank_prod, Module.finrank_self] at hIc
    by_cases hI : I.Nonempty
    · obtain ⟨i₀,hi₀⟩ := hI
      let z (j : Fin 3) : K :=
        if h : j.val < I.card then (I.equivFin.symm ⟨j.val,h⟩).val else i₀
      have hz (i : K) (hi : i ∈ I) : ∃ j : Fin 3, z j = i := by
        let q := I.equivFin ⟨i,hi⟩
        let j : Fin 3 := ⟨q.val, q.isLt.trans_le hIc⟩
        refine ⟨j, ?_⟩
        unfold z
        rw [dite_eq_left (show j.val < I.card from q.isLt)]
        exact congrArg Subtype.val (I.equivFin.symm_apply_apply ⟨i,hi⟩)
      obtain ⟨t, ht₀, ht₁, ht₂⟩ := exists_translate_three hLc hLk hLn htrip
        (z 0).property (z 1).property (z 2).property
      refine ⟨t, ?_⟩
      simp only [Set.mem_iInter]
      intro i hi
      obtain ⟨j, rfl⟩ := hz i hi
      fin_cases j
      · exact ht₀
      · exact ht₁
      · exact ht₂
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
      simp
  obtain ⟨t,ht⟩ := Convex.helly_theorem_compact' hFc hFk hsmall
  exact ⟨t, fun x hx => Set.mem_iInter.mp ht ⟨x,hx⟩⟩

/-- Translating and rescaling the plane by one half divides its area by four. -/
theorem volume_quarter_le_of_translate {K L : Set Point} {t : Point}
    (ht : ∀ x ∈ K, t + (1 / 2 : ℝ) • x ∈ L) : volume K / 4 ≤ volume L := by
  have hsubset : t +ᵥ ((1 / 2 : ℝ) • K) ⊆ L := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Set.mem_vadd_set.mp hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hz
    exact ht x hx
  have hv := measure_mono (μ := (volume : Measure Point)) hsubset
  rw [measure_vadd, Measure.addHaar_smul] at hv
  have hdim : Module.finrank ℝ Point = 2 := by simp [Module.finrank_prod]
  have hc : ENNReal.ofReal |(1 / 2 : ℝ) ^ Module.finrank ℝ Point| = (4 : ENNReal)⁻¹ := by
    rw [hdim, abs_of_nonneg (by positivity)]
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num [one_div]
  rwa [ENNReal.div_eq_inv_mul, ← hc]

theorem volume_ratio_of_triple_support {K L : Set Point}
    (hLc : Convex ℝ L) (hLk : IsCompact L) (hLn : L.Nonempty)
    (htrip : TripleSupportBound K L) (hK₀ : volume K ≠ 0) (hKtop : volume K ≠ ⊤) :
    (1 / 4 : ENNReal) ≤ volume L / volume K := by
  obtain ⟨t, ht⟩ := exists_translate_half_subset hLc hLk hLn htrip
  refine (ENNReal.le_div_iff_mul_le (Or.inl hK₀) (Or.inl hKtop)).2 ?_
  simpa only [ENNReal.div_eq_inv_mul, mul_one] using volume_quarter_le_of_translate ht

end ZeroA9F
