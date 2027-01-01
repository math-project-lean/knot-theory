import Mathlib.Analysis.Normed.Operator.Banach

/-! A literal closed linear graph with a quantitative bound and dense
first projection is the graph of one bounded map on the entire source.
The proof obtains surjectivity from completeness and the bound; it does
not assume that a graph projection is onto. -/
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology NNReal
namespace KnotHolonomy.ContractRevision20261020.NativeGraphBoundedRealization

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem nativeClosedGraph_bounded_realization
    (G : Submodule ℝ (X × Y)) (hG : IsClosed (G : Set (X × Y)))
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ v : G, ‖v.val.2‖ ≤ B*‖v.val.1‖)
    (hdense : DenseRange (fun v : G => v.val.1)) :
    ∃ L : X →L[ℝ] Y,
      range (fun x => (x,L x)) = (G : Set (X × Y)) ∧
      ∀ x, ‖L x‖ ≤ B*‖x‖ := by
  letI : CompleteSpace G := hG.completeSpace_coe
  let p : G →L[ℝ] X := (ContinuousLinearMap.fst ℝ X Y).comp G.subtypeL
  let q : G →L[ℝ] Y := (ContinuousLinearMap.snd ℝ X Y).comp G.subtypeL
  let K : ℝ≥0 := ⟨max 1 B,le_trans zero_le_one (le_max_left _ _)⟩
  have hpbound (v : G) : ‖v‖ ≤ (K : ℝ)*‖p v‖ := by
    change max ‖v.val.1‖ ‖v.val.2‖ ≤ max 1 B*‖v.val.1‖
    apply max_le
    · simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 B) (norm_nonneg v.val.1)
    · exact (hbound v).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 B) (norm_nonneg v.val.1))
  have hpanti : AntilipschitzWith K p := p.antilipschitz_of_bound hpbound
  have hpclosed : IsClosed (range p) := hpanti.isClosed_range p.uniformContinuous
  have hpsurj : Surjective p := by
    intro x
    have hx : x ∈ closure (range p) := hdense x
    rw [hpclosed.closure_eq] at hx
    exact hx
  let e : G ≃L[ℝ] X := ContinuousLinearEquiv.ofBijective p
    (LinearMap.ker_eq_bot.mpr hpanti.injective) (LinearMap.range_eq_top.mpr hpsurj)
  have he (v : G) : e v = p v := rfl
  let L : X →L[ℝ] Y := q.comp e.symm.toContinuousLinearMap
  have hfirst (x : X) : (e.symm x).val.1 = x := by
    change p (e.symm x) = x
    rw [← he,e.apply_symm_apply]
  have hsecond (x : X) : (e.symm x).val.2 = L x := rfl
  refine ⟨L,?_,?_⟩
  · apply Set.ext
    intro v
    constructor
    · rintro ⟨x,rfl⟩
      have heq : (e.symm x).val = (x,L x) := Prod.ext (hfirst x) (hsecond x)
      change (x,L x) ∈ G
      rw [← heq]
      exact (e.symm x).property
    · intro hv
      let w : G := ⟨v,hv⟩
      refine ⟨v.1,?_⟩
      have hwe : e w = v.1 := rfl
      have hwi : e.symm v.1 = w := by rw [← hwe,e.symm_apply_apply]
      change (v.1,L v.1) = v
      apply Prod.ext
      · rfl
      · change q (e.symm v.1) = v.2
        rw [hwi]
        rfl
  · intro x
    have hh := hbound (e.symm x)
    rw [hfirst,hsecond] at hh
    exact hh

end KnotHolonomy.ContractRevision20261020.NativeGraphBoundedRealization
