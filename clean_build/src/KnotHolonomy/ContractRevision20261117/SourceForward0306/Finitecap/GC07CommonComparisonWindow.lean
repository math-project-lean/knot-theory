import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07AffineCollarGeodesic
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
/-- Glue actual connectors without assuming they already agree, or that one
lies in the other small ball. Both lie in a larger uniqueness window.
The global geometric construction must supply comparison-window containment. -/
theorem mixed_connectors_of_comparison_window {Y ι : Type*} (J : Set ι) (hne : J.Nonempty)
    (U W : ι → Set Y) (geo : (ℝ → Y) → Prop)
    (localJoin : ∀ i ∈ J, ∀ x ∈ U i, ∀ y ∈ U i, ∃ c : ℝ → Y,
      c 0 = x ∧ c 1 = y ∧ geo c ∧ MapsTo c (Icc (0:ℝ) 1) (U i))
    (compare : ∀ i ∈ J, ∀ j ∈ J, (U i ∩ U j).Nonempty → U j ⊆ W i)
    (unique : ∀ i ∈ J, ∀ a b : ℝ → Y, geo a → geo b → a 0 = b 0 → a 1 = b 1 →
      MapsTo a (Icc (0:ℝ) 1) (W i) → MapsTo b (Icc (0:ℝ) 1) (W i) → EqOn a b (Icc 0 1))
    {x y : Y} (hx : ∀ i ∈ J, x ∈ U i) (hy : ∀ i ∈ J, y ∈ U i) :
    ∃ c : ℝ → Y, c 0 = x ∧ c 1 = y ∧ geo c ∧ (∀ i ∈ J, MapsTo c (Icc (0:ℝ) 1) (U i)) ∧
      ∀ a : ℝ → Y, a 0 = x → a 1 = y → geo a → (∀ i ∈ J, MapsTo a (Icc (0:ℝ) 1) (U i)) →
      EqOn a c (Icc 0 1) := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨c,c0,c1,cg,cm⟩ := localJoin i hi x (hx i hi) y (hy i hi)
  have sw (j) (hj : j ∈ J) := compare i hi j hj ⟨x,hx i hi,hx j hj⟩
  refine ⟨c,c0,c1,cg,?_,?_⟩
  · intro j hj
    obtain ⟨d,d0,d1,dg,dm⟩ := localJoin j hj x (hx j hj) y (hy j hj)
    have eq := unique i hi c d cg dg (c0.trans d0.symm) (c1.trans d1.symm)
      (fun t ht => sw i hi (cm ht)) (fun t ht => sw j hj (dm ht))
    intro t ht
    rw [eq ht]
    exact dm ht
  · intro a a0 a1 ag am
    exact unique i hi a c ag cg (a0.trans c0.symm) (a1.trans c1.symm)
      (fun t ht => sw i hi (am i hi ht)) (fun t ht => sw i hi (cm ht))
#print axioms mixed_connectors_of_comparison_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
