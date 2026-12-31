import KnotHolonomy.Dots.Development.FlatCorrespondence.PathRepresentation
import Mathlib.Topology.Homotopy.Lifting

/-!
# A fixed actual covering-monodromy point gives a global section

This is a genuine native covering-space theorem. The fixed-point hypothesis is
an ordinary intermediate statement to be derived from the primitive-torsor
cocycle; it does not assume a global section or global exactness.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology Function
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- The already explicit global reference paths prove the ordinary path-connectedness
instance when a native covering theorem requests it. No new geometric hypothesis is added. -/
theorem pathConnectedSpace_of_referencePaths (b : X)
    (p : (x : X) → Path.Homotopic.Quotient b x) : PathConnectedSpace X where
  nonempty := ⟨b⟩
  joined x y := ⟨(p x).out.symm.trans (p y).out⟩

/-- A loop whose actual covering monodromy fixes e lifts to an actual based loop. -/
theorem loop_mem_covering_map_range_of_fixed {f : E → X} (hf : IsCoveringMap f)
    {b : X} (e : f ⁻¹' {b}) (γ : FundamentalGroup X b)
    (hγ : hf.monodromy γ e = e) :
    γ ∈ (FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ e.property).range := by
  let lift : FundamentalGroup E e.val :=
    (hf.liftPathQuotient γ e).cast rfl (congrArg Subtype.val hγ).symm
  refine ⟨lift, ?_⟩
  simp only [lift, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast,
    hf.map_liftPathQuotient, Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Native covering lifting criterion constructs a unique global continuous section
through an actual point fixed by every actual based loop. -/
theorem existsUnique_coveringSection_of_fixed_monodromy [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : E → X} (hf : IsCoveringMap f)
    {b : X} (e : f ⁻¹' {b}) (hfixed : ∀ γ : FundamentalGroup X b, hf.monodromy γ e = e) :
    ∃! sectionMap : C(X, E), sectionMap b = e.val ∧ f ∘ sectionMap = id := by
  apply hf.existsUnique_continuousMap_lifts_of_range_le
    (f := ContinuousMap.id X) (a₀ := b) (e₀ := e.val) e.property
  intro γ _
  exact loop_mem_covering_map_range_of_fixed hf e γ (hfixed γ)

/-- Version consuming the actual explicit reference path family already used by
our representation bundle, rather than postulating a separate connectivity certificate. -/
theorem existsUnique_coveringSection_of_referencePaths [LocallyPathConnectedSpace X]
    {f : E → X} (hf : IsCoveringMap f) (b : X)
    (p : (x : X) → Path.Homotopic.Quotient b x) (e : f ⁻¹' {b})
    (hfixed : ∀ γ : FundamentalGroup X b, hf.monodromy γ e = e) :
    ∃! sectionMap : C(X, E), sectionMap b = e.val ∧ f ∘ sectionMap = id := by
  letI := pathConnectedSpace_of_referencePaths b p
  exact existsUnique_coveringSection_of_fixed_monodromy hf e hfixed

end KnotHolonomy.Dots.Development.FlatCorrespondence
