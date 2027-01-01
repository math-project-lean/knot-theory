import PD071056DualMiddle
import PD071056OppositeBiprodV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

/-- The comparison from the full intersection support followed by the actual
first cohomology arrow is the positive diagonal, with no independent sign choice. -/
theorem dualSupportMiddle_first {Y : Type} [TopologicalSpace Y] (K L : Set Y) (q : ℕ) :
    supportIntersectionComparison K L q ≫ HomologicalComplex.homologyMap (dualSupportRow K L).f q ≫
      (dualSupportMiddleIso K L q).hom =
      biprod.lift (supportCohomologyMap coeff q (show K ∩ L ⊆ K from inter_subset_left))
        (supportCohomologyMap coeff q (show K ∩ L ⊆ L from inter_subset_right)) := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor (α:=ℕ) ℚ coeff ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) q
  change F.map (PD05.ambientSmallToFull K L).op ≫ F.map (PD05.smallSupportF K L).op ≫
    (oppositeBiprodIso F (PD05.supportChains K) (PD05.supportChains L)).hom = _
  rw [← Category.assoc, ← F.map_comp]
  have e := congrArg (fun f => f.op) (PD05.ambientSmallSupportF_full K L)
  change (PD05.ambientSmallToFull K L).op ≫ (PD05.smallSupportF K L).op =
    (PD05.nativeChainF K L).op at e
  rw [e]
  unfold PD05.nativeChainF
  rw [oppositeBiprod_desc]
  rfl

/-- The cohomological difference has the original chain row's minus sign. -/
theorem dualSupportMiddle_second {Y : Type} [TopologicalSpace Y] (K L : Set Y) (q : ℕ) :
    (dualSupportMiddleIso K L q).inv ≫ HomologicalComplex.homologyMap (dualSupportRow K L).g q =
      biprod.desc (supportCohomologyMap coeff q (show K ⊆ K ∪ L from subset_union_left))
        (-(supportCohomologyMap coeff q (show L ⊆ K ∪ L from subset_union_right))) := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor (α:=ℕ) ℚ coeff ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) q
  change (oppositeBiprodIso F (PD05.supportChains K) (PD05.supportChains L)).inv ≫
    F.map (PD05.nativeChainT K L).op = _
  unfold PD05.nativeChainT
  rw [oppositeBiprod_lift]
  change biprod.desc (F.map (PD05.supportRestrictChain (show K ⊆ K ∪ L from subset_union_left)).op)
      (F.map (-PD05.supportRestrictChain (show L ⊆ K ∪ L from subset_union_right)).op) =
    biprod.desc (F.map (PD05.supportRestrictChain (show K ⊆ K ∪ L from subset_union_left)).op)
      (-(F.map (PD05.supportRestrictChain (show L ⊆ K ∪ L from subset_union_right)).op))
  congr 1
  exact F.map_neg
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
