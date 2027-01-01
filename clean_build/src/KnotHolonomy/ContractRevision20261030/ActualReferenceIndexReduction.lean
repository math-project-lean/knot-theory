import KnotHolonomy.ContractRevision20261030.ActualRegularConditionalFredholmTransfer
import KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature

/-!
SOURCE_ONLY until the matching unchanged kernel-on receipt passes.

An exact reduction of the ORIGINAL completed index relation, including
existence of a physical representative and EVERY representative, to the
one genuine zero-background reference operator selected before all
configurations. Arbitrary carriers supplied by the original relation are
identified by its literal Realizes fields, not replaced by a new domain.

This equivalence supplies neither the first reference Fredholm theorem
nor its numerical calibration. It adds no premise to the final contract.
In particular zero is only an original Configuration here, never an
assumed nonlinear Solution.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceIndexReduction
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261030.RealHilbertCompactDifference
open KnotHolonomy.ContractRevision20261030.ActualRegularConditionalFredholmTransfer

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- The same actual reference realizes the original index relation for every
physical representative, in both directions. The first Fredholm and index
obligations remain literal on the right-hand side. -/
theorem actualRegular_completedIndexRelation_iff_reference
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (h0 : actualGraphRealizes S (fun _ => 0) D0)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (i : ℤ) :
    KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.IndexRelation S u i ↔
      D0.IsFredholm ∧ D0.index = i := by
  constructor
  · rintro ⟨⟨a, ha⟩, hall⟩
    obtain ⟨P, Q, L, hL, hFred, hindex⟩ := hall a ha
    have hP : P = actualGraphSource S :=
      SetLike.coe_injective (hL.1.trans h0.1.symm)
    have hQ : Q = actualGraphTarget S :=
      SetLike.coe_injective (hL.2.1.trans h0.2.1.symm)
    subst P
    subst Q
    have hcompact : IsCompactOperator
        (L-D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :=
      actualRegularWholeGraph_background_difference_isCompact
        S hS hphi u a ha L D0 hL h0
    exact (actualWholeGraph_index_relation_iff_of_compact_difference
      S L D0 hcompact i).mp ⟨hFred, hindex⟩
  · rintro ⟨hFred, hindex⟩
    refine ⟨⟨canonicalBackground S hS u, canonicalBackground_realizes S hS u⟩, ?_⟩
    intro a ha
    obtain ⟨C0, C1, hC0, hC1, hgraph⟩ := actualRegular_wholeGraph_realizes S hS hphi
    obtain ⟨Du, hu, hbound⟩ := hgraph u a ha
    obtain ⟨hDu, hiDu⟩ := actualRegularWholeGraph_fredholm_index_of_reference
      S hS hphi u a ha Du D0 hu h0 hFred
    exact ⟨actualGraphSource S, actualGraphTarget S, Du, hu, hDu, hiDu.trans hindex⟩

include hS hphi in
/-- Reference selection precedes every original background and every index
integer. The equivalence still includes all original representatives. -/
theorem actualRegular_exists_reference_index_reduction :
    ∃ D0 : actualGraphSource S →L[ℝ] actualGraphTarget S,
      actualGraphRealizes S (fun _ => 0) D0 ∧
      ∀ (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) (i : ℤ),
        (KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.IndexRelation S u i ↔
          D0.IsFredholm ∧ D0.index = i) := by
  obtain ⟨D0, h0, hcompact⟩ :=
    actualRegularWholeGraph_exists_reference_compact_difference S hS hphi
  exact ⟨D0, h0, fun u i =>
    actualRegular_completedIndexRelation_iff_reference S hS hphi D0 h0 u i⟩

include hS hphi in
/-- Index equality for two original backgrounds is now an exact consequence
of the original relation, not an assignment of a common expected index. -/
theorem actualRegular_completedIndexRelation_background_iff
    (u v : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) (i : ℤ) :
    KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.IndexRelation S u i ↔
      KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.IndexRelation S v i := by
  obtain ⟨D0, h0, hiff⟩ := actualRegular_exists_reference_index_reduction S hS hphi
  exact (hiff u i).trans (hiff v i).symm

#print axioms actualRegular_completedIndexRelation_iff_reference
#print axioms actualRegular_exists_reference_index_reduction
#print axioms actualRegular_completedIndexRelation_background_iff
end KnotHolonomy.ContractRevision20261030.ActualReferenceIndexReduction
end
