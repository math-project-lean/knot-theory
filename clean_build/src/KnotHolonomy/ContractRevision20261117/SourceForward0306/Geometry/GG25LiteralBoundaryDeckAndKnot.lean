import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullSphereRestriction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open GG01 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
open SourceCapFullDiskTransition SourceActualCapPositiveDeck
def originalFullBoundaryDeck (hn : 0<n) : originalFullBoundary x d n ≃ₜ originalFullBoundary x d n where
  toFun e := ⟨(capFilledPositiveDeck x d n e.val.1,e.val.2),(congrArg Subtype.val (actualFullCapPositiveDeck_projection x d n e.val.1)).trans e.property⟩
  invFun e := ⟨(actualFullCapNegativeDeck x d n e.val.1,e.val.2),(congrArg Subtype.val (actualFullCapNegativeDeck_projection x d n e.val.1)).trans e.property⟩
  left_inv e := Subtype.ext (Prod.ext (actualFullCapNegative_positive x d n e.val.1) rfl)
  right_inv e := Subtype.ext (Prod.ext (actualFullCapPositive_negative x d n e.val.1) rfl)
  continuous_toFun := (((actualFullCapPositiveDeck_continuous x d n hn).comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (((actualFullCapNegativeDeck_continuous x d n hn).comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
theorem actual_full_deck_regular (hn : 0<n) (b : ActualBoundaryCover x d n) :
    originalFullBoundaryDeck x d n hn (originalRegularGG24 x d n b).val.1=
      (originalRegularGG24 x d n (actualBoundaryPositiveDeck x d n b)).val.1 := rfl
theorem actual_full_deck_branch (hn : 0<n) (b : originalFullBoundary x d n)
    (branch : b.val.1∈range (capBranchInclusion x d n)) : originalFullBoundaryDeck x d n hn b=b := by
  obtain ⟨q,hq⟩ := branch; refine Subtype.ext (Prod.ext ?_ rfl)
  change capFilledPositiveDeck x d n b.val.1=b.val.1; rw [←hq]; rfl
theorem full_boundary_branch_is_original_knot (b : originalFullBoundary x d n) :
    b.val.1∈range (capBranchInclusion x d n) ↔ b.val.2.val∈range (ambientKnot d.representative) := by
  rw [←sourceCap_sphere_intersection x d,←capBranchedProjection_divisor_iff]
  change (capBranchedProjection x d n b.val.1).val∈sourceCapDivisor x d ↔
    b.val.2.val∈sourceCapDivisor x d ∧ b.val.2.val∈Metric.sphere _ _
  have eq : (capBranchedProjection x d n b.val.1).val=b.val.2.val := b.property
  rw [eq]; exact ⟨fun h=>⟨h,b.val.2.property⟩,And.left⟩
#print axioms full_boundary_branch_is_original_knot
#print axioms actual_full_deck_regular
#print axioms actual_full_deck_branch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
