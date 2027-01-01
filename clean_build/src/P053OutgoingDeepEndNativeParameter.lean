import P053OutgoingDeepEndFrames
import P053EquivInputReadback

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open Geometry.GG20 Geometry.GG22 Geometry.GG24 Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open Geometry.GG41Original Geometry.GG41Product P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints P053OriginalDeepEnd
open KnotHolonomy.ContractRevision20261125.P003 BoundaryEndColour BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth

theorem canonicalFrame_coordinates (e : ActualPulledEndCover x d S)
    (v : InitialFibre x d S hS hAb anchor) :
    (actualOriginalFrame S.bundle (P026OutgoingGlobal.point x d S e)).symm
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e v) =
      P026OutgoingGlobal.isometry x d S hS hAb anchor e
        ((initialFrame S hS hAb anchor).symm v) :=
  (congrArg (fun a => (actualOriginalFrame S.bundle (P026OutgoingGlobal.point x d S e)).symm
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e a))
    ((initialFrame S hS hAb anchor).apply_symm_apply v)).symm.trans
      (physicalFrame_global_coordinates x d n S anchor hS hAb e
        ((initialFrame S hS hAb anchor).symm v))

#print axioms canonicalFrame_coordinates

theorem outgoingFibre_global_coordinates
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (v : InitialFibre x d S hS hAb anchor) :
    (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)).symm
      (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2 v) =
      globalFrame x d n S hn anchor w hS hAb p
        ((initialFrame S hS hAb anchor).symm v) :=
  ((globalFrame_apply x d n S hn anchor w hS hAb p
    ((initialFrame S hS hAb anchor).symm v)).trans
      (congrArg (fun a => (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)).symm
        (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2 a))
        ((initialFrame S hS hAb anchor).apply_symm_apply v))).symm

#print axioms outgoingFibre_global_coordinates

theorem outgoingFibre_canonical_coordinates
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (v : InitialFibre x d S hS hAb anchor) :
    (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)).symm
      (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2 v) =
    (actualOriginalFrame S.bundle (P026OutgoingGlobal.point x d S
      (outgoingCover x d n S hn anchor w p))).symm
      (actualCanonicalPhysicalFrame x d S hS hAb anchor
        (outgoingCover x d n S hn anchor w p) v) :=
  (outgoingFibre_global_coordinates x d n S hn anchor w hS hAb p v).trans
    ((congrArg (fun J : AdjointModel ≃ₗᵢ[ℝ] AdjointModel =>
      J ((initialFrame S hS hAb anchor).symm v))
      (globalFrame_eq_original x d n S hn anchor w hS hAb p)).trans
        (canonicalFrame_coordinates x d n S anchor hS hAb
          (outgoingCover x d n S hn anchor w p) v).symm)

#print axioms outgoingFibre_canonical_coordinates

/-- The actual values are heterogeneous-equal at the proved identical
physical point. No cast of the entire isometry structure is needed. -/
theorem outgoingFibre_canonical_heq
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (v : InitialFibre x d S hS hAb anchor) :
    HEq (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2 v)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor
        (outgoingCover x d n S hn anchor w p) v) :=
  _root_.P053.EquivInputReadback.value_heq_of_coordinates
    (fun p => (actualOriginalFrame S.bundle p).toEquiv)
    (outgoingCover_point x d n S hn anchor w p).symm _ _
    (outgoingFibre_canonical_coordinates x d n S hn anchor w hS hAb p v)

#print axioms outgoingFibre_canonical_heq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
end
/- Original source: P053OutgoingDeepEndNativeParallel.lean. Public names and proof bodies preserved. -/
#check "P053OutgoingDeepEndNativeParallel_IMPORTS_READY"

/-! Actual native-coordinate columns of the already defined outgoing deep
fibre. The only posting equality identifies the same physical base point.
The smoothness and full four-direction connection equation are obtained
by actual GG24 parameter-frame calls with the original D20 supplier. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapComplement
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open Geometry.GG13CoverNative Geometry.GG17 Geometry.GG20 Geometry.GG22 Geometry.GG24
open Geometry.GG13 Geometry.GG14 Geometry.GG16
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037OriginalProduct P037OriginalFlat P037SameWitness P053OriginalDeepEnd

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S)

private theorem canonicalFrame_congr
    (e f : ActualPulledEndCover x d S) (he : e = f)
    (v : InitialFibre x d S hS hAb anchor) :
    HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor e v)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor f v) := by
  cases he
  rfl

#check "P053OutgoingDeepEndNativeParallel_NATIVE_PARAMETER_BEGIN"

include pos in
theorem native_parameter_frame
    (c : Completion.Surface d.disk)
    (γ : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hoff : ∀ y, γ y ∈ OffAxisSource n (S.atlas.charts c).chart)
    (p : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (hpoint : ∀ y, actualNativeParameterPoint S c γ hoff y = outgoingSourcePoint x d n S (p y)) :
    ∃ J : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel,
      (∀ v y, HEq (((S.atlas.charts c).fiberIsometry ⟨γ y,hoff y⟩).symm (J y v))
        (outgoingFibre x d n S hn anchor w hS hAb (p y).1 (p y).2 v)) ∧
      (∀ z, ContinuousAt p z → ContDiffAt ℝ ∞ γ z →
        ContDiffAt ℝ ∞ (fun y => (J y).toContinuousLinearEquiv.toContinuousLinearMap) z) ∧
      (∀ v z, ContinuousAt p z → ContDiffAt ℝ ∞ γ z → 1 < (p z).2.val →
        ∀ b : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4,
        fderiv ℝ (fun y => J y v) z b + actualReferenceCoverCoefficients S hS c (γ z)
          (fderiv ℝ γ z b) (J z v) = 0) := by
  let Lift := fun y => outgoingCover x d n S hn anchor w (p y)
  have pt (y) : actualNativeParameterPoint S c γ hoff y = (Lift y).val.2.val :=
    (hpoint y).trans (outgoingCover_point x d n S hn anchor w (p y)).symm
  have hend (y) : (actualNativeParameterPoint S c γ hoff y).val ∈
      actualEndOpen S.completion true := by
    rw [pt y]
    exact (Lift y).val.2.property
  let L := fun y => (Lift y).val.1
  have endeq (y) : (⟨actualNativeParameterPoint S c γ hoff y,hend y⟩) = (Lift y).val.2 :=
    Subtype.ext (pt y)
  have hproj (y) : actualBoundaryCoverProjection x d n (L y) =
      actualPhysicalEndProjection S.completion true
        ⟨actualNativeParameterPoint S c γ hoff y,hend y⟩ := by
    rw [endeq y]
    exact (Lift y).property
  have lifteq (y) : actualNativeParameterLift x d S c γ hoff hend L hproj y = Lift y := by
    apply Subtype.ext
    exact Prod.ext rfl (endeq y)
  let J := fun y => (actualCanonicalPhysicalFrame x d S hS hAb anchor
    (actualNativeParameterLift x d S c γ hoff hend L hproj y)).trans
      ((S.atlas.charts c).fiberIsometry ⟨γ y,hoff y⟩)
  refine ⟨J,?_,?_,?_⟩
  · intro v y
    change HEq (((S.atlas.charts c).fiberIsometry ⟨γ y,hoff y⟩).symm
      (((S.atlas.charts c).fiberIsometry ⟨γ y,hoff y⟩)
        (actualCanonicalPhysicalFrame x d S hS hAb anchor
          (actualNativeParameterLift x d S c γ hoff hend L hproj y) v))) _
    rw [LinearIsometryEquiv.symm_apply_apply]
    have hc := canonicalFrame_congr x d n S anchor hS hAb
      (actualNativeParameterLift x d S c γ hoff hend L hproj y) (Lift y) (lifteq y) v
    exact hc.trans
      (outgoingFibre_canonical_heq x d n S hn anchor w hS hAb (p y) v).symm
  · intro z hp hγ
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro v
    have hLift : ContinuousAt Lift z :=
      (outgoingCover_continuous x d n S hn anchor w).continuousAt.comp hp
    have hL : ContinuousAt L z :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.comp hLift
    have hs := actualNativeFrameParameter_local_smoothAt x d S hS hAb pos anchor
      (P026OriginalContext.originalD20 x d n S anchor) c γ hoff hend L hproj v z hL hγ
    exact hs.contDiffWithinAt
  · intro v z hp hγ ht b
    have hLift : ContinuousAt Lift z :=
      (outgoingCover_continuous x d n S hn anchor w).continuousAt.comp hp
    have hL : ContinuousAt L z :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.comp hLift
    have ht' : 1 < actualAttachedTime d.disk (actualNativeParameterPoint S c γ hoff z).val := by
      rw [hpoint z, outgoingSourcePoint_time]
      exact ht
    have hd := actualNativeFrameParameter_fderiv x d S hS hAb pos anchor
      (P026OriginalContext.originalD20 x d n S anchor) c γ hoff hend L hproj v z b hL hγ ht'
    exact eq_neg_iff_add_eq_zero.mp hd

#print axioms native_parameter_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd

end -- original top-level noncomputable section
