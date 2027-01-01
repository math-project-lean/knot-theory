import P043RotationOriginalSource
import P043RotationOriginalSourceSectionSmooth

set_option linter.unusedSectionVars false
/-! A producer of the P037 original retained SOURCE section from the
unchanged original native one-form core. The source section is an output,
with all covariance derived from the original core. It is not an extra
rotation or compatibility premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary P037OriginalSourceSections P037PairedNative
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (s : OriginalCore S 1 R)

theorem sourceSection_one (i : AllRetainedIndex x d n S) (z v : E4) :
    (sourceSection x d n S hn anchor w hS hAb pos hR R s).one i z v =
      P043RotationNoncap.ordered x d n S R s (noncapIndex x d n S i) z (fun _=>v) := by
  have hr : (sourceSection x d n S hn anchor w hS hAb pos hR R s).one i=
      one x d n S R s i :=
    sourceSectionFamily_one x d n S hn w.Q.D7.charts.beta R s
      (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
      (coefficient_noncap x d n S hn anchor w hS hAb pos hR) i
  exact (congrArg (fun F : E4→E4→L[ℝ]AdjointModel=>F z v) hr).trans
    (one_apply x d n S R s i z v)

theorem sourceSection_normal
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p) (z v : E4) :
    (sourceSection x d n S hn anchor w hS hAb pos hR R s).one
      (normalIntoAllRetained x d n S ⟨p,a⟩) z v =
    s.val (.inl p) ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z)
      (fun _=>(retained950NativeGauge (retained984Weight x d n S p a.val)).symm v) := by
  rw [sourceSection_one]
  change P043RotationNoncap.ordered x d n S R s
      (noncapIndex x d n S ⟨.inr (.inr (.inl ⟨p,a⟩)),⟨.inl ⟨p,a⟩,rfl⟩⟩) z (fun _=>v) = _
  rw [noncapIndex_mk]
  rfl

#print axioms sourceSection_one
#print axioms sourceSection_normal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
