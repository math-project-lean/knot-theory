import P053OriginalEndFrameTransport
import P053OriginalDeepEndGeometry

import P053IncomingDeepEndReference
import P053OriginalNativeParallelExtension
import P053OriginalRegularFrameConnection

/- The original checked reference-band readbacks are imported separately to avoid repeated elaboration. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapComplement
open SourceActualTwoCapEndFrame SourceActualIncomingNativeCapGauge001 SourceActualIncomingRadialProjection001
open SourceActualTwoCapFrameConnection SourceActualTwoCapComplement
open Geometry.GG01 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre Window812 P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints
open P053OriginalDeepEnd P053OriginalEndFull
open KnotHolonomy.ContractRevision20261125.P003 BoundaryEndColour BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)


/-- The unchanged original P026 global-frame realization of the band fibre.
The exact original-fibre readback below fixes its physical value. -/
def globalFrame (p : Complement unknotRepresentative × Completion.PositiveTime) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  isometry x d S hS hAb anchor hR (referenceAttachment x d n S hn anchor w) p

theorem globalFrame_eq_original
    (p : Complement unknotRepresentative × Completion.PositiveTime) :
    globalFrame x d n S hn anchor w hS hAb hR p =
      isometry x d S hS hAb anchor hR (referenceAttachment x d n S hn anchor w) p := rfl


theorem globalFrame_apply (p : Complement unknotRepresentative × Completion.PositiveTime)
    (A : AdjointModel) :
    globalFrame x d n S hn anchor w hS hAb hR p A =
      (actualOriginalFrame S.bundle (incomingSourcePoint x d n S p)).symm
        (incomingFibre x d n S hn anchor w hS hAb hR p.1 p.2
          (initialFrame S hS hAb anchor A)) := by
  change isometry x d S hS hAb anchor hR (referenceAttachment x d n S hn anchor w) p A = _
  symm
  apply (actualGlobalToEndFrame S.bundle false (incomingSourcePoint x d n S p)).injective
  apply BoundaryAdjointModel.modelIdentification.val.injective
  exact (incomingColour_global_coordinates x d n S p
    (incomingFibre x d n S hn anchor w hS hAb hR p.1 p.2
      (initialFrame S hS hAb anchor A))).symm.trans
    ((incoming_coefficient_stationary x d n S hn anchor w hS hAb hR p.1 p.2
      (initialFrame S hS hAb anchor A)).trans
    ((referenceBand_end_coordinates x d n S hn anchor w hS hAb hR p.1 A).trans
      (congrArg BoundaryAdjointModel.modelIdentification.val
        (isometry_end_coordinates x d n S anchor hS hAb hR
          (referenceAttachment x d n S hn anchor w) p A)).symm))


#print axioms globalFrame_apply


#print axioms referenceBand_global_coordinates
#print axioms referenceBand_end_coordinates
#print axioms globalFrame_eq_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd

end -- close the original noncomputable section

/- Original source P053IncomingDeepEndFibreSmooth.lean; SHA256 261106326216dcd7e03169ba9439ff649eaeaa5112cab6cc21f35ebcd81ca053. -/
/-! Actual regular smoothness and all-four-direction parallelism of the
original incoming fibre at arbitrary deep product time. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapComplement
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints
open P053OriginalDeepEnd P053OriginalEndFull
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (Y : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime)
  (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hY : ContMDiffAt (𝓡 4) SphereTimeModel ∞ Y z)


include hY in
theorem globalFrame_smoothAt :
    ContDiffAt ℝ ∞
      (fun y => (globalFrame x d n S hn anchor w hS hAb hR (Y y)).toContinuousLinearEquiv.toContinuousLinearMap) z := by
  simpa only [globalFrame_eq_original] using
    isometry_smoothAt x d S hS hAb anchor hR
      (referenceAttachment x d n S hn anchor w) Y z hY


include hY in
theorem globalFrame_inverse_smoothAt :
    ContDiffAt ℝ ∞
      (fun y => (globalFrame x d n S hn anchor w hS hAb hR (Y y)).symm.toContinuousLinearEquiv.toContinuousLinearMap) z := by
  let F := fun y => (globalFrame x d n S hn anchor w hS hAb hR (Y y)).toContinuousLinearEquiv.toContinuousLinearMap
  have hF := globalFrame_smoothAt x d n S hn anchor w hS hAb hR Y z hY
  have hi : (F z).IsInvertible :=
    ⟨(globalFrame x d n S hn anchor w hS hAb hR (Y z)).toContinuousLinearEquiv,rfl⟩
  have hs := hi.contDiffAt_map_inverse.comp z hF
  have he : (fun y => (F y).inverse) =
      (fun y => (globalFrame x d n S hn anchor w hS hAb hR (Y y)).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext y
    exact ContinuousLinearMap.inverse_equiv _
  change ContDiffAt ℝ ∞ (fun y => (F y).inverse) z at hs
  rwa [he] at hs


include hY in
theorem globalFrame_parallel (ht : 1 < (Y z).2.val) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (v : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (A : AdjointModel),
    fderiv ℝ (fun y => globalFrame x d n S hn anchor w hS hAb hR (Y y) A) z v +
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
        (incomingSourcePoint x d n S (Y z))
        (mfderiv (𝓡 4) (𝓡 4) (fun y => incomingSourcePoint x d n S (Y y)) z v)
        (globalFrame x d n S hn anchor w hS hAb hR (Y z) A) = 0 := by
  simpa only [globalFrame_eq_original] using
    parallel_along x d S hS hAb anchor hR
      (referenceAttachment x d n S hn anchor w) Y z hY ht

#print axioms globalFrame_smoothAt
#print axioms globalFrame_inverse_smoothAt
#print axioms globalFrame_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd

end -- close the original noncomputable section

/- Original unverified module: P053IncomingDeepEndNativeParallel; public declarations retained. -/
/-! The incoming deep-time fibre in an actual original native chart.
The physical posting equality is the only relation between the two maps.
Smoothness and the connection equation in every one of the four tangent
directions follow from the original end condition and actual frame law. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeOrbifoldBaseDifferential
open Geometry.GG13CoverNative Geometry.GG24 Geometry.GG26CanonicalFibre
open Geometry.GG13 Geometry.GG14 Geometry.GG16
open Geometry.GG41Original Geometry.GG41Product P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness P053OriginalDeepEnd
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

private theorem originalFrame_cross_point {p q : Complement S.completion}
    (h : p = q) (a : Fiber S.bundle q) :
    HEq (actualOriginalFrame S.bundle p ((actualOriginalFrame S.bundle q).symm a)) a := by
  cases h
  exact heq_of_eq (LinearIsometryEquiv.apply_symm_apply _ _)


theorem native_parameter_frame
    (c : Completion.Surface d.disk) (γ : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hoff : ∀ y, γ y ∈ OffAxisSource n (S.atlas.charts c).chart)
    (p : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → Complement unknotRepresentative × Completion.PositiveTime)
    (hpoint : ∀ y, actualNativeParameterPoint S c γ hoff y = incomingSourcePoint x d n S (p y)) :
    ∃ J : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
      (∀ a y, HEq (((S.atlas.charts c).fiberIsometry ⟨γ y,hoff y⟩).symm (J y a))
        (incomingFibre x d n S hn anchor w hS hAb hR (p y).1 (p y).2
          (initialFrame S hS hAb anchor a))) ∧
      (∀ z, ContMDiffAt (𝓡 4) SphereTimeModel ∞ p z → ContDiffAt ℝ ∞ γ z →
        ContDiffAt ℝ ∞ (fun y => (J y).toContinuousLinearEquiv.toContinuousLinearMap) z) ∧
      (∀ a z, ContMDiffAt (𝓡 4) SphereTimeModel ∞ p z → ContDiffAt ℝ ∞ γ z →
        1 < (p z).2.val → ∀ v : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4,
        fderiv ℝ (fun y => J y a) z v + actualReferenceCoverCoefficients S hS c (γ z)
          (fderiv ℝ γ z v) (J z a) = 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let U := fun y => globalFrame x d n S hn anchor w hS hAb hR (p y)
  let F := fun y => actualRetainedFrame S.bundle (S.atlas.charts c) (γ y)
  let J := fun y => (U y).trans (F y)
  have hsF (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hγ : ContDiffAt ℝ ∞ γ z) :
      ContDiffAt ℝ ∞ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z := by
    have hf := ((actualRetainedFrame_smooth S.bundle (S.atlas.charts c) S.adjoint)
      (γ z) (hoff z)).contDiffAt ((S.atlas.charts c).offAxis_open.mem_nhds (hoff z))
    exact hf.comp z hγ
  have hsU (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hp : ContMDiffAt (𝓡 4) SphereTimeModel ∞ p z) :
      ContDiffAt ℝ ∞ (fun y => (U y).toContinuousLinearEquiv.toContinuousLinearMap) z :=
    globalFrame_smoothAt x d n S hn anchor w hS hAb hR p z hp
  refine ⟨J,?_,?_,?_⟩
  · intro a y
    change HEq (((S.atlas.charts c).fiberIsometry ⟨γ y,hoff y⟩).symm
      (actualRetainedFrame S.bundle (S.atlas.charts c) (γ y) (U y a))) _
    rw [actualRetainedFrame_read S.bundle (S.atlas.charts c) ⟨γ y,hoff y⟩,
      LinearIsometryEquiv.symm_apply_apply]
    change HEq (actualOriginalFrame S.bundle (actualNativeParameterPoint S c γ hoff y)
      (globalFrame x d n S hn anchor w hS hAb hR (p y) a)) _
    rw [globalFrame_apply]
    exact originalFrame_cross_point x d n S (hpoint y) _
  · intro z hp hγ
    exact (hsF z hγ).clm_comp (hsU z hp)
  · intro a z hp hγ ht v
    let P := fun y => incomingSourcePoint x d n S (p y)
    let C := S.atlas.charts c
    have hpt (y) : coverPoint n C.chart ⟨γ y,hoff y⟩ = P y := hpoint y
    let B := coverBaseExtension S.bundle C (P z)
    have he : P =ᶠ[𝓝 z] (B ∘ γ) := by
      apply Filter.Eventually.of_forall
      intro y
      exact (hpt y).symm.trans
        (coverBaseExtension_apply S.bundle C (P z) ⟨γ y,hoff y⟩).symm
    have hB := (coverBaseExtension_contMDiffAt S.bundle C (P z)
      ⟨γ z,hoff z⟩).mdifferentiableAt (by simp)
    have hright := (hB.hasMFDerivAt.comp z
      (hγ.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).mfderiv
    have hDP : mfderiv (𝓡 4) (𝓡 4) P z v =
        coverTangent n C.chart ⟨γ z,hoff z⟩ (fderiv ℝ γ z v) := by
      have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
      have hv := congrArg (fun L : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 →L[ℝ] _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 => L v) (hd.trans hright)
      exact hv.trans (coverBaseExtension_mfderiv_apply S.bundle C (P z)
        ⟨γ z,hoff z⟩ (fderiv ℝ γ z v))
    have hFd := (hsF z hγ).differentiableAt (by simp)
    have hUd : DifferentiableAt ℝ (fun y => U y a) z :=
      ((hsU z hp).clm_apply (contDiffAt_const (c := a))).differentiableAt (by simp)
    have hFcol := (((actualRetainedFrame_smooth S.bundle C S.adjoint)
      (γ z) (hoff z)).contDiffAt (C.offAxis_open.mem_nhds (hoff z))).clm_apply
        (contDiffAt_const (c := U z a))
    have hchain := (hFcol.differentiableAt (by simp)).hasFDerivAt.comp z
      (hγ.differentiableAt (by simp)).hasFDerivAt
    have hchainv := congrArg (fun L : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 →L[ℝ] AdjointModel => L v) hchain.fderiv
    change fderiv ℝ (fun y => F y (U z a)) z v =
      fderiv ℝ (fun y => actualRetainedFrame S.bundle C y (U z a)) (γ z)
        (fderiv ℝ γ z v) at hchainv
    have hc := actualRetainedFrame_coefficients S.bundle S.adjoint S.reference S.nativeAdjoint
      C (actualReferenceCoverCoefficients S hS c) (Classical.choose_spec (hS.coverConnection c))
      ⟨γ z,hoff z⟩ (fderiv ℝ γ z v) (U z a)
    rw [← hchainv] at hc
    have heval := _root_.P053.OriginalRegularFrameConnection.fderiv_apply_const
      (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z v (U z a) hFd
    change fderiv ℝ (fun y => F y (U z a)) z v =
      fderiv ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z v (U z a) at heval
    rw [heval] at hc
    have hcoeff := congrArg₂
      (fun (r : Complement S.completion)
        (w : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) =>
        actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint r w (U z a))
      (hpt z) hDP.symm
    have hcn :
        fderiv ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z v (U z a) +
          actualReferenceCoverCoefficients S hS c (γ z) (fderiv ℝ γ z v) (F z (U z a)) =
        F z (actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
          (P z) (mfderiv (𝓡 4) (𝓡 4) P z v) (U z a)) :=
      hc.trans (congrArg (F z) hcoeff)
    have hpar := globalFrame_parallel x d n S hn anchor w hS hAb hR p z hp ht v a
    change fderiv ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap (U y a)) z v +
      actualReferenceCoverCoefficients S hS c (γ z) (fderiv ℝ γ z v) (F z (U z a)) = 0
    rw [fderiv_clm_apply hFd hUd]
    change F z (fderiv ℝ (fun y => U y a) z v) +
      fderiv ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z v (U z a) +
      actualReferenceCoverCoefficients S hS c (γ z) (fderiv ℝ γ z v) (F z (U z a)) = 0
    calc
      _ = F z (fderiv ℝ (fun y => U y a) z v) +
          (fderiv ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z v (U z a) +
            actualReferenceCoverCoefficients S hS c (γ z) (fderiv ℝ γ z v) (F z (U z a))) :=
        add_assoc _ _ _
      _ = F z (fderiv ℝ (fun y => U y a) z v) +
          F z (actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
            (P z) (mfderiv (𝓡 4) (𝓡 4) P z v) (U z a)) :=
        congrArg (fun w : AdjointModel => F z (fderiv ℝ (fun y => U y a) z v) + w) hcn
      _ = F z (fderiv ℝ (fun y => U y a) z v +
          actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
            (P z) (mfderiv (𝓡 4) (𝓡 4) P z v) (U z a)) := ((F z).map_add _ _).symm
      _ = F z 0 := congrArg (F z) hpar
      _ = 0 := (F z).map_zero

#print axioms native_parameter_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd

end -- close the original noncomputable section
