/- P012 replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import Mathlib.Analysis.Calculus.MeanValue
import P012IncomingReplay.GG31IncomingSelectedCoherentFrame
import P012IncomingReplay.GG31IncomingSelectedNormalFourthODE

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance p012_GG31IncomingSelectedRelativeLine_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31IncomingSelectedRelativeLine_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31IncomingSelectedRelativeLine_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31IncomingSelectedRelativeLine_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31IncomingSelectedRelativeLine_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm

open TopologicalSpace
open SourceActualIncomingRadialProjection001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001


open scoped Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
open Geometry.GG13 Geometry.GG14 Geometry.GG16
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

local instance p012_GG31IncomingSelectedRelativeLine_local_6 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012_GG31IncomingSelectedRelativeLine_local_7 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace

variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (s : Completion.Surface d.disk)


/- Bounded real-linear adjoint, with the actual real Hilbert inner product. -/
def gg31RealAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) where
  toLinearMap :=
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => ContinuousLinearMap.adjoint.map_add A B
      map_smul' := fun c A => by
        change ContinuousLinearMap.adjoint (c • A) = c • ContinuousLinearMap.adjoint A
        simp }
  cont := ContinuousLinearMap.adjoint.continuous

private theorem gg31RelativeLineConst {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (l r : ℝ) (B F : ℝ → H →L[ℝ] H) (J : ℝ → H)
    (hF : ∀ t ∈ Ioo l r, HasDerivAt F ((B t).comp (F t)) t)
    (hJ : ∀ t ∈ Ioo l r, HasDerivAt J (B t (J t)) t)
    (hIso : ∀ t ∈ Ioo l r, ∃ I : H ≃ₗᵢ[ℝ] H, (I : H →L[ℝ] H) = F t)
    (t t₀ : ℝ) (ht : t ∈ Ioo l r) (ht₀ : t₀ ∈ Ioo l r) :
    J t = F t (ContinuousLinearMap.adjoint (F t₀) (J t₀)) := by
  let C := gg31RealAdjoint (H := H)
  let K : ℝ → H := fun v => C (F v) (J v)
  have hK (v : ℝ) (hv : v ∈ Ioo l r) : DifferentiableAt ℝ K v := by
    have hA : HasDerivAt (C ∘ F) (C ((B v).comp (F v))) v :=
      C.hasFDerivAt.comp_hasDerivAt v (hF v hv)
    exact (hA.clm_apply (hJ v hv)).differentiableAt
  have hIdent (v : ℝ) (hv : v ∈ Ioo l r) : F v (K v) = J v := by
    obtain ⟨I,hI⟩ := hIso v hv
    change F v (ContinuousLinearMap.adjoint (F v) (J v)) = J v
    rw [← hI,LinearIsometryEquiv.adjoint_eq_symm]
    exact I.apply_symm_apply (J v)
  have hz (v : ℝ) (hv : v ∈ Ioo l r) : HasDerivAt K 0 v := by
    have hev : J =ᶠ[𝓝 v] (fun w => F w (K w)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
      exact (hIdent w hw).symm
    have hp := (((hF v hv).clm_apply (hK v hv).hasDerivAt).congr_of_eventuallyEq hev).deriv
    have hsum := hp.symm.trans (hJ v hv).deriv
    change B v (F v (K v)) + F v (deriv K v) = B v (J v) at hsum
    rw [hIdent v hv] at hsum
    have hzero : F v (deriv K v) = 0 :=
      add_left_cancel (hsum.trans (add_zero _).symm)
    obtain ⟨I,hI⟩ := hIso v hv
    have hlin : F v (deriv K v) = F v 0 := hzero.trans (map_zero (F v)).symm
    rw [← hI] at hlin
    have hz' : deriv K v = 0 := I.injective hlin
    simpa only [hz'] using (hK v hv).hasDerivAt
  have hdc : Set.EqOn (fderiv ℝ K) 0 (Ioo l r) := by
    intro v hv
    simpa using (hz v hv).hasFDerivAt.fderiv
  have hk := isOpen_Ioo.is_const_of_fderiv_eq_zero (convex_Ioo l r).isPreconnected
    (fun v hv => (hK v hv).differentiableWithinAt) hdc ht ht₀
  calc
    J t = F t (K t) := (hIdent t ht).symm
    _ = F t (K t₀) := congrArg (F t) hk

/- Compare the original selected fourth-clock metric transport with the actual
retained-frame PDE on any one genuinely regular subinterval. No assumption about
a derivative of its inverse is needed; the inverse is the real Hilbert adjoint. -/
theorem originalGG07IncomingSelected_metricRelativeFourthConst
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts s).chart)
    (a : Fin 4 → ℝ)
    (ha : a ∈ fixedClockBox (GG14Data.ofActual S hS s z hz).clockRadius)
    (J : Model 4 → ActualModelEnd) (l r t t₀ : ℝ) (ht : t ∈ Ioo l r) (ht₀ : t₀ ∈ Ioo l r) :
    let C := GG14Data.ofActual S hS s z hz
    let y := fun τ : ℝ => nativeClockHomeomorph z (Function.update a (3 : Fin 4) τ)
    let F := actualLocalColourField S hS s z
    let e := (EuclideanSpace.basisFun (Fin 4) ℝ) (3 : Fin 4)
    Ioo l r ⊆ Ioo (-2*C.clockRadius) (2*C.clockRadius) →
    (∀ u ∈ Ioo l r, y u ∈ fixedNativeBox z C.clockRadius) →
    (∀ u ∈ Ioo l r, DifferentiableAt ℝ J (y u) ∧
      ∀ A, fderiv ℝ (fun v => J v A) (y u) e +
        referenceCoverCoefficients S hS s (y u) e (J (y u) A) = 0) →
    ∀ A, J (y t) A = F (y t) (ContinuousLinearMap.adjoint (F (y t₀)) (J (y t₀) A)) := by
  intro C y F e hclock hbox hJ A
  let B : ℝ → ActualModelEnd := fun u => -(referenceCoverCoefficients S hS s (y u) e)
  apply gg31RelativeLineConst l r B (F ∘ y) (fun u => J (y u) A) _ _ _ t t₀ ht ht₀
  · intro u hu
    exact originalGG07IncomingSelected_metricFrame_fourthODE x d S hS s z hz a ha u (hclock hu)
  · intro u hu
    have hy : HasDerivAt y e u := by
      have heq : y = coordinatePath (coordinateVertex z a 3) (3 : Fin 4) := by
        funext v
        exact (originalGG07FourthClock_eq_actualPath z a v).symm
      rw [heq]
      change HasDerivAt (fun v : ℝ => coordinateVertex z a 3 + v • e) e u
      have hd : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      simpa only [one_smul] using ((hd.smul_const e).const_add (coordinateVertex z a 3))
    have hJA : DifferentiableAt ℝ (fun v => J v A) (y u) :=
      (hJ u hu).1.clm_apply (differentiableAt_const A)
    have hp' : HasDerivAt (fun v => J (y v) A) (fderiv ℝ (fun v => J v A) (y u) e) u :=
      hJA.hasFDerivAt.comp_hasDerivAt u hy
    have hE : fderiv ℝ (fun v => J v A) (y u) e = B u (J (y u) A) := by
      change _ = -(referenceCoverCoefficients S hS s (y u) e (J (y u) A))
      exact eq_neg_iff_add_eq_zero.mpr ((hJ u hu).2 A)
    simpa only [hE] using hp'
  · intro u hu
    refine ⟨actualLocalColourFrame S hS s z hz (y u) (hbox u hu),?_⟩
    ext A'
    simp [actualLocalColourFrame_apply,F,Function.comp_apply]

#print axioms gg31RealAdjoint
#print axioms originalGG07IncomingSelected_metricRelativeFourthConst
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
