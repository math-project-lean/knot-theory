import P030OrdinaryOriginalGeometry

/-! Actual fourth-case retained Hodge readback on its unchanged shared
ordinary domain. No claim extends the cap/original-point identification
beyond that shared domain. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext P026Hodge GG28Construction P026Ordinary
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG08Reentry1032
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "e" => selectedBasis x d n S hn Q.D7

private theorem ordinaryFourForm_linear_change
    (A : E4 [⋀^Fin 4]→L[ℝ] ℝ) (L : E4 ≃L[ℝ] E4) :
    A (fun j => L (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      A (EuclideanSpace.basisFun (Fin 4) ℝ) * L.toLinearMap.det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have he := congrArg
    (fun B : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => B (fun j => L (b j)))
    (AlternatingMap.eq_smul_basis_det b A.toAlternatingMap)
  change A (fun j => L (b j)) = A b * b.det (fun j => L (b j)) at he
  have hd : b.det (fun j => L (b j)) = L.toLinearMap.det := by
    change b.det (L.toLinearMap ∘ b) = _
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rw [hd] at he
  exact he

def ordinaryOriginalBasis
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (ordinaryPoint x d S q a z)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (ordinaryOriginalTangent x d n S q a z hz).toLinearEquiv

theorem ordinaryOriginalOrientationCoefficient
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain) :
    orientationForm S.completion (ordinaryPoint x d S q a z)
      (ordinaryOriginalBasis x d n S q a z hz) =
      axis953Sign (retained809OrdinaryWeight x d n S q a.val) *
        retained809OrdinaryWeight x d n S q
          ((retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let L := (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm
  let P := ordinary1032Parameter x d n S q a
  let T : E4 →L[ℝ] TangentSpace (𝓡 4) (ordinaryPoint x d S q a z) :=
    mfderiv (𝓡 4) (𝓡 4) P (L z)
  let A : E4 [⋀^Fin 4]→L[ℝ] ℝ :=
    (orientationForm S.completion (ordinaryPoint x d S q a z)).compContinuousLinearMap T
  have hB : (ordinaryOriginalBasis x d n S q a z hz : Fin 4 → _) =
      fun j => T (L (EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
    funext j
    exact ordinaryOriginalTangent_apply x d n S q a z hz _
  have hraw : A (EuclideanSpace.basisFun (Fin 4) ℝ) = retained809OrdinaryWeight x d n S q (L z) :=
    ordinaryOriginalRawOrientation x d n S q a (L z) hz
  rw [hB]
  change A (fun j => L (EuclideanSpace.basisFun (Fin 4) ℝ j)) = _
  rw [ordinaryFourForm_linear_change, hraw, gauge1097_symm_det]
  ring

theorem ordinaryOriginalOrientationSign (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    nativeScalarOrientationSign
      (orientationForm S.completion (ordinaryPoint x d S q a z)
        (ordinaryOriginalBasis x d n S q a z
          (ordinaryOriginalRaw_source x d n S hn anchor Q i q a hi z hz))) = 1 := by
  rw [ordinaryOriginalOrientationCoefficient]
  exact if_pos (selectedRetainedOrdinaryCalibratedScalar x d n S hn Q i q a hi z hz)

def ordinaryOriginalFibreReadout (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4) :
    Fiber S.bundle (ordinaryPoint x d S q a z) ≃ₗᵢ[ℝ] F i :=
  (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm.trans
    (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i).symm

def ordinaryOriginalTwoForm (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain)
    (A : TangentSpace (𝓡 4) (ordinaryPoint x d S q a z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (ordinaryPoint x d S q a z)) : NativeAlternating 4 2 (F i) :=
  (ordinaryOriginalFibreReadout x d n S hS hAb hn anchor Q i q a z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    (A.compContinuousLinearMap (ordinaryOriginalTangent x d n S q a z hz).toContinuousLinearMap)

theorem ordinaryOriginalTwoForm_true_slots (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain)
    (A : TangentSpace (𝓡 4) (ordinaryPoint x d S q a z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (ordinaryPoint x d S q a z)) (v : Fin 2 → E4) :
    ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz A v =
      ordinaryOriginalFibreReadout x d n S hS hAb hn anchor Q i q a z
        (A (fun j => ordinaryOriginalTangent x d n S q a z hz (v j))) := rfl

theorem ordinaryOriginalTwoForm_coefficients (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain)
    (A : TangentSpace (𝓡 4) (ordinaryPoint x d S q a z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (ordinaryPoint x d S q a z)) :
    actualTwoFormFrameCoefficient (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz A) e =
      fun k => ordinaryOriginalFibreReadout x d n S hS hAb hn anchor Q i q a z
        (actualTwoFormFrameCoefficient A (ordinaryOriginalBasis x d n S q a z hz) k) := by
  funext k
  unfold actualTwoFormFrameCoefficient
  rw [ordinaryOriginalTwoForm_true_slots]
  apply congrArg (ordinaryOriginalFibreReadout x d n S hS hAb hn anchor Q i q a z)
  apply congrArg (fun w => A w)
  funext j
  fin_cases j <;> rfl

theorem ordinary_shared_exact_original_hodgeAt (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (ordinaryPoint x d S q a z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (ordinaryPoint x d S q a z)) :
    let hz' := ordinaryOriginalRaw_source x d n S hn anchor Q i q a hi z hz
    (originalSelectedHodge x d n S hS hAb anchor hn Q).star i z
      (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz' A) =
    ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz'
      (hodgeAt S.completion S.metricData.metric (ordinaryPoint x d S q a z) A) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let hz' := ordinaryOriginalRaw_source x d n S hn anchor Q i q a hi z hz
  let B := ordinaryOriginalBasis x d n S q a z hz'
  let G := P026Hodge.metricGram e (Q.D8.metric.tensor i z)
  have hG : (actualMetricBilinear S.metricData.metric (ordinaryPoint x d S q a z)).toMatrix B = G := by
    ext j k
    simp only [G, P026Hodge.metricGram, LinearMap.BilinForm.toMatrix_apply]
    exact (ordinaryOriginalFullMetric x d n S hn anchor Q i q a hi z hz (e j) (e k)).symm
  have hOld : actualTwoFormFrameCoefficient
      (hodgeAt S.completion S.metricData.metric (ordinaryPoint x d S q a z) A) B =
      inverseGramHodge G (actualTwoFormFrameCoefficient A B) := by
    rw [nativeHodgeAt_basisCoefficients, nativeHodgeBasisVolume_eq_signedDensity, hG,
      ordinaryOriginalOrientationSign x d n S hn anchor Q i q a hi z hz]
    simp only [one_mul]
    rfl
  suffices hc : actualTwoFormFrameCoefficient
      ((originalSelectedHodge x d n S hS hAb anchor hn Q).star i z
        (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz' A)) e =
      actualTwoFormFrameCoefficient
        (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz'
          (hodgeAt S.completion S.metricData.metric (ordinaryPoint x d S q a z) A)) e by
    apply twoForm_eq_of_six_frame_values e
    exact fun k => congrFun hc k
  change actualTwoFormFrameCoefficient
    (selectedStar x d n S hn Q.g Q.D7 Q.D8 F i z
      (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz' A)) e = _
  rw [selectedStar_coefficients]
  change inverseGramHodge G (actualTwoFormFrameCoefficient
    (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz' A) e) = _
  rw [ordinaryOriginalTwoForm_coefficients, ordinaryOriginalTwoForm_coefficients, hOld]
  exact inverseGramHodge_map
    (ordinaryOriginalFibreReadout x d n S hS hAb hn anchor Q i q a z).toContinuousLinearEquiv.toContinuousLinearMap
    G (actualTwoFormFrameCoefficient A B)

#print axioms ordinaryOriginalOrientationCoefficient
#print axioms ordinaryOriginalOrientationSign
#print axioms ordinaryOriginalTwoForm_true_slots
#print axioms ordinary_shared_exact_original_hodgeAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
