import P030RetainedOriginalOrientation

/-! Fourth selected chart case: genuine original ordinary retained point,
both metric slots, and the original ambient orientation. The domain remains
the shared retained original piece; no claim identifies the whole cap with S. -/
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
open GG08Reentry1032 GG08Reentry1040
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates NativeParameterTopForm
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)

theorem ordinaryOriginalChart_source (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    z ∈ (retained809OrdinaryNormalizedChart x d n S Q.D7.charts.beta q a).domain := by
  rw [GG07Data.literal_domain] at hz
  change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta
    (Q.D7.charts.finite.index i)).domain at hz
  rw [hi] at hz
  exact hz

theorem ordinaryOriginalRaw_source (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain :=
  (ordinaryOriginalChart_source x d n S hn anchor Q i q a hi z hz).1

def ordinaryOriginalTangent
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    E4 ≃L[ℝ] TangentSpace (𝓡 4) (ordinaryPoint x d S q a z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let L := (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm
  let P := ordinary1032Parameter x d n S q a
  exact L.trans ((P.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
    (ordinary1032_source x d n S q a (L z) hz)).mfderivToContinuousLinearEquiv (by simp))

theorem ordinaryOriginalTangent_apply
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain) (v : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    let L := (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm
    ordinaryOriginalTangent x d n S q a z hz v =
      mfderiv (𝓡 4) (𝓡 4) (ordinary1032Parameter x d n S q a) (L z) (L v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let L := (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm
  let P := ordinary1032Parameter x d n S q a
  exact congrArg (fun f => f (L v))
    ((P.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      (ordinary1032_source x d n S q a (L z) hz)).mfderivToContinuousLinearEquiv_coe (by simp))

theorem ordinaryOriginalFullMetric (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) (v w : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    let hz' := ordinaryOriginalRaw_source x d n S hn anchor Q i q a hi z hz
    Q.D8.metric.tensor i z v w =
      S.metricData.metric.tensor (ordinaryPoint x d S q a z)
        (ordinaryOriginalTangent x d n S q a z hz' v)
        (ordinaryOriginalTangent x d n S q a z hz' w) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  dsimp only
  rw [ordinaryOriginalTangent_apply, ordinaryOriginalTangent_apply, Q.D8.actualTensor]
  simp only [GG08Reentry1034.selected1034Tensor, hi]
  rfl

theorem ordinaryOriginalRawOrientation
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (w : E4)
    (hw : w ∈ (retained949RegularChart x d n S q).domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    orientationForm S.completion (ordinary1032Parameter x d n S q a w)
      (fun j => mfderiv (𝓡 4) (𝓡 4) (ordinary1032Parameter x d n S q a) w
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      retained809OrdinaryWeight x d n S q w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let P := ordinary1032Parameter x d n S q a
  let R := retained949OrdinaryParameter x d n S q
  have hP : w ∈ P.source := ordinary1032_source x d n S q a w hw
  have hgerm : (fun y : E4 => (P y).val) =ᶠ[𝓝 w] R := by
    filter_upwards [(retained949RegularChart x d n S q).domain_open.mem_nhds hw] with y hy
    exact ordinary1040_parameter_val x d n S q a y hy
  have hval : (P w).val = R w := hgerm.self_of_nhds
  have hv : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk) (P w) :=
    (contMDiff_subtype_val : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk)).contMDiffAt.mdifferentiableAt (by simp)
  have hder : (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk) (P w)).comp
      (mfderiv (𝓡 4) (𝓡 4) P w) = mfderiv (𝓡 4) (𝓡 4) R w := by
    calc
      _ = mfderiv (𝓡 4) (𝓡 4) (fun y : E4 => (P y).val) w :=
        (mfderiv_comp w hv (P.mdifferentiableAt (by simp) hP)).symm
      _ = _ := (hgerm.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)).trans (by ext v; rfl)
  have hvec : (fun j : Fin 4 =>
      mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement S.completion → Completion.Ambient d.disk)
        (P w) (mfderiv (𝓡 4) (𝓡 4) P w (EuclideanSpace.basisFun (Fin 4) ℝ j))) =
      (fun j => nativeOrientationParameterTangent R w (EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
    funext j
    change ((mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk) (P w)).comp
      (mfderiv (𝓡 4) (𝓡 4) P w)) (EuclideanSpace.basisFun (Fin 4) ℝ j) = _
    rw [hder]
    rfl
  change (S.completion.ambientOrientation.topForm (P w).val)
    (fun j => mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk) (P w)
        (mfderiv (𝓡 4) (𝓡 4) P w (EuclideanSpace.basisFun (Fin 4) ℝ j))) = _
  rw [hvec, hval]
  rfl

#print axioms ordinaryOriginalTangent
#print axioms ordinaryOriginalFullMetric
#print axioms ordinaryOriginalRawOrientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
