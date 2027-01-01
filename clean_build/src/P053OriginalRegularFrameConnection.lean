import P053OriginalRegularTensorPullback

/-! The literal ordinary native frame connection after a physical
parameter change. This helper transports an already proved original
parallel frame; the actual incoming and outgoing producers supply that
frame equation. It is not a hypothesis added to either final contract. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace P053.OriginalRegularFrameConnection

theorem fderiv_apply_const {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : E → V →L[ℝ] W) (z v : E) (a : V) (hF : DifferentiableAt ℝ F z) :
    fderiv ℝ (fun y => F y a) z v = fderiv ℝ F z v a := by
  have hc : fderiv ℝ (fun _ : E => a) z = 0 := (hasFDerivAt_const a z).fderiv
  rw [fderiv_clm_apply hF (differentiableAt_const a),hc]
  change F z 0 + fderiv ℝ F z v a = fderiv ℝ F z v a
  rw [map_zero,zero_add]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open KnotHolonomy.P002I02 P026Ordinary OriginalRegularTensorPullback

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

def colour (b : Complement S.completion)
    (p : Model 4 → Complement S.completion) (U : Model 4 → AdjointModel →L[ℝ] AdjointModel)
    (z : Model 4) : AdjointModel →L[ℝ] AdjointModel :=
  (fromGlobal S b (coordinates S b p z)).toContinuousLinearEquiv.toContinuousLinearMap.comp (U z)

theorem smoothAt (b : Complement S.completion)
    (p : Model 4 → Complement S.completion) (U : Model 4 → AdjointModel →L[ℝ] AdjointModel)
    (z : Model 4) (hp : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ p z)
    (hc : p z ∈ (chartAt (Model 4) b).source)
    (hf : p z ∈ originalRegularFrameBase S b)
    (hU : ContDiffAt ℝ ∞ U z) :
    ContDiffAt ℝ ∞ (colour S b p U) z := by
  have hz := coordinates_mem S b p z hc hf
  have hF := ((fromGlobal_smooth S b).contDiffAt
    ((originalRegularDomain_open S b).mem_nhds hz)).comp z
      (coordinates_smoothAt S b p z hp hc)
  exact hF.clm_comp hU

theorem parallel (b : Complement S.completion)
    (p : Model 4 → Complement S.completion) (U : Model 4 → AdjointModel →L[ℝ] AdjointModel)
    (z : Model 4) (hp : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ p z)
    (hc : p z ∈ (chartAt (Model 4) b).source)
    (hf : p z ∈ originalRegularFrameBase S b)
    (hU : ContDiffAt ℝ ∞ U z)
    (hparallel :
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      ∀ (v : Model 4) (a : AdjointModel),
        fderiv ℝ (fun y => U y a) z v +
          actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
            (p z) (parameterTangent S p z v) (U z a) = 0)
    (v : Model 4) (a : AdjointModel) :
    fderiv ℝ (fun y => colour S b p U y a) z v +
      (originalNativeConnection S hS).coefficient (.inr b) (coordinates S b p z)
        (fderiv ℝ (coordinates S b p) z v) (colour S b p U z a) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let ψ := coordinates S b p
  let F := fun y => (fromGlobal S b (ψ y)).toContinuousLinearEquiv.toContinuousLinearMap
  have hz := coordinates_mem S b p z hc hf
  let ζ := regularLift S b (ψ z) hz
  have hψ := coordinates_smoothAt S b p z hp hc
  have hpoint : originalNativePoint S (.inr b) ζ = p z :=
    OriginalParameterTangent.point S (.inr b) ψ p z ζ.property
      (coordinates_physical S b p z hp.continuousAt hc)
  have htangent : originalNativeTangent S (.inr b) ζ (fderiv ℝ ψ z v) =
      parameterTangent S p z v :=
    OriginalParameterTangent.tangent S (.inr b) ψ p z
      (hψ.differentiableAt (by simp)) ζ.property
      (coordinates_physical S b p z hp.continuousAt hc) v
  have hFbase := (fromGlobal_smooth S b).contDiffAt
    ((originalRegularDomain_open S b).mem_nhds hz)
  have hFd : DifferentiableAt ℝ F z := (hFbase.comp z hψ).differentiableAt (by simp)
  have hUd := (hU.clm_apply (contDiffAt_const (c := a))).differentiableAt (by simp)
  have hchain := ((hFbase.clm_apply (contDiffAt_const (c := U z a))).differentiableAt
    (by simp)).hasFDerivAt.comp z (hψ.differentiableAt (by simp)).hasFDerivAt
  have hchainv := congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L v) hchain.fderiv
  change fderiv ℝ (fun y => F y (U z a)) z v =
    fderiv ℝ (fun y => fromGlobal S b y (U z a)) (ψ z) (fderiv ℝ ψ z v) at hchainv
  have hframe := fromGlobal_connection S hS b (ψ z) hz
    (fderiv ℝ ψ z v) (U z a)
  rw [← hchainv] at hframe
  have heval := fderiv_apply_const F z v (U z a) hFd
  rw [heval] at hframe
  change originalRegularPoint S b (ψ z) = p z at hpoint
  rw [htangent,hpoint] at hframe
  change fderiv ℝ (fun y => F y (U y a)) z v +
    (originalNativeConnection S hS).coefficient (.inr b) (ψ z)
      (fderiv ℝ ψ z v) (F z (U z a)) = 0
  rw [fderiv_clm_apply hFd hUd]
  change F z (fderiv ℝ (fun y => U y a) z v) +
    fderiv ℝ F z v (U z a) +
    (originalNativeConnection S hS).coefficient (.inr b) (ψ z)
      (fderiv ℝ ψ z v) (F z (U z a)) = 0
  calc
    _ = F z (fderiv ℝ (fun y => U y a) z v) +
        (fderiv ℝ F z v (U z a) +
          (originalNativeConnection S hS).coefficient (.inr b) (ψ z)
            (fderiv ℝ ψ z v) (F z (U z a))) := add_assoc _ _ _
    _ = F z (fderiv ℝ (fun y => U y a) z v) +
        F z (actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
          (p z) (parameterTangent S p z v) (U z a)) :=
      congrArg (fun w : AdjointModel => F z (fderiv ℝ (fun y => U y a) z v) + w) hframe
    _ = F z (fderiv ℝ (fun y => U y a) z v +
        actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
          (p z) (parameterTangent S p z v) (U z a)) := ((F z).map_add _ _).symm
    _ = F z 0 := congrArg (F z) (hparallel v a)
    _ = 0 := (F z).map_zero

#print axioms smoothAt
#print axioms parallel
#print axioms fderiv_apply_const
end P053.OriginalRegularFrameConnection
