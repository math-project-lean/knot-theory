import P044SurfaceExtension

/-! Exact retained pullback and support laws for the actual GP03 surface
transport. These are helpers for the unconditional original PH03 output. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceExtension
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open GP031045V2 GP031047 GP031050 GP031052
open _root_.Topology
attribute [local instance] quotientTopology
local notation "I2" => 𝓡 2
local notation "V2" => EuclideanSpace ℝ (Fin 2)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

 theorem extend_at_retained (Omega : EndpointIndexContracts.SurfaceCurvature S.completion)
    (z : Retained x d n S) :
    extend x d n S Omega (retainedInDivisor x d S.completion z) =
      transported x d n S Omega z := by
  classical
  let h : ∃ w : Retained x d n S,
      retainedInDivisor x d S.completion w = retainedInDivisor x d S.completion z := ⟨z, rfl⟩
  rw [extend, dif_pos h]
  have hz : Classical.choose h = z :=
    (retainedInDivisor_open x d S.completion).injective (Classical.choose_spec h)
  rw [hz]

/-- The exact all-tangent retained readback, including its negative colour
sign and the actual differential of the original surface inclusion. -/
theorem transported_pullback (Omega : EndpointIndexContracts.SurfaceCurvature S.completion)
    (z : Retained x d n S) (v : Fin 2 → V2) :
    transported x d n S Omega z
      (fun j => retainedDerivative x d n S z (v j)) =
      -(Omega z.val (fun j => surfaceSubtypeDerivative x d n S z (v j))) := by
  change -(Omega z.val (fun j =>
    surfaceSubtypeDerivative x d n S z
      ((retainedTangentEquiv x d n S z).symm ((retainedTangentEquiv x d n S z) (v j))))) = _
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem extend_retained_pullback (Omega : EndpointIndexContracts.SurfaceCurvature S.completion)
    (z : Retained x d n S) (v : Fin 2 → V2) :
    extend x d n S Omega (retainedInDivisor x d S.completion z)
      (fun j => retainedDerivative x d n S z (v j)) =
      -(Omega z.val (fun j => surfaceSubtypeDerivative x d n S z (v j))) := by
  rw [extend_at_retained]
  exact transported_pullback x d n S Omega z v

/-- A cap value is zero once every actual retained preimage has zero
original curvature. The final constructor supplies this from original
tail geometry and compensated reference curvature, never as a new input. -/
theorem extend_zero_of_preimage_zero
    (Omega : EndpointIndexContracts.SurfaceCurvature S.completion)
    (y : Sigma x d n S)
    (hzero : ∀ z : Retained x d n S,
      retainedInDivisor x d S.completion z = y → Omega z.val = 0) :
    extend x d n S Omega y = 0 := by
  classical
  unfold extend
  split_ifs with h
  · unfold transported
    rw [hzero (Classical.choose h) (Classical.choose_spec h)]
    ext v
    change -(0 : ℂ) = 0
    exact neg_zero
  · rfl

/-- The literal required Chern normalization on the actual compact surface. -/
def normalized (Omega : EndpointIndexContracts.SurfaceCurvature S.completion) :
    SigmaCurvature x d n S :=
  (Complex.I / (2 * (Real.pi : ℂ))) • extend x d n S Omega

theorem normalized_apply (Omega : EndpointIndexContracts.SurfaceCurvature S.completion)
    (y : Sigma x d n S) (v : Fin 2 → V2) :
    normalized x d n S Omega y v =
      Complex.I * extend x d n S Omega y v / (2 * (Real.pi : ℂ)) := by
  change (Complex.I / (2 * (Real.pi : ℂ))) * extend x d n S Omega y v = _
  ring

#print axioms extend_retained_pullback
#print axioms extend_zero_of_preimage_zero
#print axioms normalized_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceExtension
