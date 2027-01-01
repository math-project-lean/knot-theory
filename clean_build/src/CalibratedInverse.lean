import P037OriginalCalibratedCopy
/-! Recover the physical self-duality equation from any compatible chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 9100
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Return
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Matching KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Hodge
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020 NativeMetricCoordinates NativeCovariantCalculus
open Geometry.GG26CanonicalFibre
open P037Matching
open P037Hodge
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : Representative} {disk : ImmersedDisk K}

theorem calibrated_inverse (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : Complement G) (b : Module.Basis (Fin 4) ℝ E)
    (T : E ≃L[ℝ] TangentSpace (𝓡 4) q) (J : V ≃ₗᵢ[ℝ] W)
    (m : E →L[ℝ] E →L[ℝ] ℝ) (σ : ℝ)
    (hm : ∀ v w, m v w = actualMetricBilinear g q (T v) (T w))
    (hs : σ = nativeScalarOrientationSign (orientationForm G q (fun j => T (b j))))
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V)
    (h : calibratedHodge b m σ (originalTwoFormTransportEquiv G q T J A) =
       originalTwoFormTransportEquiv G q T J A) :
    hodgeAt G g q A = A := by
  let P := originalTwoFormTransportEquiv G q T J
  let e := originalCalibratedSD G g q b T J m σ hm hs
  have hz := (e.symm ⟨P A,h⟩).property
  change hodgeAt G g q (P.symm (P A)) = P.symm (P A) at hz
  rw [Equiv.symm_apply_apply] at hz
  exact hz

theorem pull_injective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] F) {A B : F [⋀^Fin 2]→L[ℝ] V}
    (h : A.compContinuousLinearMap L.toContinuousLinearMap =
      B.compContinuousLinearMap L.toContinuousLinearMap) : A = B := by
  apply ContinuousAlternatingMap.ext
  intro v
  have he := congrArg (fun a : E [⋀^Fin 2]→L[ℝ] V => a (fun i => L.symm (v i))) h
  change A (fun i => L (L.symm (v i))) = B (fun i => L (L.symm (v i))) at he
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using he

#print axioms calibrated_inverse
#print axioms pull_injective
end Knot036.Return
end
