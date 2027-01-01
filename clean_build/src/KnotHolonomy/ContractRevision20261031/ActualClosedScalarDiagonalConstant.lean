import KnotHolonomy.ContractRevision20261031.ActualClosedScalarAeTransport
import KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalConstant

/-!
The actual diagonal coefficient of an original closed boundary-kernel
element is constant almost everywhere for the same physical cone measure.
Local L2, all genuine compact weak tests, and connectedness are supplied by
the constructed actual coordinate chain. The finite regularity argument is
internal to the proved local-constancy theorem, and the null set is then
transported back to the original representative.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarDiagonalConstant
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2HilbertTrace FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualClosedScalarModelWeak ActualClosedScalarAeTransport ActualBoundaryLocalConstant

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actual_closedKernel_diagonal_ae_constant
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker) :
    ∃ c : ℝ, ∀ᵐ p ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
      (eta p 0).fst = c := by
  let L := ASDGeometry.endKnot (K := K) side
  let f := scalarModelReadout L z0 eta (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ)))
  have hw := actual_closedKernel_diagonal_model3_weak S hS hAb side z0 eta heta
  obtain ⟨c, hc⟩ := localL2_zeroWeakPartials_ae_constant
    (scalarModelOpen L z0) (scalarModelOpen_isOpen L z0)
    (scalarModelOpen_isPreconnected L z0) f hw.1
    (fun i test ht hc hs => by
      simpa only [mul_comm] using (hw.2 i test ht hc hs).2)
  exact ⟨c, actual_diagonal_ae_constant_of_model3 L z0 eta c hc⟩

#print axioms actual_closedKernel_diagonal_ae_constant

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarDiagonalConstant
