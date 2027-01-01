import KnotHolonomy.ContractRevision20261029.ActualElectricKernelTail

/-! The accepted original Regular weight assumption supplies the auxiliary
band profile for the SAME unweighted nonlinear solution.  No Regular
condition for the constant profile is asserted in the reducible branch. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualElectricKernelRegularScope
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualElectricNativeForcedEvolution ActualElectricNativeForcingIntegrability
open ActualElectricKernelTimeEquation ActualElectricKernelTail

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))

include hRegular in
/-- SAME actual four-component Bianchi forcing, with the already quantified
original Raw profile.  The original nonlinear solution remains unweighted. -/
theorem originalRegular_actualForcing_L1_time_L2_space
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (fun t => (eLpNorm (fun x =>
      actualNativeElectricBianchiForcing S hS u z0 side (x,t)) 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))).toReal)
      nativeEndTailTimeMeasure :=
  actualNativeElectricBianchiForcing_L1_time_L2_space S hS
    (delta := S.delta) (phi := S.weight) hRegular hAbelian u z0 side

include hRegular in
/-- The accepted Raw Regular assumption closes the existing caller without
changing the physical configuration, the time measure, or the original
closed minimal kernel.  All scalar and one-form kernel components remain. -/
theorem originalRegular_actualKernel_has_tail_representative
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hxi : (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph) :
    let R := actualElectricKernelTailRepresentative S hS u z0 side xi
    (∀ᵐ t ∂nativeEndTailTimeMeasure, actualElectricKernelCoefficient S hS u z0 side xi t = R t.val) ∧
    (∀ a b, AbsolutelyContinuousOnInterval R a b) ∧
    Tendsto R atTop (𝓝 0) :=
  actualElectricKernel_has_tail_representative S hS
    (delta := S.delta) (phi := S.weight) hRegular hAbelian u z0 side xi hxi

#print axioms originalRegular_actualForcing_L1_time_L2_space
#print axioms originalRegular_actualKernel_has_tail_representative
end KnotHolonomy.ContractRevision20261029.ActualElectricKernelRegularScope
end
