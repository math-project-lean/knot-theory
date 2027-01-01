import KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphCompact
import KnotHolonomy.ContractRevision20261030.ClosedGraphCompactGap
import KnotHolonomy.ContractRevision20261030.ActualElectricNativeMinimal

set_option maxHeartbeats 8000000

/-! The original-kernel orthogonal gap is supplied from the actual graph
compactness and the already proved original self-adjointness. Geometry
chooses the positive constant before the Abelian proof and actual solution.
This is a source draft until all imports and this file have matching
kernel-on verification receipts. No forced time L1 conclusion is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphGap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029.ActualElectricOrthogonalEvolution
open KnotHolonomy.ContractRevision20261029.ActualElectricNativeKernelPairing
open KnotHolonomy.ContractRevision20261030
open ClosedGraphCompactGap ActualBoundaryGraphCompact ActualBoundaryLocalGraphRellich
open ActualBoundaryNativeSelfAdjoint ActualElectricNativeMinimal

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem actualNativeClosedConeHessian_gap (circle0 : Circle) (side : Bool) :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ a b : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
        (a,b) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).graph →
        (∀ z : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
          (z,0) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
            (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).graph →
          inner ℝ a z = 0) → gamma * ‖a‖ ≤ ‖b‖ := by
  let T := nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
    (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) circle0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  have hself : T† = T := LinearPMap.isSelfAdjoint_def.mp
    (actualNativeClosedConeHessian_selfAdjoint S hS circle0 side)
  have hc := actualBoundaryMaximalValueMap_isCompact S hS circle0 side
  change IsCompactOperator ((ContinuousLinearMap.fst ℝ _ _).comp T†.graph.subtypeL) at hc
  rw [hself] at hc
  obtain ⟨C,hC,hbound⟩ := closedGraph_gap_of_compact_fst T.graph
    (nativeClosedConeHessian_isClosed _ _ _ _ _ _) hc
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  intro a b hab ha
  have hb := hbound a b hab (fun z hz => by rw [real_inner_comm]; exact ha z hz)
  calc
    C⁻¹ * ‖a‖ ≤ C⁻¹ * (C * ‖b‖) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hC.le)
    _ = ‖b‖ := by rw [←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]

theorem exists_actualNativeElectricOrthogonalGap (circle0 : Circle) (side : Bool) :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ (hAbelian : EndpointIndexContracts.AbelianBoundary S)
        (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S),
        ∀ᵐ t ∂nativeEndTailTimeMeasure,
          gamma * ‖actualNativeElectricOrthogonalComponent S hS u circle0 side t‖ ≤
            ‖actualNativeElectricOutputSliceHilbert S hS hAbelian u circle0 side t‖ := by
  obtain ⟨gamma,hgamma,hgap⟩ := actualNativeClosedConeHessian_gap S hS circle0 side
  refine ⟨gamma,hgamma,?_⟩
  intro hAbelian u
  filter_upwards [actualNativeElectricOrthogonalComponent_minimal_ae S hS hAbelian u circle0 side]
    with t ht
  exact hgap _ _ ht (actualNativeElectricOrthogonalComponent_kernel_pairing_zero
    S hS u circle0 side t)

#print axioms actualNativeClosedConeHessian_gap
#print axioms exists_actualNativeElectricOrthogonalGap
end KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphGap
end
