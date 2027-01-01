import ElectricNorm
import ElectricProduct
import ElectricGrid

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Set Function MeasureTheory Manifold Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace Knot036.Bands
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndPhysicalInverse NativeProductEndSmoothOneForm NativeProductEndElectricForm
open NativeProductEndTangentBasis NativeOriginalProductEndASDRows
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualRegularCurvatureEnergy
open KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy
open KnotHolonomy.ContractRevision20261029.ActualWeakEndElectricL2

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
  (z0 : Circle) (side : Bool)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩


open KnotHolonomy.ContractRevision20261029.ActualElectricKernelProjection
open Grid

theorem end_norm_ae (J : Set Completion.PositiveTime) (hJ : MeasurableSet J) :
    (actualWeakCurvatureNorm S hS u ∘ nativeProductEndPoint S.completion side) =ᵐ[
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).prod
        (nativeEndTailTimeMeasure.restrict J)]
      (fun p => 2 * ‖actualWeakEndElectricCoordinates S hS u z0 side p‖) := by
  have hp := timeBand_preserving S hS z0 side J hJ
  have he := actualPhysicalEndTimeBand_measurable S side J hJ
  have ha := ae_restrict_of_ae (s := actualPhysicalEndTimeBand S side J)
    (actualRegularCurvature_asd S hS u)
  filter_upwards [hp.quasiMeasurePreserving.ae ha,
    hp.quasiMeasurePreserving.ae (ae_restrict_mem he)] with p hs hmem
  have hi := (nativeProductEndPoint_isOpenEmbedding S.completion side).injective
  have ht : p ∈ nativeProductEndTail K side ∩ univ ×ˢ J :=
    by
      obtain ⟨r,hr,heq⟩ := hmem
      exact hi heq ▸ hr
  exact anti_dual_readout S hS u z0 side p ht.1 hs

include hAb in
theorem curvature_band (J : Set Completion.PositiveTime) (hJ : MeasurableSet J) :
    eLpNorm (actualWeakCurvatureNorm S hS u) 2 (S.measure.restrict
      (actualPhysicalEndTimeBand S side J)) =
      2 * eLpNorm (actualNativeElectricSliceHilbert S hS u z0 side) 2
        (nativeEndTailTimeMeasure.restrict J) := by
  have hp := timeBand_preserving S hS z0 side J hJ
  have hm := (actualWeakCurvatureNorm_memLp_two S hS hAb u).aestronglyMeasurable
  rw [← eLpNorm_comp_measurePreserving hm.restrict hp,
    eLpNorm_congr_ae (end_norm_ae S hS u z0 side J hJ),
    ← electric_product_norm S hS hAb u z0 side J hJ]
  let μ := (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).prod
    (nativeEndTailTimeMeasure.restrict J)
  let f := actualWeakEndElectricCoordinates S hS u z0 side
  change eLpNorm ((2 : ℝ) • (fun p => ‖f p‖)) 2 μ = 2 * eLpNorm f 2 μ
  have hm' : AEStronglyMeasurable f μ := by
    have hmF := (actualWeakEndElectricCoordinates_memLp_two S hS hAb u z0 side).aestronglyMeasurable
    have he : μ = (nativeProductEndTailMeasure K (nu:ℝ) side).restrict (Set.univ ×ˢ J) := by
      unfold nativeProductEndTailMeasure
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [he]
    exact hmF.restrict
  rw [eLpNorm_const_smul, eLpNorm_norm]
  · have htwo : ‖(2:ℝ)‖ₑ = 2 := by rw [Real.enorm_eq_ofReal (by norm_num)]; norm_num
    rw [htwo]
  · exact hm'

#print axioms end_norm_ae
#print axioms curvature_band
end Knot036.Bands
end
