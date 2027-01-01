import ElectricPlateaus
import BandGap

/-! Apply the scalar grouping argument to the actual perpendicular component.
All fields use the same positive tail measure and original geometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Set Function MeasureTheory Filter Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
namespace Knot036.Bands
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ProductL2SliceNorm ProductL2SliceHilbert ProductL2SliceConvergence
open ActualRegularBandCore ActualWeakEndBandForcing ActualWeakEndBandTime
open ActualWeakEndProductEnergy ActualWeakEndFirstJetL2 ActualWeakEndTimeForcing
open ActualElectricNativeForcedEvolution ActualElectricOrthogonalEvolution ActualElectricHilbertTimeL2
open NativeClosedHessianKernelProjection NativeConeHilbertSeparable
open Grid NativeGap NativeForcing
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hW : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
  (z0 : Circle) (side : Bool)

include hAb in
theorem orthogonal_plateau :
    Summable (fun i : ℕ => lpNorm (actualNativeElectricOrthogonalComponent S hS u z0 side)
      2 (nativeEndTailTimeMeasure.restrict (actualElectricForcingBandPlateau S hS hW side i))) := by
  obtain ⟨γ,hγ,hg⟩ := exists_actualElectricLocalizedBandEstimate S hS z0 side
  let W := actualNativeElectricOrthogonalComponent S hS u z0 side
  let Q := actualNativeElectricOrthogonalForcing S hS u z0 side
  have hd : 0 < S.delta side := hW.1.2.2.1 side trivial
  have hWQ := actualNativeElectricOrthogonal_fields_memLp_two S hS hAb u z0 side
  have hQ := (originalRegular_actualForcingPlateau_L2_summable S hS hW hAb u z0 side).2
  have gap : Gap nativeEndTailTimeMeasure Subtype.val W Q γ :=
    fun χ hχ hc ht => hg hAb u χ hχ hc ht
  simp_rw [plateau_interval S hS hW side] at hQ ⊢
  exact summable_of_gap nativeEndTailTimeMeasure Subtype.val measurable_subtype_coe
    (origin S hS hW side) (1 / S.delta side) (origin_gt S hS hW side)
    (one_div_pos.mpr hd) W Q hWQ.1 hWQ.2 γ hγ gap hQ

#print axioms orthogonal_plateau
end Knot036.Bands
end
