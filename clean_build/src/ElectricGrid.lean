import OrthogonalGrid
import KernelGrid
import TranslatedGrid

/-! The actual electric field, including the original null component.
No coefficientwise choice of a kernel basis is used. The two-interval
conclusion is evaluated on the material time sets used by the charts. -/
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

open ActualElectricKernelProjection
open private lpNorm_restrict_union_le from BandBlocks

include hAb in
theorem electric_plateau :
    Summable (fun i : ℕ => lpNorm (actualNativeElectricSliceHilbert S hS u z0 side)
      2 (nativeEndTailTimeMeasure.restrict (actualElectricForcingBandPlateau S hS hW side i))) := by
  let X := actualNativeElectricSliceHilbert S hS u z0 side
  let Y := actualNativeElectricOrthogonalComponent S hS u z0 side
  let Z := actualNativeElectricKernelProjection S hS u z0 side
  have he : X = Y + Z := by
    funext t
    exact (sub_add_cancel (X t) (Z t)).symm
  have hy := (actualNativeElectricOrthogonal_fields_memLp_two S hS hAb u z0 side).1
  refine Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) ?_
    ((orthogonal_plateau S hS hW hAb u z0 side).add (kernel_plateau S hS hW hAb u z0 side))
  intro i
  let A := actualElectricForcingBandPlateau S hS hW side i
  change lpNorm X 2 (nativeEndTailTimeMeasure.restrict A) ≤
    lpNorm Y 2 (nativeEndTailTimeMeasure.restrict A) + lpNorm Z 2 (nativeEndTailTimeMeasure.restrict A)
  rw [he]
  exact lpNorm_add_le (hy.restrict A) (by norm_num)

include hAb in
theorem electric_neighbors :
    Summable (fun i : ℕ => lpNorm (actualNativeElectricSliceHilbert S hS u z0 side)
      2 (nativeEndTailTimeMeasure.restrict (actualElectricNeighborPlateau S hS hW side i))) := by
  have hx := (actualNativeElectricHilbert_fields_memLp_two S hS hAb u z0 side).1
  have hs := electric_plateau S hS hW hAb u z0 side
  refine Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) ?_
    (hs.add (hs.comp_injective Nat.succ_injective))
  intro i
  exact lpNorm_restrict_union_le _ _ hx _ _
    (actualElectricForcingBandPlateau_measurable S hS hW side i)
    (actualElectricForcingBandPlateau_measurable S hS hW side (i+1))

#print axioms electric_plateau
#print axioms electric_neighbors
end Knot036.Bands
end
