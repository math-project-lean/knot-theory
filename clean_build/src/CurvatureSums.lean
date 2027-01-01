import TranslatedL2

set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 8192
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BesselPotentialSpace SchwartzMap BigOperators ENNReal
namespace Knot036.Bands
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse NativeTranslatedCoverGradient
open NativeCovariantCalculus NativeFourierRegularity NativeModelScalarCoordinates NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalTensorJet ActualTranslatedNormalAEPullback ActualTranslatedNormalCoreLimit
open ActualEndTensorCoreLimit ActualWeakCurvatureFirstJet ActualNormalJetGraphEstimate
open ActualElectricKernelProjection ActualElectricHilbertTimeL2
open KnotHolonomy.ContractRevision20261030
open ActualWeakEndProductEnergy
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence (nativeTensorCoefficient)
open Grid

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)

variable (hW : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
  (z0 : Circle)

include hAb z0 in
theorem physical_norm_summable :
    Summable (fun i : ℕ => lpNorm (actualWeakCurvatureNorm S hS u) 2
      (S.measure.restrict (actualPhysicalEndTimeBand S side
        (actualElectricNeighborPlateau S hS hW side i)))) := by
  apply ((electric_neighbors S hS hW hAb u z0 side).mul_left 2).congr
  intro i
  have he := congrArg ENNReal.toReal (curvature_band S hS hAb u z0 side
    (actualElectricNeighborPlateau S hS hW side i)
    (actualElectricNeighborPlateau_measurable S hS hW side i))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at he
  exact he.symm

include hQ hsub hend hAb z0 in
theorem translated_norm_summable
    (hthin : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val∈Q → |S.delta side*actualNormalEndBandTime S s z.val-actualAxisBandLevel S hS hW| ≤ 3/8)
    (phase : ℝ) (hphase : 0 ≤ phase) (hphase' : phase ≤ 1/2) :
    Summable (fun i : ℕ => lpNorm
      (actualTranslatedNormalTensor S side anchor (actualAxisBandShift S side phase i)
        (actualAxisBandShift_nonneg S hW side phase hphase i) q₀ s
        (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap))
      2 (volume.restrict Q)) := by
  have ht (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (hz : z.val∈Q) :
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val :=
    actualAxisBaseline_time_gt_one S hS hW side _ (hthin z hz)
  obtain ⟨C,hC,h⟩ := actualTranslatedCurvature_physical_restricted_L2_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht
  refine Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) ?_
    ((physical_norm_summable S hS side hW hAb u z0).mul_left C.toReal)
  intro i
  let J := actualElectricNeighborPlateau S hS hW side i
  let A := actualPhysicalEndTimeBand S side J
  have he := h hAb u (actualAxisBandShift S side phase i)
    (actualAxisBandShift_nonneg S hW side phase hphase i) A
    (actualPhysicalEndTimeBand_measurable S side J
      (actualElectricNeighborPlateau_measurable S hS hW side i))
    (fun z hz => actualTranslated_patch_mem_electric_neighbor_band S hS hW
      side anchor q₀ s phase hphase hphase' i z (hend z hz) (hthin z hz))
  have hn := ((actualWeakCurvatureNorm_memLp_two S hS hAb u).restrict A).eLpNorm_ne_top
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC.ne hn) he
  rw [ENNReal.toReal_mul] at hr
  exact hr

#print axioms physical_norm_summable
#print axioms translated_norm_summable
end Knot036.Bands
end
