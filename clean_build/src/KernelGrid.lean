import ElectricPlateaus
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Plateau summability of the original electric kernel projection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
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
open ActualRegularBandCutoff ActualRegularBandCore ActualWeakEndBandForcing ActualWeakEndBandTime
open ActualWeakEndProductEnergy ActualWeakEndFirstJetL2 ActualWeakEndTimeForcing
open ActualElectricNativeForcedEvolution ActualElectricOrthogonalEvolution ActualElectricHilbertTimeL2
open NativeClosedHessianKernelProjection NativeConeHilbertSeparable
open ActualSpatialQuadraticCurvature ActualElectricKernelProjection ActualWeakKernelBandForcing
open Grid NativeForcing

open private productL2Slice_memLp_norm productL2Slice_time_smul_ae
  eLpNorm_restrict_le_cutoff from ElectricPlateaus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hW : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
  (z0 : Circle) (side : Bool)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hAb in
private theorem spatialQuadratic_band_bound (i : ℕ) :
    let b := actualElectricForcingTimeBand S hS hW side i
    let Q := actualNativeSpatialQuadraticSliceHilbert S hS u z0 side
    MemLp (fun t => b t.val • Q t) 2 nativeEndTailTimeMeasure ∧
      lpNorm (fun t => b t.val • Q t) 2 nativeEndTailTimeMeasure ≤
        128 * lpNorm (actualBandKernelEnvelope S hS (delta := S.delta) (phi := S.weight) u
          (actualBandStart S hS hW + i)) 2 S.measure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  let μ := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let η := nativeEndTailTimeMeasure
  let b := actualElectricForcingTimeBand S hS hW side i
  let Q := actualNativeSpatialQuadratic S hS u.val z0 side
  let G := actualBandKernelEnvelope S hS (delta := S.delta) (phi := S.weight) u
    (actualBandStart S hS hW + i)
  let g := G ∘ nativeProductEndPoint S.completion side
  let f := fun p : NativeEndProduct K side => b p.2.val • Q p
  have hQ : MemLp Q 2 (μ.prod η) :=
    actualNativeSpatialQuadratic_memLp_two S hS hAb u z0 side
  have hG : MemLp G 2 S.measure :=
    actualBandKernelEnvelope_memLp_two S hS hW u _
      (le_add_of_nonneg_right (Nat.cast_nonneg i))
  have hg : MemLp g 2 (μ.prod η) := actualWeakEnd_memLp S hS z0 side _ _ hG
  have hb : Measurable (fun p : NativeEndProduct K side => b p.2.val) :=
    (actualElectricForcingTimeBand_contDiff S hS hW side i).continuous.measurable.comp
      (measurable_subtype_coe.comp measurable_snd)
  have hfm : AEStronglyMeasurable f (μ.prod η) :=
    hb.aestronglyMeasurable.smul hQ.aestronglyMeasurable
  have hTime : ∀ᵐ p ∂μ.prod η, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  have hDom : ∀ᵐ p ∂μ.prod η, ‖f p‖ ≤ 128 * ‖g p‖ := by
    filter_upwards [hTime] with p hp
    have hb0 := (actualElectricForcingTimeBand_range S hS hW side i p.2.val).1
    have hg0 : 0 ≤ g p := actualBandKernelEnvelope_nonneg S hS u _ _
    have hGpoint : g p = b p.2.val *
        actualWeakKernelEnvelope S hS u (nativeProductEndPoint S.completion side p) := by
      dsimp only [g, G, Function.comp_apply]
      rw [actualBandKernelEnvelope,
        actualElectricForcingTimeBand_product_end S hS hW side i p hp]
    have hQpoint : ‖Q p‖ ≤ 128 *
        actualWeakKernelEnvelope S hS u (nativeProductEndPoint S.completion side p) :=
      actualNativeSpatialQuadratic_norm_le S hS u.val z0 side p hp
    change ‖b p.2.val • Q p‖ ≤ 128 * ‖g p‖
    rw [norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg hg0, hGpoint]
    exact (mul_le_mul_of_nonneg_left hQpoint hb0).trans_eq (by ring)
  have hf : MemLp f 2 (μ.prod η) := by
    apply (hg.const_mul (128 : ℝ)).mono hfm
    filter_upwards [hDom] with p hp
    simpa only [norm_mul, show ‖(128 : ℝ)‖ = 128 by norm_num] using hp
  have hfg := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm hDom 2
  have hgG : eLpNorm g 2 (μ.prod η) ≤ eLpNorm G 2 S.measure := by
    have hp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
      hS.metric S.measure hS.volume z0 side
    change eLpNorm (_ ∘ nativeProductEndPoint S.completion side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ≤ _
    rw [eLpNorm_comp_measurePreserving hG.aestronglyMeasurable.restrict hp]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hBound := hfg.trans (_root_.mul_le_mul_right hgG (ENNReal.ofReal 128))
  obtain ⟨hSlice, hNorm⟩ := productL2Slice_memLp_norm μ η hf
  have hMul := productL2Slice_time_smul_ae μ η hQ (fun t => b t.val)
  have hBand : MemLp (fun t => b t.val • productL2Slice μ Q t) 2 η :=
    (memLp_congr_ae hMul).mp hSlice
  refine ⟨hBand, ?_⟩
  change (eLpNorm (fun t => b t.val • productL2Slice μ Q t) 2 η).toReal ≤ _
  rw [(eLpNorm_congr_ae hMul).symm.trans hNorm]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.ne) hBound
  simpa only [lpNorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 128)] using hr

include hAb in
theorem kernel_plateau :
    Summable (fun i : ℕ => lpNorm (actualNativeElectricKernelProjection S hS u z0 side)
      2 (nativeEndTailTimeMeasure.restrict (actualElectricForcingBandPlateau S hS hW side i))) := by
  let R := actualNativeElectricKernelProjection S hS u z0 side
  let Q := actualNativeSpatialQuadraticSliceHilbert S hS u z0 side
  have hElectric := (actualNativeElectricHilbert_fields_memLp_two S hS hAb u z0 side).1
  have hOrthogonal := (actualNativeElectricOrthogonal_fields_memLp_two S hS hAb u z0 side).1
  have hKernel : MemLp R 2 nativeEndTailTimeMeasure := by
    have he : actualNativeElectricSliceHilbert S hS u z0 side -
        actualNativeElectricOrthogonalComponent S hS u z0 side = R := by
      funext t
      change actualNativeElectricSliceHilbert S hS u z0 side t -
        (actualNativeElectricSliceHilbert S hS u z0 side t - R t) = R t
      exact sub_sub_cancel _ _
    rw [← he]
    exact hElectric.sub hOrthogonal
  have hDom : ∀ᵐ t ∂nativeEndTailTimeMeasure, ‖R t‖ ≤ ‖Q t‖ := by
    filter_upwards [actualNativeElectricKernelProjection_eq_quadratic_ae S hS hAb u z0 side]
      with t ht
    have hProj := nativeClosedHessianKernelProjection_norm_le (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2 (Q t)
    change ‖actualNativeElectricKernelProjection S hS u z0 side t‖ ≤ ‖Q t‖
    rw [ht]
    cases side <;> simpa [norm_smul, Q] using hProj
  have hEnvelope := actualBandKernelEnvelope_L2_norm_summable S hS hW u
  apply Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) _ (hEnvelope.mul_left 128)
  intro i
  let A := actualElectricForcingBandPlateau S hS hW side i
  let b := actualElectricForcingTimeBand S hS hW side i
  have hProjection :
      eLpNorm R 2 (nativeEndTailTimeMeasure.restrict A) ≤
        eLpNorm Q 2 (nativeEndTailTimeMeasure.restrict A) :=
    eLpNorm_mono_ae (hKernel.restrict A).aestronglyMeasurable
      (ae_mono Measure.restrict_le_self hDom)
  have hCut :
      eLpNorm Q 2 (nativeEndTailTimeMeasure.restrict A) ≤
        eLpNorm (fun t => b t.val • Q t) 2 nativeEndTailTimeMeasure :=
    eLpNorm_restrict_le_cutoff nativeEndTailTimeMeasure Q (fun t => b t.val) A
      (actualElectricForcingBandPlateau_measurable S hS hW side i)
      (actualElectricForcingBandPlateau_one S hS hW side i)
  obtain ⟨hBand, hBound⟩ := spatialQuadratic_band_bound S hS hW hAb u z0 side i
  exact (ENNReal.toReal_mono hBand.ne (hProjection.trans hCut)).trans hBound

#print axioms kernel_plateau

end Knot036.Bands
end
