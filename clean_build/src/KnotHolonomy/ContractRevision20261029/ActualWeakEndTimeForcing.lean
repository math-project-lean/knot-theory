import KnotHolonomy.ContractRevision20261029.ActualWeakEndBandTime
import KnotHolonomy.ContractRevision20261029.ProductL2SliceNorm
import KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionMetricL2

/-! A genuine L1_t(L2_x) scalar envelope for the Bianchi forcing of the
SAME original unweighted solution. Every input is an original admitted
geometric/profile/solution datum. The proof combines actual band L2
summability with the true end-profile time lengths and exact original
product measure. No actual evolution or spectral conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndTimeForcing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCore
open KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy
open KnotHolonomy.ContractRevision20261029.ActualWeakEndBandForcing
open KnotHolonomy.ContractRevision20261029.ActualWeakEndBandTime
open KnotHolonomy.ContractRevision20261029.ProductL2SliceNorm
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionMetricL2

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualWeakBianchiEnvelope_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    MemLp (actualWeakBianchiEnvelope S hS u) 2 S.measure :=
  (canonicalBackground_memLp_top S hS u.val).norm.mul
    (actualWeakCurvatureNorm_memLp_two S hS hAbelian u)

def actualWeakEndBianchiSliceNorm
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) (side : Bool) :
    Completion.PositiveTime → ℝ :=
  productSliceL2Norm (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualWeakBianchiEnvelope S hS u ∘ nativeProductEndPoint S.completion side)

theorem actualWeakEndBianchiSliceNorm_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualWeakEndBianchiSliceNorm S hS u side) 2 nativeEndTailTimeMeasure :=
  productSliceL2Norm_memLp_two _ _
    (actualWeakEnd_memLp S hS z0 side _ _ (actualWeakBianchiEnvelope_memLp_two S hS hAbelian u))

private theorem nativeEndTailTime_Iic_lt_top (T : ℝ) :
    nativeEndTailTimeMeasure ((Subtype.val : Completion.PositiveTime → ℝ) ⁻¹' Iic T) < ⊤ := by
  have he : nativeEndTailTimeMeasure ((Subtype.val : Completion.PositiveTime → ℝ) ⁻¹' Iic T) =
      (volume : Measure ℝ) (Ioc 1 T) := by
    calc
      _ = Measure.map (Subtype.val : Completion.PositiveTime → ℝ) nativeEndTailTimeMeasure (Iic T) :=
        (Measure.map_apply measurable_subtype_coe measurableSet_Iic).symm
      _ = ((volume : Measure ℝ).restrict (Ioi 1)) (Iic T) := by rw [nativeEndTailTimeMeasure_map]
      _ = _ := by
        rw [Measure.restrict_apply measurableSet_Iic]
        congr 1
        ext t
        simp only [mem_inter_iff,mem_Iic,mem_Ioi,mem_Ioc,and_comm]
  rw [he,Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

include hS hphi in
/-- The nonlinear Bianchi envelope is integrable in the true original
end time with values in the true original spatial L2 norm. The weight
is only used for already admitted auxiliary smooth bands. -/
theorem actualWeakEnd_bianchi_L1_time_L2_space
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (actualWeakEndBianchiSliceNorm S hS u side) nativeEndTailTimeMeasure := by
  let mu := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let eta := nativeEndTailTimeMeasure
  let c0 := actualBandStart S hS hphi
  let f := actualWeakBianchiEnvelope S hS u ∘ nativeProductEndPoint S.completion side
  let g (n : ℕ) := actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u (c0+n) ∘
    nativeProductEndPoint S.completion side
  let U (n : ℕ) := actualEndBandTimeWindow (delta := delta) side (c0+n)
  have hf : MemLp f 2 (mu.prod eta) :=
    actualWeakEnd_memLp S hS z0 side _ _ (actualWeakBianchiEnvelope_memLp_two S hS hAbelian u)
  have hG (n : ℕ) : MemLp
      (actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u (c0+n)) 2 S.measure :=
    actualBandBianchiEnvelope_memLp_two S hS hphi hAbelian u (c0+n)
      (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hg (n : ℕ) : MemLp (g n) 2 (mu.prod eta) :=
    actualWeakEnd_memLp S hS z0 side _ _ (hG n)
  have hgn (n : ℕ) : eLpNorm (g n) 2 (mu.prod eta) ≤
      eLpNorm (actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u (c0+n)) 2 S.measure := by
    have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
      hS.metric S.measure hS.volume z0 side
    change eLpNorm (_ ∘ nativeProductEndPoint S.completion side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ≤ _
    rw [eLpNorm_comp_measurePreserving (hG n).aestronglyMeasurable.restrict hmp]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hsum : Summable (fun n : ℕ => (eLpNorm (g n) 2 (mu.prod eta)).toReal) := by
    apply Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun n => (ENNReal.toReal_le_toReal (hg n).eLpNorm_ne_top (hG n).eLpNorm_ne_top).mpr (hgn n))
      (actualBandBianchiEnvelope_L2_norm_summable S hS hphi hAbelian u)
  let T := max 1 ((c0+max (delta false) (delta true)+2)/delta side)
  let W := (Subtype.val : Completion.PositiveTime → ℝ) ⁻¹' Iic T
  apply productSliceL2Norm_integrable_of_bands mu eta hf g hg U
    (fun n => actualEndBandTimeWindow_measurable side (c0+n))
    (ENNReal.ofReal (2/delta side)) ENNReal.ofReal_lt_top
    (fun n => actualEndBandTimeWindow_measure_le side (c0+n))
    (fun n => actualBandBianchiEnvelope_time_support S hS hphi u side (c0+n)) hsum
    W (measurable_subtype_coe measurableSet_Iic) (nativeEndTailTime_Iic_lt_top T)
  filter_upwards [nativeEndTailTime_gt_one] with t ht htw
  have hT : T < t.val := lt_of_not_ge htw
  have hlarge : c0+max (delta false) (delta true)+2 ≤ delta side*t.val := by
    have hd : 0 < delta side := hphi.1.2.2.1 side trivial
    have h := (le_max_right 1 ((c0+max (delta false) (delta true)+2)/delta side)).trans hT.le
    have hh := (div_le_iff₀ hd).mp h
    simpa only [mul_comm] using hh
  obtain ⟨n,hn⟩ := actualRegularBand_tail_plateau_cover S hphi side c0 t ht hlarge
  refine ⟨n,?_⟩
  intro x
  change actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u (c0+n)
    (nativeProductEndPoint S.completion side (x,t)) = _
  rw [actualBandBianchiEnvelope,hn x,one_mul]
  rfl

/-- The displayed time envelope is the actual spatial L2 norm on one
common full-measure set of original times, not a formal square-root proxy. -/
theorem actualWeakEndBianchiSliceNorm_eq_actual_L2_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      actualWeakEndBianchiSliceNorm S hS u side t =
        (eLpNorm (fun x => actualWeakBianchiEnvelope S hS u
          (nativeProductEndPoint S.completion side (x,t))) 2
          (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))).toReal :=
  productSliceL2Norm_eq_lpNorm_ae _ _
    (actualWeakEnd_memLp S hS z0 side _ _ (actualWeakBianchiEnvelope_memLp_two S hS hAbelian u))

#print axioms actualWeakEnd_bianchi_L1_time_L2_space
#print axioms actualWeakEndBianchiSliceNorm_eq_actual_L2_ae
end KnotHolonomy.ContractRevision20261029.ActualWeakEndTimeForcing
end
