import KnotHolonomy.ContractRevision20261029.ActualEndTensorReadout
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Genuine original smooth-core limits in the actual end frame. The
limit's vector measurability is derived from an actual AE-convergent
subsequence of the NEW physical coefficient arrays. No measurability of
an older selected coefficient frame is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualEndTensorCoreLimit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualWeakEndProductEnergy ActualWeakEndBandTime

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem actualEndTensorComponent_aestronglyMeasurable_of_limit
    {r : ℕ} (sequence : ℕ → CovariantTensor S.bundle r) (T : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4)
    (hs : ∀ N, Continuous (actualEndTensorComponent S (sequence N) z0 side index))
    (hconv : Tendsto (fun N => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence N) -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure)
      atTop (𝓝 0)) :
    AEStronglyMeasurable (actualEndTensorComponent S T z0 side index)
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  obtain ⟨ns,hns,hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hconv).exists_seq_tendsto_ae
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have hp := hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae hpoint)
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hs (ns N)).aestronglyMeasurable)
  filter_upwards [hp,ht] with p hpointp htp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : Tendsto (fun N => ((4^r : ℕ) : ℝ) *
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence (ns N))
          (nativeProductEndPoint S.completion side p) -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
          (nativeProductEndPoint S.completion side p)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hpointp).const_mul (((4^r : ℕ) : ℝ))
  exact squeeze_zero (fun _ => norm_nonneg _) (fun N =>
    actualEndTensorComponent_sub_norm_le S hS (sequence (ns N)) T z0 side index p htp) hb

/-- The literal original zero jet converges to the specified physical
tensor, using the SAME whole-jet core sequence. -/
theorem originalPhysical_core_zero_tendsto (r k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k)
    (T : CovariantTensor S.bundle r)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (fun _ => 1) v T)
    (b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k)
    (hb : Tendsto (fun N => jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (b N)) atTop (𝓝 v.val)) :
    Tendsto (fun N => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (b N).val.val -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure)
      atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have ha : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T =ᵐ[S.measure]
      (v.val 0 : ASDGeometry.Complement S.completion → _) := by
    filter_upwards [hT] with q hq
    simpa only [nativeTensorCoefficient,zeroJet,one_smul] using hq
  have hc := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint r k b v.val hb 0
  apply hc.congr
  intro N
  simp only [Fin.val_zero]
  rw [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint (b N).val.val]
  exact eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub ha.symm)

/-- Actual physical realization itself gives the NEW coefficient L2;
there is no separately requested global energy or measurable old frame. -/
theorem originalPhysical_coefficient_memLp_two (r k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k)
    (T : CovariantTensor S.bundle r)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (fun _ => 1) v T) :
    MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure := by
  have ha : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T =ᵐ[S.measure]
      (v.val 0 : ASDGeometry.Complement S.completion → _) := by
    filter_upwards [hT] with q hq
    simpa only [nativeTensorCoefficient,zeroJet,one_smul] using hq
  have hm : MemLp (v.val 0 : ASDGeometry.Complement S.completion → _) 2 S.measure :=
    Lp.memLp (v.val 0)
  exact (memLp_congr_ae ha).mpr hm

include hS in
/-- Every actual physical tensor already realized in the original core
completion has genuine vector L2 in every literal product-frame slot. -/
theorem originalPhysical_endTensorComponent_memLp_two (r k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k)
    (T : CovariantTensor S.bundle r)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (fun _ => 1) v T)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4) :
    MemLp (actualEndTensorComponent S T z0 side index) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  obtain ⟨b,hb⟩ := sobolev_core_sequence S r k v
  have hs (N : ℕ) := actualEndTensorComponent_continuous S hS (b N).val.val
    (b N).val.property.1 z0 side index
  have hc := originalPhysical_core_zero_tendsto S r k v T hT b hb
  have hm := actualEndTensorComponent_aestronglyMeasurable_of_limit S hS
    (fun N => (b N).val.val) T z0 side index hs hc
  have hf := actualWeakEnd_memLp S hS z0 side _ _
    (originalPhysical_coefficient_memLp_two S r k v T hT).norm
  apply (hf.const_mul (((4^r : ℕ) : ℝ))).of_le hm
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ht] with p hp
  exact (actualEndTensorComponent_norm_le S hS T z0 side index p hp).trans (le_abs_self _)

#print axioms actualEndTensorComponent_aestronglyMeasurable_of_limit
#print axioms originalPhysical_endTensorComponent_memLp_two
end KnotHolonomy.ContractRevision20261029.ActualEndTensorCoreLimit
end
