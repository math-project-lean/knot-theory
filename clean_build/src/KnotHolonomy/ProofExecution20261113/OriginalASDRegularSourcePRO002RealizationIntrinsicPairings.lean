import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- The zero row in exactly the original physical CFC readout. -/
def originalZeroRead (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) :
    ASDGeometry.Complement S.completion →
      CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact fun q => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis (T q)

theorem originalZeroRead_add (p : ℕ) (T U : ASDAdjoint.CovariantTensor S.bundle p)
    (q : ASDGeometry.Complement S.completion) :
    originalZeroRead S p (T + U) q =
      originalZeroRead S p T q + originalZeroRead S p U q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact (CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis).map_add (T q) (U q)

theorem originalZeroRead_eq_zero_weightedJet (p : ℕ)
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    originalZeroRead S p T q =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0 q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact (actual_original_native_zero_jet_readout S p T q).symm

/-- Only the intrinsic norm is used here. The original preferred readout itself
is not assumed continuous or measurable. -/
theorem originalZeroRead_norm_continuous (p : ℕ)
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : actualOriginalNativeSmoothPredicate S p T) :
    Continuous (fun q => ‖originalZeroRead S p T q‖) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have h := actual_original_native_smooth_jet_norm_continuous S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint
    ASDDomains.coefficientBasis T hT 0
  apply h.congr
  intro q
  exact congrArg norm (originalZeroRead_eq_zero_weightedJet S p T q).symm

/-- Polarization supplies the scalar pairing of two smooth original readouts,
even when their chosen coordinate vectors have not been proved measurable. -/
theorem same_original_smooth_zero_readout_pairing_is_continuous (p : ℕ)
    (T U : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : actualOriginalNativeSmoothPredicate S p T)
    (hU : actualOriginalNativeSmoothPredicate S p U) :
    Continuous (fun q => inner ℝ (originalZeroRead S p T q)
      (originalZeroRead S p U q)) := by
  have hTn := originalZeroRead_norm_continuous S p T hT
  have hUn := originalZeroRead_norm_continuous S p U hU
  have hTUn := originalZeroRead_norm_continuous S p (T + U)
    (actual_original_native_smooth_add S p T U hT hU)
  have hpol := (((hTUn.mul hTUn).sub (hTn.mul hTn)).sub (hUn.mul hUn)).div_const 2
  apply hpol.congr
  intro q
  change (‖originalZeroRead S p (T + U) q‖ * ‖originalZeroRead S p (T + U) q‖ -
    ‖originalZeroRead S p T q‖ * ‖originalZeroRead S p T q‖ -
      ‖originalZeroRead S p U q‖ * ‖originalZeroRead S p U q‖) / 2 = _
  rw [originalZeroRead_add]
  exact (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (originalZeroRead S p T q) (originalZeroRead S p U q)).symm

abbrev OriginalLowTargetValue := WithLp 2
  (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0 ×
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0)

def originalLowTargetRead (T0 : ASDAdjoint.CovariantTensor S.bundle 0)
    (T2 : ASDAdjoint.CovariantTensor S.bundle 2) :
    ASDGeometry.Complement S.completion → OriginalLowTargetValue :=
  fun q => WithLp.toLp 2 (originalZeroRead S 0 T0 q, originalZeroRead S 2 T2 q)

/-- The original scalar plus rank-two smooth readout pairs continuously with
every other such readout, in the same full physical target coordinates. -/
theorem same_original_smooth_low_target_pairing_is_continuous
    (T0 U0 : ASDAdjoint.CovariantTensor S.bundle 0)
    (T2 U2 : ASDAdjoint.CovariantTensor S.bundle 2)
    (hT0 : actualOriginalNativeSmoothPredicate S 0 T0)
    (hU0 : actualOriginalNativeSmoothPredicate S 0 U0)
    (hT2 : actualOriginalNativeSmoothPredicate S 2 T2)
    (hU2 : actualOriginalNativeSmoothPredicate S 2 U2) :
    Continuous (fun q => inner ℝ (originalLowTargetRead S T0 T2 q)
      (originalLowTargetRead S U0 U2 q)) := by
  change Continuous (fun q =>
    inner ℝ (originalZeroRead S 0 T0 q) (originalZeroRead S 0 U0 q) +
      inner ℝ (originalZeroRead S 2 T2 q) (originalZeroRead S 2 U2 q))
  exact (same_original_smooth_zero_readout_pairing_is_continuous S 0 T0 U0 hT0 hU0).add
    (same_original_smooth_zero_readout_pairing_is_continuous S 2 T2 U2 hT2 hU2)

/-- This is the actual-core pairing premise used by the unchanged TY1/IY
closure argument. Both L2 rows are the original native jetMap representatives. -/
theorem same_original_smooth_low_target_pairs_measurably_with_actual_core
    (T0 : ASDAdjoint.CovariantTensor S.bundle 0)
    (T2 : ASDAdjoint.CovariantTensor S.bundle 2)
    (hT0 : actualOriginalNativeSmoothPredicate S 0 T0)
    (hT2 : actualOriginalNativeSmoothPredicate S 2 T2) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ y : ASDLinearization.TargetSpace S.measure 1,
      y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 →
      AEStronglyMeasurable (fun q => inner ℝ (originalLowTargetRead S T0 T2 q)
        (WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q))) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro y hy
  obtain ⟨b0, b2, F, rfl, hF⟩ := hy
  have h0 : (fun q =>
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0 b0) 0 q) =ᵐ[S.measure]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b0.val.val 0 :=
    (b0.val.property.2 (0 : Fin 1)).coeFn_toLp
  have h2 : (fun q =>
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 0 b2) 0 q) =ᵐ[S.measure]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b2.val.val 0 :=
    (b2.val.property.2 (0 : Fin 1)).coeFn_toLp
  have hc := same_original_smooth_low_target_pairing_is_continuous S
    T0 b0.val.val T2 b2.val.val hT0 b0.val.property.1 hT2 b2.val.property.1
  apply hc.aestronglyMeasurable.congr
  filter_upwards [h0, h2] with q hq0 hq2
  change inner ℝ (originalLowTargetRead S T0 T2 q)
      (originalLowTargetRead S b0.val.val b2.val.val q) =
    inner ℝ (originalLowTargetRead S T0 T2 q)
      (WithLp.toLp 2
        ((ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 0 b0) 0 q,
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 0 b2) 0 q))
  rw [hq0, hq2]
  dsimp only [originalLowTargetRead]
  simp only [originalZeroRead_eq_zero_weightedJet]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
