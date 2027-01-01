import P053RawMixedChartPairing
import P053ChartDensityIntegral
import P053RawStageDistribution

/-! Exact original global order-zero pairing with one compact chart test.
Only the actual chart pushforward formula is used; no localization duality
or norm comparison is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion
namespace P053.RawPhysicalChartPairing
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
  (Lift : RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ j, ContDiffOn ℝ ∞ (C.coefficient j) (A.domain j))
  (hΓ : ∀ j, ContDiffOn ℝ ∞ (C.christoffel j) (A.domain j))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (hmap : Measure.map (A.projection i) (DeckPhysicalMeasure.chartMeasure A g i) =
    μ.restrict (A.projection i '' A.domain i))

include hK hKU hmap in
 theorem ordered {q : ℕ} (Rq : NativeOrderedTensorData A V B q)
    (a : NativeCompactCore.Core A (fun j => NativeOrdered A.dimension q (V j)) Rq.toNativeLinearTransport)
    (b : P038.RawChartCore.Stage Rq i K) :
    (RawStageDistribution.orderedForm Lift C g hC hΓ hCov μ Rq 1 0).inner a b.val =
      ∫ z, DeckPhysicalPairing.orderedPairingCLM A V g i z q (a.val i z) (b.val.val i z)
        ∂DeckPhysicalMeasure.chartMeasure A g i := by
  change (1 : ℝ≥0∞).toReal *
    (RawAtlasScalarDescent.globalFiniteJetPreInner (R := Rq) Lift C g hC hΓ hCov 0 μ).inner a b.val = _
  rw [ENNReal.toReal_one,one_mul]
  rw [RawMixedChartPairing.global_mixed_eq_chart Rq Lift C g hC hΓ hCov 0 μ i K hK hKU
    (DeckPhysicalMeasure.density A g i) (DeckPhysicalMeasure.density_continuous A g i)
    (fun z _ => DeckPhysicalMeasure.density_nonneg A g i z) hmap]
  rw [DeckPhysicalMeasure.integral_chartMeasure A g i]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (A.domain_open i).measurableSet] with z hz
  rw [DeckPhysicalPairing.orderedPairingCLM_eq A V g i z q hz]
  simp only [nativeJetPairing,Nat.zero_add,Finset.sum_range_one,orderedCovariantTensorJet_zero]

variable (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
local instance sdAdd : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance targetAdd : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance

include hK hKU hmap in
 theorem genuine_target (a : ActualNativeCores.Target A V B Ra H R0)
    (b : P038.TargetChartCore.Stage R0 Ra R2 H i K) :
    (RawStageDistribution.targetForm Lift C g hC hΓ hCov μ R0 Ra R2 H 1 0).inner a b.val =
      ∫ z, DeckPhysicalPairing.genuineTargetPairingCLM A V g i z
        (a.1.val i z,a.2.val.val i z)
        (P038.TargetChartCore.nativeField R0 Ra R2 H i K b z)
        ∂DeckPhysicalMeasure.chartMeasure A g i := by
  let a2 := P038.TargetChartCore.orderedPart Ra R2 H a.2
  let b0 := P038.TargetChartCore.scalarStage R0 Ra R2 H i K b
  let b2 := P038.TargetChartCore.tensorStage R0 Ra R2 H i K b
  let F0 := RawAtlasScalarDescent.globalJetPairingField (R := R0) Lift C g hC hΓ hCov 0 μ a.1 b0.val
  let F2 := RawAtlasScalarDescent.globalJetPairingField (R := R2) Lift C g hC hΓ hCov 0 μ a2 b2.val
  have hF0 := RawAtlasScalarDescent.globalJetPairingField_spec Lift C g hC hΓ hCov 0 μ a.1 b0.val
  have hF2 := RawAtlasScalarDescent.globalJetPairingField_spec Lift C g hC hΓ hCov 0 μ a2 b2.val
  have hs0 := RawMixedChartPairing.mixed_field_support R0 Lift C g hC hΓ hCov 0 μ i K hK hKU a.1 b0
  have hs2 := RawMixedChartPairing.mixed_field_support R2 Lift C g hC hΓ hCov 0 μ i K hK hKU a2 b2
  have hzero (p : M) (hp : p ∉ A.projection i '' A.domain i) : F0 p+(1/2 : ℝ)*F2 p = 0 := by
    have h0 : F0 p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hp ((Set.image_mono hKU) (hs0 hh)))
    have h2 : F2 p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hp ((Set.image_mono hKU) (hs2 hh)))
    rw [h0,h2,mul_zero,add_zero]
  change (1 : ℝ≥0∞).toReal * (∫ p, F0 p ∂μ) +
    (1/2 : ℝ)*((1 : ℝ≥0∞).toReal * (∫ p, F2 p ∂μ)) = _
  simp only [ENNReal.toReal_one,one_mul]
  rw [← integral_const_mul,← integral_add hF0.2.2.1 (hF2.2.2.1.const_mul (1/2 : ℝ))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [NativeChartMeasure.integral_of_pushforward A i μ (DeckPhysicalMeasure.density A g i)
    (DeckPhysicalMeasure.density_continuous A g i)
    (fun z _ => DeckPhysicalMeasure.density_nonneg A g i z) hmap
    (fun p => F0 p+(1/2 : ℝ)*F2 p) (hF0.1.add (continuous_const.mul hF2.1))]
  rw [DeckPhysicalMeasure.integral_chartMeasure A g i]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (A.domain_open i).measurableSet] with z hz
  rw [DeckPhysicalPairing.genuineTargetPairingCLM_eq A V g i z hz]
  have h0 := RawAtlasScalarDescent.globalJetPairingField_read Lift C g hC hΓ hCov 0 μ a.1 b0.val i z hz
  have h2 := RawAtlasScalarDescent.globalJetPairingField_read Lift C g hC hΓ hCov 0 μ a2 b2.val i z hz
  change F0 (A.projection i z) = _ at h0
  change F2 (A.projection i z) = _ at h2
  rw [h0,h2]
  simp only [nativeJetPairing,Nat.zero_add,Finset.sum_range_one,orderedCovariantTensorJet_zero]
  rfl

#print axioms ordered
#print axioms genuine_target
end P053.RawPhysicalChartPairing
