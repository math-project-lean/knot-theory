import GeometryTargetPhysicalNorms
import P053NativeChartMeasure
import P053RawStageDistribution

/-! Exact equality of the unchanged one-chart finite native norm and
its original global physical norm, derived from the actual chart measure law. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion
namespace P053.RawTargetGlobalNorm
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] (B : NativeAdjointData A V)
  (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
  (L : RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (χ ρ : A.Model → ℝ) (hχone : ∀ x ∈ K, χ x = 1)
  (hρ : ContinuousOn ρ (A.domain i)) (hρpos : ∀ x ∈ A.domain i, 0 < ρ x)
  (hmap : Measure.map (A.projection i)
    (NativeChartMeasure.coordinateMeasure A i (fun z => (A.order i : ℝ)⁻¹ * ρ z)) =
      μ.restrict (A.projection i '' A.domain i))
local instance sdBase : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance tBase : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance

include hK hKU hχone hρ hρpos hmap in
theorem physicalInsertion_norm_sq (s : P038.TargetChartCore.Stage R0 Ra R2 H i K) :
    ‖coreInsertion (RawStageDistribution.targetForm L C g hC hΓ hCov μ R0 Ra R2 H 1 m) s.val‖^2 =
      localJetPairing C g m i χ ρ volume
        (P038.TargetChartCore.scalarStage R0 Ra R2 H i K s).val
        (P038.TargetChartCore.scalarStage R0 Ra R2 H i K s).val +
      (1/2 : ℝ) * localJetPairing C g m i χ ρ volume
        (P038.TargetChartCore.tensorStage R0 Ra R2 H i K s).val
        (P038.TargetChartCore.tensorStage R0 Ra R2 H i K s).val := by
  rw [coreInsertion_norm_sq]
  let s0 := P038.TargetChartCore.scalarStage R0 Ra R2 H i K s
  let s2 := P038.TargetChartCore.tensorStage R0 Ra R2 H i K s
  change (1 : ℝ≥0∞).toReal *
    (RawAtlasScalarDescent.globalFiniteJetPreInner (R := R0) L C g hC hΓ hCov m μ).inner s0.val s0.val +
    (1/2 : ℝ) * ((1 : ℝ≥0∞).toReal *
      (RawAtlasScalarDescent.globalFiniteJetPreInner (R := R2) L C g hC hΓ hCov m μ).inner s2.val s2.val) = _
  simp only [ENNReal.toReal_one,one_mul]
  rw [NativeChartMeasure.stage_global_eq_localJetPairing R0 L C g hC hΓ hCov m μ
    i K hK hKU ρ hρ (fun z hz => (hρpos z hz).le) hmap χ hχone s0,
    NativeChartMeasure.stage_global_eq_localJetPairing R2 L C g hC hΓ hCov m μ
    i K hK hKU ρ hρ (fun z hz => (hρpos z hz).le) hmap χ hχone s2]

#print axioms physicalInsertion_norm_sq
end P053.RawTargetGlobalNorm
