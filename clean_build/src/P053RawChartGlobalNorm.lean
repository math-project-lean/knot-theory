import GeometryRawChartNorms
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
namespace P053.RawChartGlobalNorm
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] (B : NativeAdjointData A V)
  {q : ℕ} (Rq : NativeOrderedTensorData A V B q)
  (L : RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (χ ρ : A.Model → ℝ)
  (hχc : Continuous χ) (hχcompact : HasCompactSupport χ) (hχU : tsupport χ ⊆ A.domain i)
  (hχnonneg : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ K, χ x = 1)
  (hρ : ContinuousOn ρ (A.domain i)) (hρpos : ∀ x ∈ A.domain i, 0 < ρ x)
  (hmap : Measure.map (A.projection i)
    (NativeChartMeasure.coordinateMeasure A i (fun z => (A.order i : ℝ)⁻¹ * ρ z)) =
      μ.restrict (A.projection i '' A.domain i))

include hK hKU hχone hmap in
theorem physicalInsertion_global_norm (a : P038.RawChartCore.Stage Rq i K) :
    ‖P038.RawChartNorms.physicalInsertion B C hC hΓ g i q m Rq K
      χ ρ hχc hχcompact hχU hχnonneg hρ hρpos a‖ =
    ‖coreInsertion (RawStageDistribution.orderedForm L C g hC hΓ hCov μ Rq 1 m) a.val‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [P038.RawChartNorms.physicalInsertion_norm_sq,coreInsertion_norm_sq]
  change localJetPairing C g m i χ ρ volume a.val a.val =
    (1 : ℝ≥0∞).toReal * (RawAtlasScalarDescent.globalFiniteJetPreInner
      (R := Rq) L C g hC hΓ hCov m μ).inner a.val a.val
  rw [ENNReal.toReal_one,one_mul]
  exact (NativeChartMeasure.stage_global_eq_localJetPairing Rq L C g hC hΓ hCov m μ
    i K hK hKU ρ hρ (fun z hz => (hρpos z hz).le) hmap χ hχone a).symm

#print axioms physicalInsertion_global_norm
end P053.RawChartGlobalNorm
