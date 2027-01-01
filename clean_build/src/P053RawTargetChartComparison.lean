import P053RawTargetGlobalNorm

/-! The original scalar plus genuine self-dual finite-jet norm controls
its exact chart graph, with the factor one-half on ordered two-slots.
The chart-measure and compact coefficient producers are reused verbatim. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion
namespace P053.RawTargetChartComparison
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
  (χ ρ : A.Model → ℝ)
  (hχc : Continuous χ) (hχcompact : HasCompactSupport χ) (hχU : tsupport χ ⊆ A.domain i)
  (hχnonneg : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ K, χ x = 1)
  (hρ : ContinuousOn ρ (A.domain i)) (hρpos : ∀ x ∈ A.domain i, 0 < ρ x)
  (hmap : Measure.map (A.projection i)
    (NativeChartMeasure.coordinateMeasure A i (fun z => (A.order i : ℝ)⁻¹ * ρ z)) =
      μ.restrict (A.projection i '' A.domain i))
variable (rank : ℕ)
  (coords : P038.TargetCoefficientEnergy.Fibre A.dimension (V i) ≃L[ℝ] NativeE rank)
local instance sdBase : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance tBase : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance


local notation "J" => fun s : P038.TargetChartCore.Stage R0 Ra R2 H i K =>
  coreInsertion (RawStageDistribution.targetForm L C g hC hΓ hCov μ R0 Ra R2 H 1 m) s.val
local notation "T" => P038.TargetChartCore.graph R0 Ra R2 H i K hK hKU coords m
local notation "s0" => P038.TargetChartCore.scalarStage R0 Ra R2 H i K
local notation "s2" => P038.TargetChartCore.tensorStage R0 Ra R2 H i K

include hχc hχcompact hχU hχnonneg hχone hρ hρpos hmap in
theorem raw_two_sided : ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧
    ∀ s : P038.TargetChartCore.Stage R0 Ra R2 H i K,
      ‖T s‖ ≤ Fwd*‖J s‖ ∧ ‖J s‖ ≤ Rev*‖T s‖ := by
  obtain ⟨F,G,hF,hG,hb⟩ := P038.TargetChartNorms.core_energy_two_sided
    B R0 Ra R2 H C hC hΓ g i rank m K hK hKU coords χ ρ
    hχc hχcompact hχU hχnonneg hχone hρ hρpos
  apply P038.NormSquareBounds.transfer J T (fun s => ‖J s‖^2) (fun _ => rfl)
  refine ⟨2*F,G,mul_pos (by norm_num) hF,hG,?_⟩
  intro s
  have h0 := localJetPairing_nonneg C g m i χ ρ volume hχnonneg
    (fun z hz => (hρpos z hz).le) (s0 s).val
  have h2 := localJetPairing_nonneg C g m i χ ρ volume hχnonneg
    (fun z hz => (hρpos z hz).le) (s2 s).val
  have hsum := RawTargetGlobalNorm.physicalInsertion_norm_sq
    B R0 Ra R2 H L C g hC hΓ hCov m μ i K hK hKU χ ρ hχone hρ hρpos hmap s
  have hf := (hb s).1
  have hg := (hb s).2
  dsimp [P038.TargetChartNorms.physicalEnergy] at hf hg
  have hsumF := congrArg (fun v : ℝ => F * v) hsum
  have hF0 := mul_nonneg hF.le h0
  constructor <;> nlinarith

#print axioms raw_two_sided
end P053.RawTargetChartComparison
