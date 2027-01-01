import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02SupportedCoefficientIntegrable
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {X : Type*} [TopologicalSpace X]

def chartTrace (e : OpenPartialHomeomorph X E) (w : X → ℝ) (a : E → ℂ) : ℂ :=
  ∫ z, chartSupportedCoefficient e w a z ∂volume

theorem chartTrace_weight_refinement {ι : Type*} [Fintype ι]
    (e : OpenPartialHomeomorph X E) (p : X → ℝ) (q : ι → X → ℝ) (a : E → ℂ)
    (hcover : ∀ z ∈ e.target, a z ≠ 0 → ∑ i, q i (e.symm z) = 1)
    (hint : ∀ i, Integrable (chartSupportedCoefficient e (p * q i) a) volume) :
    chartTrace e p a = ∑ i, chartTrace e (p * q i) a := by
  classical
  have he : chartSupportedCoefficient e p a = fun z =>
      ∑ i, chartSupportedCoefficient e (p * q i) a z := by
    funext z
    by_cases hz : z ∈ e.target
    · simp only [chartSupportedCoefficient,indicator_of_mem hz,Pi.mul_apply]
      by_cases ha : a z = 0
      · simp [ha]
      · rw [← Finset.sum_smul,← Finset.mul_sum,hcover z hz ha,mul_one]
    · simp [chartSupportedCoefficient,indicator_of_notMem hz]
  simp only [chartTrace, he]
  exact integral_finsetSum _ (fun i _ => hint i)

theorem chartTrace_add (e : OpenPartialHomeomorph X E) (w : X → ℝ) (a b : E → ℂ)
    (ha : Integrable (chartSupportedCoefficient e w a) volume)
    (hb : Integrable (chartSupportedCoefficient e w b) volume) :
    chartTrace e w (a+b) = chartTrace e w a + chartTrace e w b := by
  have h : chartSupportedCoefficient e w (a+b) = chartSupportedCoefficient e w a + chartSupportedCoefficient e w b := by
    funext z
    by_cases hz : z ∈ e.target
    · simp [chartSupportedCoefficient,indicator_of_mem hz, smul_add]
    · simp [chartSupportedCoefficient,indicator_of_notMem hz]
  unfold chartTrace
  rw [h]
  exact integral_add ha hb

theorem chartTrace_complex_smul (e : OpenPartialHomeomorph X E) (w : X → ℝ) (c : ℂ) (a : E → ℂ) :
    chartTrace e w (c • a) = c • chartTrace e w a := by
  have h : chartSupportedCoefficient e w (c • a) = c • chartSupportedCoefficient e w a := by
    funext z
    by_cases hz : z ∈ e.target
    · simp only [chartSupportedCoefficient,indicator_of_mem hz,Pi.smul_apply]
      exact smul_comm _ _ _
    · simp [chartSupportedCoefficient,indicator_of_notMem hz]
  unfold chartTrace
  rw [h]
  exact integral_smul c _

/-- Interleaving two finite subordinate partitions reduces independence
to genuine local chart change on the compact support of each pair weight. -/
theorem finiteChartTrace_two_partitions {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → OpenPartialHomeomorph X E) (f : κ → OpenPartialHomeomorph X E)
    (p : ι → X → ℝ) (q : κ → X → ℝ) (a : ι → E → ℂ) (b : κ → E → ℂ)
    (hq : ∀ i z, z ∈ (e i).target → a i z ≠ 0 → ∑ j, q j ((e i).symm z) = 1)
    (hp : ∀ j z, z ∈ (f j).target → b j z ≠ 0 → ∑ i, p i ((f j).symm z) = 1)
    (hIe : ∀ i j, Integrable (chartSupportedCoefficient (e i) (p i * q j) (a i)) volume)
    (hIf : ∀ j i, Integrable (chartSupportedCoefficient (f j) (q j * p i) (b j)) volume)
    (hT : ∀ i j, chartTrace (e i) (p i * q j) (a i) = chartTrace (f j) (q j * p i) (b j)) :
    (∑ i, chartTrace (e i) (p i) (a i)) = ∑ j, chartTrace (f j) (q j) (b j) := by
  calc
    _ = ∑ i, ∑ j, chartTrace (e i) (p i * q j) (a i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact chartTrace_weight_refinement (e i) (p i) q (a i) (hq i) (hIe i)
    _ = ∑ j, ∑ i, chartTrace (f j) (q j * p i) (b j) := by
      simp_rw [hT]; exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (chartTrace_weight_refinement (f j) (q j) p (b j) (hp j) (hIf j)).symm

#print axioms finiteChartTrace_two_partitions
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
