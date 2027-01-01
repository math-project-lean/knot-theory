import GeometryTargetChartCore
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function MeasureTheory
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets
namespace P038.SingleChartWeights
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  [Fintype A.Chart]

def single (i : A.Chart) (χ : A.Model → ℝ) (j : A.Chart) (x : A.Model) : ℝ :=
  by
  classical
  exact if j = i then χ x else 0

theorem continuous (i : A.Chart) (χ : A.Model → ℝ) (hχ : Continuous χ) (j : A.Chart) :
    Continuous (single i χ j) := by
  classical
  change Continuous (fun x => if j = i then χ x else 0)
  by_cases h : j = i
  · simpa [single,h] using hχ
  · simpa [single,h] using (continuous_const : Continuous (fun _ : A.Model => (0:ℝ)))

theorem compact (i : A.Chart) (χ : A.Model → ℝ) (hχ : HasCompactSupport χ) (j : A.Chart) :
    HasCompactSupport (single i χ j) := by
  classical
  change HasCompactSupport (fun x => if j = i then χ x else 0)
  by_cases h : j = i
  · simpa [single,h] using hχ
  · simp only [if_neg h]
    exact HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)

theorem support_subset (i : A.Chart) (χ : A.Model → ℝ) (hχ : tsupport χ ⊆ A.domain i) (j : A.Chart) :
    tsupport (single i χ j) ⊆ A.domain j := by
  classical
  change tsupport (fun x => if j = i then χ x else 0) ⊆ A.domain j
  by_cases h : j = i
  · subst j; simpa [single] using hχ
  · simp [single,h]

theorem nonneg (i : A.Chart) (χ : A.Model → ℝ) (hχ : ∀ x, 0 ≤ χ x) (j : A.Chart) (x : A.Model) :
    0 ≤ single i χ j x := by
  classical
  by_cases h : j = i
  · simpa [single,h] using hχ x
  · simp [single,h]

variable [T2Space M]
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Adj : NativeAdjointData A V} {q : ℕ} {Rq : NativeOrderedTensorData A V Adj q}

theorem local_sum (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    (i : A.Chart) (χ : A.Model → ℝ) (ρ : A.Chart → A.Model → ℝ)
    (s t : NativeCompactCore.Core A (fun j => NativeOrdered A.dimension q (V j)) Rq.toNativeLinearTransport) :
    (∑ j : A.Chart, localJetPairing C g m j (single i χ j) (ρ j) volume s t) =
      localJetPairing C g m i χ (ρ i) volume s t := by
  classical
  have h (j : A.Chart) : localJetPairing C g m j (single i χ j) (ρ j) volume s t =
      if j = i then localJetPairing C g m i χ (ρ i) volume s t else 0 := by
    by_cases hj : j = i
    · subst j
      simp only [ite_true]
      congr 1
      funext x
      simp [single]
    · simp only [if_neg hj]
      simp [single,hj,localJetPairing,localizedChartEnergy]
  simp_rw [h]
  simp
end P038.SingleChartWeights
