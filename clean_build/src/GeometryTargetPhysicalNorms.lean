import GeometryTargetChartNorms
import GeometrySingleChartWeights
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeEuclideanL2 NativeSobolevCompletion
namespace P038.TargetPhysicalNorms
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M} [Fintype A.Chart]
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (Adj : NativeAdjointData A V)
  (R0 : NativeOrderedTensorData A V Adj 0) (Ra : NativeAlternatingTensorData A V Adj 2)
  (R2 : NativeOrderedTensorData A V Adj 2) (H : NativeHodgeTwoData A V)
  (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (g : NativeMetricData A) (i : A.Chart) (m : ℕ)
  (χ : A.Model → ℝ) (ρ : A.Chart → A.Model → ℝ)
  (hχc : Continuous χ) (hχcompact : HasCompactSupport χ) (hχU : tsupport χ ⊆ A.domain i)
  (hχnonneg : ∀ x, 0 ≤ χ x)
  (hρ : ∀ j, ContinuousOn (ρ j) (A.domain j))
  (hρnonneg : ∀ j x, x ∈ A.domain j → 0 ≤ ρ j x)

def form : PreInnerProductSpace.Core ℝ (ActualNativeCores.Target A V Adj Ra H R0) :=
  finiteNativeTargetPreInner R0 Ra R2 H C g m id
    (SingleChartWeights.single i χ) ρ (fun _ => volume) hC hΓ
    (SingleChartWeights.continuous i χ hχc) (SingleChartWeights.compact i χ hχcompact)
    (SingleChartWeights.support_subset i χ hχU) hρ
    (SingleChartWeights.nonneg i χ hχnonneg) hρnonneg

theorem core_norm_sq (s : ActualNativeCores.Target A V Adj Ra H R0) :
    ‖coreInsertion (form Adj R0 Ra R2 H C hC hΓ g i m χ ρ hχc hχcompact hχU hχnonneg hρ hρnonneg) s‖^2 =
      localJetPairing C g m i χ (ρ i) volume s.1 s.1 +
      localJetPairing C g m i χ (ρ i) volume
        (P038.TargetChartCore.orderedPart Ra R2 H s.2) (P038.TargetChartCore.orderedPart Ra R2 H s.2) := by
  rw [coreInsertion_norm_sq]
  change (∑ j : A.Chart, localJetPairing C g m j (SingleChartWeights.single i χ j) (ρ j) volume s.1 s.1) +
    (∑ j : A.Chart, localJetPairing C g m j (SingleChartWeights.single i χ j) (ρ j) volume
      (P038.TargetChartCore.orderedPart Ra R2 H s.2) (P038.TargetChartCore.orderedPart Ra R2 H s.2)) = _
  rw [SingleChartWeights.local_sum,SingleChartWeights.local_sum]

end P038.TargetPhysicalNorms
namespace P038.NormSquareBounds
variable {D X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  (J : D → X) (T : D → Y) (E : D → ℝ)

theorem transfer (hJ : ∀ s, ‖J s‖^2 = E s)
    (hb : ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s, ‖T s‖^2 ≤ F*E s ∧ E s ≤ G*‖T s‖^2) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s, ‖T s‖ ≤ F*‖J s‖ ∧ ‖J s‖ ≤ G*‖T s‖ := by
  obtain ⟨F,G,hF,hG,hb⟩ := hb
  refine ⟨Real.sqrt F,Real.sqrt G,Real.sqrt_pos.2 hF,Real.sqrt_pos.2 hG,?_⟩
  intro s
  have h := hb s
  rw [← hJ s] at h
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [mul_pow,Real.sq_sqrt hF.le]
    exact h.1
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [mul_pow,Real.sq_sqrt hG.le]
    exact h.2
end P038.NormSquareBounds
