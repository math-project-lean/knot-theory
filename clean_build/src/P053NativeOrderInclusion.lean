import Mathlib.Analysis.Normed.Operator.Extend
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03

/-! Order inclusion on the literal native finite-jet pre-inner form.
Every derivative slot, cutoff, chart measure and chart-order factor is
unchanged. The bound is proved from the nonnegative extra jet slots. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 1
set_option maxHeartbeats 800000
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion

namespace P053.NativeOrder
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
  (Rq : NativeOrderedTensorData A V B q)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))

local instance nativeCoreAddGroup : AddCommGroup
    (NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :=
  by
    letI (i : A.Chart) : AddCommGroup (NativeOrdered A.dimension q (V i)) :=
      (inferInstance : NormedAddCommGroup (NativeOrdered A.dimension q (V i))).toAddCommGroup
    exact Submodule.addCommGroup _

/-- Monotonicity is the actual finite sum of native covariant jet energies. -/
theorem jetPairing_order_le (lo hi : ℕ) (hle : lo ≤ hi)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) :
    nativeJetPairing C g s s lo i z ≤ nativeJetPairing C g s s hi i z := by
  unfold nativeJetPairing
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hle))
  intro k _ _
  exact (orderedCoefficientEnergy_nonneg (Geometry.GG37.nativeMetricFrame A g i z)
    (orderedCovariantTensorJet C s k i z)).trans_eq
      (nativeOrderedEnergy_eq_intrinsic g i z hz _)

include hC hΓ in
theorem localPairing_order_le (lo hi : ℕ) (hle : lo ≤ hi)
    (i : A.Chart) (χ ρ : A.Model → ℝ) (μ : Measure A.Model)
    [IsFiniteMeasureOnCompacts μ]
    (hχc : Continuous χ) (hχcompact : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ A.domain i)
    (hρ : ContinuousOn ρ (A.domain i))
    (hχnonneg : ∀ z, 0 ≤ χ z)
    (hρnonneg : ∀ z ∈ A.domain i, 0 ≤ ρ z)
    (s : NativeCompactCore.Core A (fun j => NativeOrdered A.dimension q (V j))
      Rq.toNativeLinearTransport) :
    localJetPairing C g lo i χ ρ μ s s ≤ localJetPairing C g hi i χ ρ μ s s := by
  have hlo := localJetPairing_integrand_integrable C g lo i χ ρ μ hC hΓ
    hχc hχcompact hχU hρ s s
  have hhi := localJetPairing_integrand_integrable C g hi i χ ρ μ hC hΓ
    hχc hχcompact hχU hρ s s
  unfold localJetPairing
  apply mul_le_mul_of_nonneg_left (integral_mono hlo hhi ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  intro z
  by_cases hz : z ∈ A.domain i
  · have h := mul_le_mul_of_nonneg_left
      (jetPairing_order_le Rq C g lo hi hle s i z hz)
      (mul_nonneg (hχnonneg z) (hρnonneg z hz))
    simpa only [localizedChartEnergy, Set.indicator_of_mem hz, mul_assoc] using h
  · simp only [localizedChartEnergy, Set.indicator_of_notMem hz, le_refl]

section Finite
variable {ι : Type w} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ) (μ : ι → Measure A.Model)
  [∀ a, IsFiniteMeasureOnCompacts (μ a)]
  (hc : ∀ a, Continuous (cutoff a))
  (hcompact : ∀ a, HasCompactSupport (cutoff a))
  (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀ a z, 0 ≤ cutoff a z)
  (hden : ∀ a z, z ∈ A.domain (chart a) → 0 ≤ density a z)

/-- Exactly I02's finiteNativeJetPreInner, with no replacement norm. -/
abbrev form (m : ℕ) :=
  finiteNativeJetPreInner (Rq := Rq) C g m chart cutoff density μ
    hC hΓ hc hcompact hsub hd hcut hden

local notation "F" m => form Rq C g hC hΓ chart cutoff density μ hc hcompact hsub hd hcut hden m

theorem insertion_order_norm (lo hi : ℕ) (hle : lo ≤ hi)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :
    ‖coreInsertion (F lo) s‖ ≤ ‖coreInsertion (F hi) s‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coreInsertion_norm_sq, coreInsertion_norm_sq]
  change (∑ a, localJetPairing C g lo (chart a) (cutoff a) (density a) (μ a) s s) ≤
    ∑ a, localJetPairing C g hi (chart a) (cutoff a) (density a) (μ a) s s
  apply Finset.sum_le_sum
  intro a _
  exact localPairing_order_le Rq C g hC hΓ lo hi hle (chart a)
    (cutoff a) (density a) (μ a) (hc a) (hcompact a) (hsub a) (hd a) (hcut a) (hden a) s

/-- The extension of the identity on the same actual native core. -/
def inclusion (lo hi : ℕ) : completedCore (F hi) →L[ℝ] completedCore (F lo) :=
  (coreInsertion (F lo)).extendOfNorm (coreInsertion (F hi))

theorem inclusion_core (lo hi : ℕ) (hle : lo ≤ hi)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :
    inclusion Rq C g hC hΓ chart cutoff density μ hc hcompact hsub hd hcut hden lo hi
      (coreInsertion (F hi) s) = coreInsertion (F lo) s := by
  have hb : ∀ t, ‖coreInsertion (F lo) t‖ ≤ 1 * ‖coreInsertion (F hi) t‖ := by
    intro t
    simpa only [one_mul] using (insertion_order_norm Rq C g hC hΓ chart cutoff density μ
      hc hcompact hsub hd hcut hden lo hi hle t)
  exact LinearMap.extendOfNorm_eq (coreInsertion_denseRange (F hi)) ⟨1, hb⟩ s

theorem inclusion_norm (lo hi : ℕ) (hle : lo ≤ hi) (u : completedCore (F hi)) :
    ‖inclusion Rq C g hC hΓ chart cutoff density μ hc hcompact hsub hd hcut hden lo hi u‖ ≤ ‖u‖ := by
  have hb : ∀ t, ‖coreInsertion (F lo) t‖ ≤ 1 * ‖coreInsertion (F hi) t‖ := by
    intro t
    simpa only [one_mul] using (insertion_order_norm Rq C g hC hΓ chart cutoff density μ
      hc hcompact hsub hd hcut hden lo hi hle t)
  simpa only [inclusion, one_mul] using
    (LinearMap.norm_extendOfNorm_apply_le (f := coreInsertion (F lo))
      (coreInsertion_denseRange (F hi)) 1 hb u)

end Finite
end P053.NativeOrder
