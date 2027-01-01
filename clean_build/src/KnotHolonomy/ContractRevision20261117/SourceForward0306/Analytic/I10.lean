import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03Exterior
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeSobolevInclusions
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)

theorem nativeJetEnergy_order_mono
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport)
    (m n : ℕ) (hmn : m ≤ n) (i : A.Chart) (x : A.Model) :
    nativeJetEnergy C g s m i x ≤ nativeJetEnergy C g s n i x := by
  unfold nativeJetEnergy
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
  intro k hk hkm
  exact orderedCoefficientEnergy_nonneg _ _

variable (m n : ℕ) (hmn : m ≤ n) (i : A.Chart) (cutoff density : A.Model → ℝ)
  (μ : Measure A.Model) [IsFiniteMeasureOnCompacts μ]
  (hA : ∀ j, ContDiffOn ℝ ∞ (C.coefficient j) (A.domain j))
  (hΓ : ∀ j, ContDiffOn ℝ ∞ (C.christoffel j) (A.domain j))
  (hc : Continuous cutoff) (hcompact : HasCompactSupport cutoff)
  (hsub : tsupport cutoff ⊆ A.domain i) (hd : ContinuousOn density (A.domain i))
  (hcut : ∀x,0 ≤ cutoff x) (hden : ∀x ∈ A.domain i,0 ≤ density x)
include hmn hA hΓ hc hcompact hsub hd hcut hden in
theorem localJetPairing_order_mono
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport) :
    localJetPairing C g m i cutoff density μ s s ≤ localJetPairing C g n i cutoff density μ s s := by
  unfold localJetPairing
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply integral_mono
    (localJetPairing_integrand_integrable C g m i cutoff density μ hA hΓ hc hcompact hsub hd s s)
    (localJetPairing_integrand_integrable C g n i cutoff density μ hA hΓ hc hcompact hsub hd s s)
  intro x
  by_cases hx : x ∈ A.domain i
  · simp only [localizedChartEnergy,Set.indicator_of_mem hx,
      nativeJetPairing_self_eq_energy C g s m i x hx,
      nativeJetPairing_self_eq_energy C g s n i x hx]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (nativeJetEnergy_order_mono C g s m n hmn i x) (hden x hx)) (hcut x)
  · simp only [localizedChartEnergy,Set.indicator_of_notMem hx,le_refl]

include hmn in
/-- SAME finite chart integral preinner forms, with no partition or native
weak-distribution compatibility supplied as a desired premise. -/
theorem finiteNativeJetPreInner_order_mono
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoffs densities : ι → A.Model → ℝ) (measures : ι → Measure A.Model)
    [∀a,IsFiniteMeasureOnCompacts (measures a)]
    (hAs : ∀ j, ContDiffOn ℝ ∞ (C.coefficient j) (A.domain j))
    (hΓs : ∀ j, ContDiffOn ℝ ∞ (C.christoffel j) (A.domain j))
    (hcs : ∀a,Continuous (cutoffs a)) (hcomps : ∀a,HasCompactSupport (cutoffs a))
    (hsubs : ∀a,tsupport (cutoffs a) ⊆ A.domain (chart a))
    (hds : ∀a,ContinuousOn (densities a) (A.domain (chart a)))
    (hcuts : ∀a x,0 ≤ cutoffs a x) (hdens : ∀a,∀x ∈ A.domain (chart a),0 ≤ densities a x)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport) :
    (finiteNativeJetPreInner C g m chart cutoffs densities measures hAs hΓs hcs hcomps hsubs hds hcuts hdens).inner s s ≤
    (finiteNativeJetPreInner C g n chart cutoffs densities measures hAs hΓs hcs hcomps hsubs hds hcuts hdens).inner s s := by
  apply Finset.sum_le_sum
  intro a ha
  exact localJetPairing_order_mono C g m n hmn (chart a) (cutoffs a) (densities a) (measures a)
    hAs hΓs (hcs a) (hcomps a) (hsubs a) (hds a) (hcuts a) (hdens a) s

/-- The exterior target comparison retains the literal SD factor 1/2. -/
theorem genuineProductPreInner_order_mono {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e0 e1 : PreInnerProductSpace.Core ℝ E)
    (f0 f1 : PreInnerProductSpace.Core ℝ F)
    (he : ∀x,e0.inner x x ≤ e1.inner x x) (hf : ∀x,f0.inner x x ≤ f1.inner x x) (p : E × F) :
    (genuineProductPreInner e0 f0).inner p p ≤ (genuineProductPreInner e1 f1).inner p p := by
  simp only [genuineProductPreInner_apply]
  exact add_le_add (he p.1) (mul_le_mul_of_nonneg_left (hf p.2) (by norm_num))

end NativeSobolevInclusions
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.localJetPairing_order_mono
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.finiteNativeJetPreInner_order_mono
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.genuineProductPreInner_order_mono
