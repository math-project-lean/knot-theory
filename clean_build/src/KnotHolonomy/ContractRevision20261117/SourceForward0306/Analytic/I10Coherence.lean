import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I10Native
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeSobolevInclusions
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion NativeTargetJets

theorem completionOrderMap_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (h : ∀x,form.inner x x ≤ form.inner x x) :
    completionOrderMap form form h = ContinuousLinearMap.id ℝ (completedCore form) := by
  ext u
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_eq (completionOrderMap form form h).continuous continuous_id
  · intro q
    obtain ⟨s,rfl⟩ := constructedQuotientLinearMap_surjective form q
    exact completionOrderMap_core form form h s

theorem completionOrderMap_trans {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lo mid hi : PreInnerProductSpace.Core ℝ E)
    (hlm : ∀x,lo.inner x x ≤ mid.inner x x) (hmh : ∀x,mid.inner x x ≤ hi.inner x x)
    (hlh : ∀x,lo.inner x x ≤ hi.inner x x) :
    (completionOrderMap lo mid hlm).comp (completionOrderMap mid hi hmh) = completionOrderMap lo hi hlh := by
  ext u
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_eq ((completionOrderMap lo mid hlm).continuous.comp
      (completionOrderMap mid hi hmh).continuous) (completionOrderMap lo hi hlh).continuous
  · intro q
    obtain ⟨s,rfl⟩ := constructedQuotientLinearMap_surjective hi q
    change completionOrderMap lo mid hlm (completionOrderMap mid hi hmh (coreInsertion hi s)) =
      completionOrderMap lo hi hlh (coreInsertion hi s)
    rw [completionOrderMap_core,completionOrderMap_core,completionOrderMap_core]

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ) (μ : ι → Measure A.Model)
  [∀a,IsFiniteMeasureOnCompacts (μ a)]
  (hA : ∀i,ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀i,ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hc : ∀a,Continuous (cutoff a)) (hcompact : ∀a,HasCompactSupport (cutoff a))
  (hsub : ∀a,tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀a,ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀a x,0 ≤ cutoff a x) (hden : ∀a,∀x ∈ A.domain (chart a),0 ≤ density a x)

theorem nativeSourceOrderMap_trans (R1 : NativeOrderedTensorData A V B 1)
    (l m n : ℕ) (hlm : l ≤ m) (hmn : m ≤ n) :
    (nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 l m hlm).comp
      (nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 m n hmn) =
      nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 l n (hlm.trans hmn) :=
  completionOrderMap_trans _ _ _ _ _ _

theorem genuineTargetOrderMap_trans
    (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (l m n : ℕ) (hlm : l ≤ m) (hmn : m ≤ n) :
    (genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H l m hlm).comp
      (genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m n hmn) =
      genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H l n (hlm.trans hmn) :=
  completionOrderMap_trans _ _ _ _ _ _

end NativeSobolevInclusions
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.completionOrderMap_self
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.nativeSourceOrderMap_trans
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.genuineTargetOrderMap_trans
