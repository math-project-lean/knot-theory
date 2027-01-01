import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02NativeCompletedContinuity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02NativeRepresentativeDescent
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativePhysicalWeakAction
open NativeCompactTestStages
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion NativeTargetJets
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
variable (L : NativeAtlasLaws A) (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i)
variable (R1 : NativeOrderedTensorData A V B 1) (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
local instance sdCacheRep (Ra : NativeAlternatingTensorData A V B 2)
    (H : NativeHodgeTwoData A V) : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) :=
  inferInstance

local instance targetCacheRep (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (i : A.Chart) (K : Set A.Model) : AddCommGroup (actualTargetTestStage R0 Ra H i K) :=
  inferInstance



variable (j : A.Chart) (T : Set A.Model) (hTK : A.projection j '' T ⊆ A.projection i '' K)
include L hU hTK in
theorem sourceComplete_chart_independent (u : nativeSourceH0 R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden)
    (s : nativeChartStage R1.toNativeLinearTransport i K) (t : nativeChartStage R1.toNativeLinearTransport j T)
    (he : ∀ x ∈ K, s.val.val i x = t.val.val i x) :
    sourceWeakStageAction R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K u s = sourceWeakStageAction R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden j T u t := by
  exact congrArg (weakCoreAction (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) u) (independent_chartInsertion L hU s t hTK he)
include L hU hTK in
theorem targetComplete_chart_independent (u : genuineTargetH0 R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden)
    (s : actualTargetTestStage R0 Ra H i K) (t : actualTargetTestStage R0 Ra H j T)
    (hs : ∀ x ∈ K, s.1.val.val i x = t.1.val.val i x)
    (he : ∀ x ∈ K, s.2.val.val.val i x = t.2.val.val.val i x) :
    targetWeakStageAction R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K u s = targetWeakStageAction R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden j T u t := by
  have h0 := independent_chartInsertion L hU s.1 t.1 hTK hs
  have h2 := sameCore_of_nativeChartValues (R := Ra.toNativeLinearTransport) L hU s.2.val.val t.2.val.val s.2.property.2 (fun l y hy hn => t.2.property.2 l y hy (fun h => hn (hTK h))) he
  have hp : targetStageInsertion R0 Ra H i K s = targetStageInsertion R0 Ra H j T t := Prod.ext h0 (Subtype.ext h2)
  exact congrArg (weakCoreAction (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) u) hp
open NativeHigherWeakAction NativeSobolevInclusions
include L in
theorem sourceHigherContinuous (m : ℕ) (u : nativeSourceSobolev R1 C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous (sourceHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 m i K u) :=
  sourceCompletedContinuous C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L i K hK hU R1 _
include L in
theorem targetHigherContinuous (m : ℕ) (u : genuineTargetSobolev R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous (targetHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m i K u) :=
  targetCompletedContinuous C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L i K hK hU R0 Ra R2 H _
#print axioms sourceComplete_chart_independent
#print axioms targetComplete_chart_independent
#print axioms sourceHigherContinuous
#print axioms targetHigherContinuous
end NativePhysicalWeakAction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
