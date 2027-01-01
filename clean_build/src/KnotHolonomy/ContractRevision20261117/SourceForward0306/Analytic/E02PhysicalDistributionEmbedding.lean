import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02NativeCompletedContinuity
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
variable (L : NativeAtlasLaws A) (R1 : NativeOrderedTensorData A V B 1)
variable (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
local instance sdBase (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V) : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance tBase (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V) : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance
def SourceNativeDistributions := {T : ActualNativeCores.Source A V B R1 →ₗ[ℝ] ℝ //
  ∀ (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i),
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous (T.comp (nativeChartStage R1.toNativeLinearTransport i K).subtype)}
def TargetNativeDistributions := {T : ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ] ℝ //
  ∀ (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i),
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous (T.comp (targetStageInsertion R0 Ra H i K))}
def sourcePhysicalDistributionEmbedding : nativeSourceH0 R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden ↪ SourceNativeDistributions R1 where
  toFun u := ⟨weakCoreAction (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) u,
    fun i K hK hU => sourceCompletedContinuous C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L i K hK hU R1 u⟩
  inj' _ _ h := weakCoreAction_injective _ (congrArg Subtype.val h)
def targetPhysicalDistributionEmbedding : genuineTargetH0 R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden ↪ TargetNativeDistributions R0 Ra R2 H where
  toFun u := ⟨weakCoreAction (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) u,
    fun i K hK hU => targetCompletedContinuous C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L i K hK hU R0 Ra R2 H u⟩
  inj' _ _ h := weakCoreAction_injective _ (congrArg Subtype.val h)
#print axioms sourcePhysicalDistributionEmbedding
#print axioms targetPhysicalDistributionEmbedding
end NativePhysicalWeakAction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
