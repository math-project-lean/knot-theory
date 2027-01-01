import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02PhysicalDistributionEmbedding
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02ContinuousEmbeddingConsumer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02DeckAndLimitReadback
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

open NativeHigherWeakAction NativeSobolevInclusions
theorem sourceHigher_embedding (m : ℕ) (u : nativeSourceSobolev R1 C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) (s : nativeChartStage R1.toNativeLinearTransport i K) :
    sourceHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 m i K u s =
    (sourcePhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R1 (nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 0 m (Nat.zero_le m) u)).val s.val := rfl
theorem targetHigher_embedding (m : ℕ) (u : genuineTargetSobolev R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) (s : actualTargetTestStage R0 Ra H i K) :
    targetHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m i K u s =
    (targetPhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H (genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H 0 m (Nat.zero_le m) u)).val (targetStageInsertion R0 Ra H i K s) := rfl
variable (j : A.Chart) (T : Set A.Model) (hTK : A.projection j '' T ⊆ A.projection i '' K)
include hTK hU in
theorem targetEmbedding_deck_test (u : genuineTargetH0 R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden)
    (s : actualTargetTestStage R0 Ra H i K) (t : actualTargetTestStage R0 Ra H j T) (k : A.Model → ZMod (A.order i))
    (hs : ∀ x ∈ K, s.1.val.val i (A.deck i (k x) x) = t.1.val.val i (A.deck i (k x) x))
    (he : ∀ x ∈ K, s.2.val.val.val i (A.deck i (k x) x) = t.2.val.val.val i (A.deck i (k x) x)) :
    (targetPhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H u).val (targetStageInsertion R0 Ra H i K s) =
    (targetPhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H u).val (targetStageInsertion R0 Ra H j T t) := by
  apply targetComplete_chart_independent C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L i K hU R0 Ra R2 H j T hTK u s t
  · exact fun x hx => deckChartReadback L (hU hx) (k x) s.1.val t.1.val (hs x hx)
  · exact fun x hx => deckChartReadback L (hU hx) (k x) s.2.val.val t.2.val.val (he x hx)
include hTK hU in
theorem sourceEmbedding_deck_test (u : nativeSourceH0 R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden)
    (s : nativeChartStage R1.toNativeLinearTransport i K) (t : nativeChartStage R1.toNativeLinearTransport j T)
    (k : A.Model → ZMod (A.order i))
    (he : ∀ x ∈ K, s.val.val i (A.deck i (k x) x) = t.val.val i (A.deck i (k x) x)) :
    (sourcePhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R1 u).val s.val = (sourcePhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R1 u).val t.val := by
  apply sourceComplete_chart_independent C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L i K hU R1 j T hTK u s t
  exact fun x hx => deckChartReadback L (hU hx) (k x) s.val t.val (he x hx)
#print axioms sourceHigher_embedding
#print axioms targetHigher_embedding
#print axioms sourceEmbedding_deck_test
#print axioms targetEmbedding_deck_test
end NativePhysicalWeakAction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
