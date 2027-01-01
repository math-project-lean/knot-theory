import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I10Descent
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeSobolevInclusions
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

def nativeSourceOrderMap (R1 : NativeOrderedTensorData A V B 1) (m n : ℕ) (hmn : m ≤ n) :
    nativeSourceSobolev R1 C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden →L[ℝ] nativeSourceSobolev R1 C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden :=
  completionOrderMap
    (finiteNativeJetPreInner (Rq := R1) C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden)
    (finiteNativeJetPreInner (Rq := R1) C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden)
    (finiteNativeJetPreInner_order_mono C g m n hmn chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden)

theorem nativeSourceOrderMap_core (R1 : NativeOrderedTensorData A V B 1) (m n : ℕ) (hmn : m ≤ n)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension 1 (V i)) R1.toNativeLinearTransport) :
    nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 m n hmn (nativeSourceCoreInsertion R1 C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden s) =
      nativeSourceCoreInsertion R1 C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden s := completionOrderMap_core _ _ _ s

theorem nativeSourceOrderMap_contraction (R1 : NativeOrderedTensorData A V B 1) (m n : ℕ) (hmn : m ≤ n)
    (u : nativeSourceSobolev R1 C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    ‖nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 m n hmn u‖ ≤ ‖u‖ := completionOrderMap_contraction _ _ _ u

theorem finiteNativeExteriorPreInner_order_mono
    (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (m n : ℕ) (hmn : m ≤ n) (s : ActualNativeCores.Target A V B Ra H R0) :
    (finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden).inner s s ≤
      (finiteNativeExteriorPreInner R0 Ra R2 H C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden).inner s s := by
  apply genuineProductPreInner_order_mono
  · intro x
    exact finiteNativeJetPreInner_order_mono C g m n hmn chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden x
  · intro x
    exact finiteNativeJetPreInner_order_mono C g m n hmn chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden _

/-- Actual genuine exterior target completion; the SD half factor is retained
at EVERY order, not replaced by the old ordered presentation. -/
def genuineTargetOrderMap
    (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (m n : ℕ) (hmn : m ≤ n) :
    genuineTargetSobolev R0 Ra R2 H C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden →L[ℝ] genuineTargetSobolev R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden :=
  completionOrderMap
    (finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden)
    (finiteNativeExteriorPreInner R0 Ra R2 H C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden)
    (finiteNativeExteriorPreInner_order_mono C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m n hmn)

theorem genuineTargetOrderMap_core
    (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (m n : ℕ) (hmn : m ≤ n) (s : ActualNativeCores.Target A V B Ra H R0) :
    genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m n hmn
      (genuineTargetCoreInsertion R0 Ra R2 H C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden s) =
      genuineTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden s := completionOrderMap_core _ _ _ s

theorem genuineTargetOrderMap_contraction
    (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (m n : ℕ) (hmn : m ≤ n) (u : genuineTargetSobolev R0 Ra R2 H C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    ‖genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m n hmn u‖ ≤ ‖u‖ := completionOrderMap_contraction _ _ _ u

end NativeSobolevInclusions
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.nativeSourceOrderMap_core
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.finiteNativeExteriorPreInner_order_mono
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.genuineTargetOrderMap_contraction
