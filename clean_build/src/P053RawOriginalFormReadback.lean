import P053RawStageDistribution
import P053CompletionSameCore

/-! Exact original I02 form and I03 completion readbacks whenever the
original oriented GG07 port is present. Raw scalar descent changes no
integral, derivative slot, kernel quotient or dense-core insertion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
open MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeTargetJets
namespace P053.RawOriginalFormReadback
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
  (L : RawAtlasScalarDescent.LiftComplete A) (AL : NativeAtlasLaws A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

section Ordered
variable {q : ℕ} (R : NativeOrderedTensorData A V B q) (m : ℕ)
local notation "RF" => RawStageDistribution.orderedForm L C g hA hΓ hCov μ R 1 m
local notation "OF" => NativeFiniteJets.globalFiniteJetPreInner (R := R) AL C g hA hΓ hCov m μ

theorem ordered_one_inner
    (a b : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport) :
    (RF).inner a b = (OF).inner a b := by
  change (1 : ℝ≥0∞).toReal *
    (RawAtlasScalarDescent.globalFiniteJetPreInner (R := R) L C g hA hΓ hCov m μ).inner a b = _
  simpa only [ENNReal.toReal_one,one_mul] using
    RawAtlasScalarDescent.globalFiniteJetPreInner_inner_eq_original L C g hA hΓ hCov m μ AL a b

def orderedCompletion : completedCore OF ≃ₗᵢ[ℝ] completedCore RF :=
  CompletionSameCore.equiv OF RF (fun a => ordered_one_inner L AL C g hA hΓ hCov μ R m a a)

theorem orderedCompletion_core
    (a : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport) :
    orderedCompletion L AL C g hA hΓ hCov μ R m (coreInsertion OF a) = coreInsertion RF a :=
  CompletionSameCore.equiv_core _ _ _ a
end Ordered

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (m : ℕ)
local instance sdBase : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance tBase : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance
local notation "RF" => RawStageDistribution.targetForm L C g hA hΓ hCov μ R0 Ra R2 H 1 m
local notation "OF" => globalExteriorFiniteJetPreInner AL C g hA hΓ hCov m μ R0 Ra R2 H

theorem target_one_inner (a b : ActualNativeCores.Target A V B Ra H R0) :
    (RF).inner a b = (OF).inner a b := by
  change (RawStageDistribution.orderedForm L C g hA hΓ hCov μ R0 1 m).inner a.1 b.1 +
    (1/2 : ℝ) * (RawStageDistribution.orderedForm L C g hA hΓ hCov μ R2 1 m).inner
      ((alternatingCoreToOrdered Ra R2) a.2.val) ((alternatingCoreToOrdered Ra R2) b.2.val) = _
  rw [ordered_one_inner L AL C g hA hΓ hCov μ R0 m,
    ordered_one_inner L AL C g hA hΓ hCov μ R2 m]
  rfl

def targetCompletion : completedCore OF ≃ₗᵢ[ℝ] completedCore RF :=
  CompletionSameCore.equiv OF RF (fun a => target_one_inner L AL C g hA hΓ hCov μ R0 Ra R2 H m a a)

theorem targetCompletion_core (a : ActualNativeCores.Target A V B Ra H R0) :
    targetCompletion L AL C g hA hΓ hCov μ R0 Ra R2 H m (coreInsertion OF a) = coreInsertion RF a :=
  CompletionSameCore.equiv_core _ _ _ a
end Target
#print axioms ordered_one_inner
#print axioms orderedCompletion_core
#print axioms target_one_inner
#print axioms targetCompletion_core
end P053.RawOriginalFormReadback
