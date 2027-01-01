import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02NativeGlobalFiniteJetForm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03Exterior
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
open NativeTargetJets NativeExteriorJets NativeSobolevCompletion
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} (L : NativeAtlasLaws A)
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
variable (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
variable (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
variable (hCov : ActualFirstCovariantArrowLaw B C)
variable (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

variable (R0 : NativeOrderedTensorData A V B 0)
  (R1 : NativeOrderedTensorData A V B 1)
  (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)

#check globalFiniteJetPreInner
local notation "T" => ActualNativeCores.Target A V B Ra H R0
local notation "J₂" => (alternatingCoreToOrdered Ra R2).comp
  (ActualNativeCores.selfDualSubmodule A V B Ra H).subtype

/-- Actual global mixed exterior symbol: scalar plus exactly half of the
ordered degree-two contraction on the original genuine SD section. -/
def globalExteriorFiniteJetPreInner : PreInnerProductSpace.Core ℝ T :=
  genuineProductPreInner (globalFiniteJetPreInner (R:=R0) L C g hA hΓ hCov m μ) (pullbackPreInner (globalFiniteJetPreInner (R:=R2) L C g hA hΓ hCov m μ) J₂)

abbrev globalSourceNativeCompletion := completedCore (globalFiniteJetPreInner (R:=R1) L C g hA hΓ hCov m μ)

abbrev globalExteriorNativeCompletion :=
  completedCore (globalExteriorFiniteJetPreInner L C g hA hΓ hCov m μ R0 Ra R2 H)

theorem globalSourceNativeCompletion_core_norm
    (s : ActualNativeCores.Source A V B R1) :
    ‖coreInsertion (globalFiniteJetPreInner (R:=R1) L C g hA hΓ hCov m μ) s‖ ^ 2 =
      ∫ p, globalJetPairingField L C g hA hΓ hCov m μ s s p ∂μ :=
  coreInsertion_norm_sq (globalFiniteJetPreInner (R:=R1) L C g hA hΓ hCov m μ) s

theorem globalExteriorNativeCompletion_core_norm
    (s : T) :
    ‖coreInsertion (globalExteriorFiniteJetPreInner L C g hA hΓ hCov m μ R0 Ra R2 H) s‖ ^ 2 =
      (∫ p, globalJetPairingField L C g hA hΓ hCov m μ s.1 s.1 p ∂μ) +
        (1/2 : ℝ) * (∫ p, globalJetPairingField L C g hA hΓ hCov m μ (J₂ s.2) (J₂ s.2) p ∂μ) :=
  coreInsertion_norm_sq _ s

theorem globalExteriorNativeCompletion_core_dense :
    DenseRange (coreInsertion (globalExteriorFiniteJetPreInner L C g hA hΓ hCov m μ R0 Ra R2 H)) :=
  coreInsertion_denseRange _

#print axioms globalSourceNativeCompletion_core_norm
#print axioms globalExteriorNativeCompletion_core_norm
#print axioms globalExteriorNativeCompletion_core_dense
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
