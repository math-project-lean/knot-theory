import P030W04NativeCoreNormalization
import P030W04CompletionUnitary
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2048
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.W04
open NativeFiniteJets NativeTargetJets NativeExteriorJets NativeSobolevCompletion
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M)
  (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
  (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (g : NativeMetricData A)

variable (C : LocalConnectionCoefficients A V)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))

variable (m : ℕ) {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ)
  (μ : ι → MeasureTheory.Measure A.Model)
  [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
  (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
  (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀ a z, 0 ≤ cutoff a z)
  (hden : ∀ a, ∀ z ∈ A.domain (chart a), 0 ≤ density a z)

local notation "FO" => finiteNativeTargetPreInner R0 Ra R2 H C g m chart cutoff density μ
  hA hΓ hc hcompact hsub hd hcut hden
local notation "FE" => finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ
  hA hΓ hc hcompact hsub hd hcut hden

/-- The actual core normalization descends through the exact I02 null
relations using its already proved finite integral energy equality. -/
def finiteQuotientU : constructedNullQuotient FO ≃ₗᵢ[ℝ] constructedNullQuotient FE :=
  P030W04Completion.quotientLinearIsometryEquiv FO FE (coreU A V B R0 Ra H)
    (finite_jet_integral_energy A V B R0 Ra R2 H g C hA hΓ m chart cutoff density μ
      hc hcompact hsub hd hcut hden)

local notation "UQ" => finiteQuotientU A V B R0 Ra R2 H g C hA hΓ m chart cutoff density μ
  hc hcompact hsub hd hcut hden

/-- The completed analytic unitary for the actual I02 finite jet forms. -/
def finiteCompletionU : completedCore FO ≃ₗᵢ[ℝ] completedCore FE :=
  P030W04Completion.completeLinearIsometryEquiv UQ

theorem finiteCompletionU_core (s : Core A V B R0 Ra H) :
    finiteCompletionU A V B R0 Ra R2 H g C hA hΓ m chart cutoff density μ
      hc hcompact hsub hd hcut hden (coreInsertion FO s) =
    coreInsertion FE (coreU A V B R0 Ra H s) :=
  P030W04Completion.completeLinearIsometryEquiv_coe UQ (constructedQuotientMap FO s)

theorem finiteCompletionU_inverse_core (s : Core A V B R0 Ra H) :
    (finiteCompletionU A V B R0 Ra R2 H g C hA hΓ m chart cutoff density μ
      hc hcompact hsub hd hcut hden).symm (coreInsertion FE s) =
    coreInsertion FO ((coreU A V B R0 Ra H).symm s) :=
  P030W04Completion.completeLinearIsometryEquiv_inverse_coe UQ (constructedQuotientMap FE s)

#print axioms finiteQuotientU
#print axioms finiteCompletionU
#print axioms finiteCompletionU_core
#print axioms finiteCompletionU_inverse_core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.W04
