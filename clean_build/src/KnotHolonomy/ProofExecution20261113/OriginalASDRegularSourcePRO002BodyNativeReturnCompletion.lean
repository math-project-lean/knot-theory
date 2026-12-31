import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open private cubeG cubes_determine_functional from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
universe u v

/-- Indices of the original parent's finite Fourier projections, retaining
the whole actual twelve-component first-order graph. -/
abbrev ActualBodyFourierIndex := {R : ℕ // 0 < R} × actualRieszFirstBodyGraph

def actualBodyFourierCore (c : ActualBodyFourierIndex) : actualRieszFirstBodyGraph :=
  cubeG c.1.val c.1.property c.2

def actualBodyFourierCoefficients :
    (ActualBodyFourierIndex →₀ ℝ) →ₗ[ℝ] actualRieszFirstBodyGraph :=
  Finsupp.linearCombination ℝ actualBodyFourierCore

theorem actualBodyFourierCoefficients_single (c : ActualBodyFourierIndex) :
    actualBodyFourierCoefficients (Finsupp.single c 1) = actualBodyFourierCore c := by
  classical
  simp only [actualBodyFourierCoefficients,Finsupp.linearCombination_single,one_smul]

/-- Density is proved for the exact Fourier cubes used by the original
Riesz inverse. It is not a new density premise on a replacement local graph. -/
theorem same_actual_body_fourier_coefficients_are_dense :
    DenseRange actualBodyFourierCoefficients := by
  change Dense (LinearMap.range actualBodyFourierCoefficients : Set actualRieszFirstBodyGraph)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  have hL : innerSL ℝ w = 0 := by
    apply cubes_determine_functional
    intro R hR v
    apply (LinearMap.range actualBodyFourierCoefficients).inner_left_of_mem_orthogonal ?_ hw
    refine ⟨Finsupp.single (⟨R,hR⟩,v) 1, ?_⟩
    exact actualBodyFourierCoefficients_single (⟨R,hR⟩,v)
  have hz : inner ℝ w w = 0 := congrArg (fun L : actualRieszFirstBodyGraph →L[ℝ] ℝ => L w) hL
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp hz

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint 1)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (IX : X ≃L[ℝ] SX)

local notation "NativeCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint 1

/-- This explicitly takes genuine original native cores as its supplier.
Constructing those cores for a fresh local inverse output remains separate. -/
def suppliedActualBodyCoreCoefficients (ret : ActualBodyFourierIndex → NativeCore) :
    (ActualBodyFourierIndex →₀ ℝ) →ₗ[ℝ] X :=
  Finsupp.linearCombination ℝ (fun c =>
    IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX (ret c)))

/-- Once the actual native-core supplier and its uniform original norm bound
are available, the original Fourier cubes extend to a unique bounded return
into the same X, with the same IX and the literal original native jets.
Neither supplier is asserted to follow from SOURCE by this helper. -/
theorem supplied_original_body_cores_and_bound_give_the_same_bounded_native_return
    [CompleteSpace X] (ret : ActualBodyFourierIndex → NativeCore)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ c : ActualBodyFourierIndex →₀ ℝ,
      ‖suppliedActualBodyCoreCoefficients S SX hSX X IX ret c‖ ≤
        C * ‖actualBodyFourierCoefficients c‖) :
    ∃ R : actualRieszFirstBodyGraph →L[ℝ] X,
      ‖R‖ ≤ C ∧
      (∀ c, R (actualBodyFourierCoefficients c) =
        suppliedActualBodyCoreCoefficients S SX hSX X IX ret c) ∧
      (∀ c : ActualBodyFourierIndex,
        (IX (R (actualBodyFourierCore c)) : ASDLinearization.SourceSpace S.measure 1) =
          ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 1 (ret c)) ∧
      ∀ R' : actualRieszFirstBodyGraph →L[ℝ] X,
        (∀ c, R' (actualBodyFourierCoefficients c) =
          suppliedActualBodyCoreCoefficients S SX hSX X IX ret c) → R' = R := by
  let f := suppliedActualBodyCoreCoefficients S SX hSX X IX ret
  let e := actualBodyFourierCoefficients
  let R := f.extendOfNorm e
  have hEq (c : ActualBodyFourierIndex →₀ ℝ) : R (e c) = f c :=
    LinearMap.extendOfNorm_eq same_actual_body_fourier_coefficients_are_dense ⟨C,hbound⟩ c
  refine ⟨R, LinearMap.opNorm_extendOfNorm_le
    same_actual_body_fourier_coefficients_are_dense hC hbound, hEq, ?_, ?_⟩
  · intro c
    have hc := hEq (Finsupp.single c 1)
    simp only [e,actualBodyFourierCoefficients_single,f,suppliedActualBodyCoreCoefficients,
      Finsupp.linearCombination_single,one_smul] at hc
    rw [hc,IX.apply_symm_apply]
    rfl
  · intro R' hR'
    apply Eq.symm
    apply LinearMap.extendOfNorm_unique same_actual_body_fourier_coefficients_are_dense C hbound R'
    apply LinearMap.ext
    intro c
    exact hR' c

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
