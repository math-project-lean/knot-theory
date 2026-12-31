import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows

noncomputable section
open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompletedCutoffNorm
universe u v

/-- A norm bound on the existing original rank-one cores passes to their
literal SourceSet closure. Every map and norm is the prescribed native one;
there is no return of a new physical inverse output in this argument. -/
theorem same_original_cutoff_first_norm_bound_passes_to_its_native_closure
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let XT := ASDLinearization.SourceSpace S.measure 1
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (M : SX →L[ℝ] SX) (J : SX →L[ℝ] F) (D : Fin 4 → SX →L[ℝ] F)
      (C : ℝ),
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1,
        let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX b
        ‖M x‖ ≤ C * (‖J (M x)‖ + ∑ i : Fin 4, ‖D i (M x)‖)) →
      ∀ x : SX, ‖M x‖ ≤ C * (‖J (M x)‖ + ∑ i : Fin 4, ‖D i (M x)‖) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro XT SX hSX F _ _ M J D C hCore x
  have hSum : Continuous (fun y : SX => ∑ i : Fin 4, ‖D i (M y)‖) := by
    apply continuous_finset_sum
    intro i _
    exact ((D i).continuous.comp M.continuous).norm
  refine (actual_original_core_in_source_submodule_denseRange S 1 SX hSX).induction_on x
    (isClosed_le M.continuous.norm
      (continuous_const.mul (((J.continuous.comp M.continuous).norm).add hSum))) ?_
  exact hCore

/-- The completed native estimate transports through the already supplied
IX. The resulting cutoff is exactly IX.symm ∘ M ∘ IX, and the reads use the
same M and the same native point; no local source carrier is replaced. -/
theorem same_completed_native_cutoff_estimate_transports_through_the_given_IX
    {X SX F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup SX] [NormedSpace ℝ SX]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (IX : X ≃L[ℝ] SX) (M : SX →L[ℝ] SX)
    (J : SX →L[ℝ] F) (D : Fin 4 → SX →L[ℝ] F)
    (C : ℝ) (hC : 0 < C)
    (hBound : ∀ z : SX, ‖M z‖ ≤ C * (‖J (M z)‖ + ∑ i : Fin 4, ‖D i (M z)‖)) :
    let MX := IX.symm.toContinuousLinearMap.comp (M.comp IX.toContinuousLinearMap)
    ∃ C' : ℝ, 0 < C' ∧ ∀ x : X,
      IX (MX x) = M (IX x) ∧
      ‖MX x‖ ≤ C' * (‖J (M (IX x))‖ + ∑ i : Fin 4, ‖D i (M (IX x))‖) := by
  intro MX
  let C' := (‖IX.symm.toContinuousLinearMap‖ + 1) * C
  refine ⟨C', mul_pos (by positivity) hC, ?_⟩
  intro x
  refine ⟨IX.apply_symm_apply _, ?_⟩
  have hFirst : ‖MX x‖ ≤ ‖IX.symm.toContinuousLinearMap‖ * ‖M (IX x)‖ :=
    IX.symm.toContinuousLinearMap.le_opNorm _
  have hSecond := mul_le_mul_of_nonneg_left (hBound (IX x))
    (norm_nonneg IX.symm.toContinuousLinearMap)
  have hNonneg : 0 ≤ ‖J (M (IX x))‖ + ∑ i : Fin 4, ‖D i (M (IX x))‖ := by
    positivity
  dsimp only [C']
  nlinarith

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompletedCutoffNorm
