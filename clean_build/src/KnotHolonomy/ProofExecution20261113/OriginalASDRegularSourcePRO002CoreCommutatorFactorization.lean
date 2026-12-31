import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Abel

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreCommutatorFactorization

/-- A bound on the same dense core factors a bounded row through its actual
Hilbert-space read. No pointwise matrix measurability is needed: the row is
already an operator into the supplied complete target. -/
theorem same_dense_core_bound_factors_through_the_actual_hilbert_read
    {X H Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (core : Set X) (hCore : Dense core)
    (J : X →L[ℝ] H) (C : X →L[ℝ] Y) (b : ℝ) (hb : 0 ≤ b)
    (hBound : ∀ x ∈ core, ‖C x‖ ≤ b * ‖J x‖) :
    ∃ D : H →L[ℝ] Y, ‖D‖ ≤ b ∧ D.comp J = C ∧
      (IsCompactOperator J → IsCompactOperator C) := by
  classical
  have hClosed : IsClosed {x : X | ‖C x‖ ≤ b * ‖J x‖} :=
    isClosed_le C.continuous.norm (continuous_const.mul J.continuous.norm)
  have hAll : ∀ x : X, ‖C x‖ ≤ b * ‖J x‖ := by
    have hs : closure core ⊆ {x : X | ‖C x‖ ≤ b * ‖J x‖} :=
      closure_minimal hBound hClosed
    rw [hCore.closure_eq] at hs
    exact fun x => hs (Set.mem_univ x)
  let M : Submodule ℝ H := J.range.topologicalClosure
  let e : X →ₗ[ℝ] M := J.toLinearMap.codRestrict M
    (fun x => J.range.le_topologicalClosure (LinearMap.mem_range_self J.toLinearMap x))
  have hRange : Subtype.val '' Set.range e = Set.range J := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, ⟨x, rfl⟩, rfl⟩
  have hDense : DenseRange e := by
    rw [DenseRange, Subtype.dense_iff]
    change closure (Set.range J) ⊆ closure (Subtype.val '' Set.range e)
    exact closure_mono hRange.symm.subset
  let D0 : M →L[ℝ] Y := C.toLinearMap.extendOfNorm e
  have hD0 : ‖D0‖ ≤ b :=
    LinearMap.opNorm_extendOfNorm_le hDense hb (fun x => hAll x)
  let D : H →L[ℝ] Y := D0.comp M.orthogonalProjectionOnto
  have hD : ‖D‖ ≤ b := by
    calc
      ‖D‖ ≤ ‖D0‖ * ‖M.orthogonalProjectionOnto‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ b * 1 := mul_le_mul hD0 M.orthogonalProjectionOnto_norm_le M.orthogonalProjectionOnto.opNorm_nonneg hb
      _ = b := mul_one _
  have hComp : D.comp J = C := by
    ext x : 1
    change D0 (M.orthogonalProjectionOnto (J x)) = C x
    have hp : M.orthogonalProjectionOnto (J x) = e x :=
      M.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
    rw [hp]
    exact LinearMap.extendOfNorm_eq hDense ⟨b, fun x => hAll x⟩ x
  refine ⟨D, hD, hComp, ?_⟩
  intro hJ
  rw [← hComp]
  exact hJ.clm_comp D

/-- The commutator's original L2 rows already provide measurability. A bounded
pointwise symbol on the compact overlap gives the factorization through the
same sharp native read even when the symbol was not separately assumed
measurable. -/
theorem same_l2_core_rows_factor_from_the_literal_overlap_symbol_bound
    {P N W X : Type*} [MeasurableSpace P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure P) (core : Set X) (hCore : Dense core)
    (B : Set P) (σ : P → N →L[ℝ] W) (b : ℝ) (hb : 0 ≤ b)
    (hσ : ∀ p ∈ B, ‖σ p‖ ≤ b) (hOff : ∀ p ∉ B, σ p = 0)
    (value J : X →L[ℝ] Lp N 2 μ) (C : X →L[ℝ] Lp W 2 μ)
    (hJ : ∀ x, (fun p => J x p) =ᵐ[μ] B.indicator (fun p => value x p))
    (hC : ∀ x ∈ core, (fun p => C x p) =ᵐ[μ] fun p => σ p (value x p)) :
    ∃ D : Lp N 2 μ →L[ℝ] Lp W 2 μ, ‖D‖ ≤ b ∧ D.comp J = C ∧
      (IsCompactOperator J → IsCompactOperator C) := by
  apply same_dense_core_bound_factors_through_the_actual_hilbert_read core hCore J C b hb
  intro x hx
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hC x hx, hJ x] with p hCp hJp
  rw [hCp, hJp]
  by_cases hp : p ∈ B
  · rw [Set.indicator_of_mem hp]
    exact ((σ p).le_opNorm (value x p)).trans
      (mul_le_mul_of_nonneg_right (hσ p hp) (norm_nonneg _))
  · simp only [hOff p hp, zero_apply, Set.indicator_of_notMem hp, norm_zero, mul_zero, le_rfl]

/-- The same argument applies to a local target with its literal bounded
retraction, so a separate measurable extension of the symbol is unnecessary. -/
theorem same_core_rows_factor_back_into_the_actual_local_target
    {P N W X YL : Type*} [MeasurableSpace P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL]
    (μ : Measure P) (core : Set X) (hCore : Dense core)
    (B : Set P) (σ : P → N →L[ℝ] W) (b : ℝ) (hb : 0 ≤ b)
    (hσ : ∀ p ∈ B, ‖σ p‖ ≤ b) (hOff : ∀ p ∉ B, σ p = 0)
    (value J : X →L[ℝ] Lp N 2 μ) (C : X →L[ℝ] YL)
    (readN : YL →L[ℝ] Lp W 2 μ) (retractN : Lp W 2 μ →L[ℝ] YL)
    (hRet : retractN.comp readN = ContinuousLinearMap.id ℝ YL)
    (hJ : ∀ x, (fun p => J x p) =ᵐ[μ] B.indicator (fun p => value x p))
    (hC : ∀ x ∈ core, (fun p => readN (C x) p) =ᵐ[μ] fun p => σ p (value x p)) :
    ∃ D : Lp N 2 μ →L[ℝ] YL,
      ‖D‖ ≤ ‖retractN‖ * b ∧ D.comp J = C ∧
      (IsCompactOperator J → IsCompactOperator C) := by
  obtain ⟨D0, hb0, hD0, _⟩ :=
    same_l2_core_rows_factor_from_the_literal_overlap_symbol_bound μ core hCore B σ b hb
      hσ hOff value J (readN.comp C) hJ hC
  let D := retractN.comp D0
  have hBound : ‖D‖ ≤ ‖retractN‖ * b :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hb0 (norm_nonneg _))
  have hComp : D.comp J = C := by
    change (retractN.comp D0).comp J = C
    rw [ContinuousLinearMap.comp_assoc, hD0, ← ContinuousLinearMap.comp_assoc,
      hRet, ContinuousLinearMap.id_comp]
  refine ⟨D, hBound, hComp, ?_⟩
  intro hCompact
  rw [← hComp]
  exact hCompact.clm_comp D

/-- The two literal core commutator norm estimates yield the exact signed
identities on the entire original and local graphs. -/
theorem the_two_actual_core_bounds_supply_the_same_global_commutator_identities
    {X XL H Y YL : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup XL] [NormedSpace ℝ XL]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL] [CompleteSpace YL]
    (core : Set X) (coreL : Set XL) (hCore : Dense core) (hCoreL : Dense coreL)
    (P₀ : X →L[ℝ] Y) (Pi : XL →L[ℝ] YL)
    (sIn : X →L[ℝ] XL) (sOut : XL →L[ℝ] X)
    (tIn : Y →L[ℝ] YL) (tOut : YL →L[ℝ] Y)
    (Jg : X →L[ℝ] H) (Jh : XL →L[ℝ] H)
    (bg bh : ℝ) (hbg : 0 ≤ bg) (hbh : 0 ≤ bh)
    (hGlobal : ∀ x ∈ core, ‖Pi (sIn x) - tIn (P₀ x)‖ ≤ bg * ‖Jg x‖)
    (hLocal : ∀ x ∈ coreL, ‖P₀ (sOut x) - tOut (Pi x)‖ ≤ bh * ‖Jh x‖) :
    ∃ (Dg : H →L[ℝ] YL) (Dh : H →L[ℝ] Y),
      ‖Dg‖ ≤ bg ∧ ‖Dh‖ ≤ bh ∧
      tIn.comp P₀ = Pi.comp sIn - Dg.comp Jg ∧
      P₀.comp sOut = tOut.comp Pi + Dh.comp Jh ∧
      (IsCompactOperator Jg → IsCompactOperator (Dg.comp Jg)) ∧
      (IsCompactOperator Jh → IsCompactOperator (Dh.comp Jh)) := by
  obtain ⟨Dg, hg, hDg, _⟩ :=
    same_dense_core_bound_factors_through_the_actual_hilbert_read core hCore Jg
      (Pi.comp sIn - tIn.comp P₀) bg hbg hGlobal
  obtain ⟨Dh, hh, hDh, _⟩ :=
    same_dense_core_bound_factors_through_the_actual_hilbert_read coreL hCoreL Jh
      (P₀.comp sOut - tOut.comp Pi) bh hbh hLocal
  refine ⟨Dg, Dh, hg, hh, ?_, ?_, fun hc => hc.clm_comp Dg, fun hc => hc.clm_comp Dh⟩
  · rw [hDg]
    abel
  · rw [hDh]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreCommutatorFactorization
