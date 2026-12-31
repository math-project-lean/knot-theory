import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFrozenPeriodicResolvent
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically

noncomputable section
open Filter
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyHasItsExactTwoPeriodicParametrixDefects

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1145:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_13af5a66fd85_B1145_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem scalar_neumann_inverse {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (E : W →L[ℝ] W) (r : ℝ) (hE : ‖E‖ ≤ r) (hr : r < 1) :
    let I := ContinuousLinearMap.id ℝ W
    ∃ R : W →L[ℝ] W, R.comp (I + E) = I ∧ (I + E).comp R = I ∧ ‖R‖ ≤ (1-r)⁻¹ := by
  intro I
  have hneg : ‖(-E : W →L[ℝ] W)‖ < 1 := by
    simpa only [ContinuousLinearMap.opNorm_neg] using hE.trans_lt hr
  have hUnit : IsUnit (I + E) := by
    simpa only [I,sub_neg_eq_add,ContinuousLinearMap.one_def] using
      (isUnit_one_sub_of_norm_lt_one (R := W →L[ℝ] W) hneg)
  obtain ⟨unit,hUnitVal⟩ := hUnit
  let R : W →L[ℝ] W := ↑(unit⁻¹)
  have hLeft : R.comp (I + E) = I := unit.inv_mul_of_eq hUnitVal
  have hRight : (I + E).comp R = I := unit.mul_inv_of_eq hUnitVal
  have hRE : R + R.comp E = I := by
    simpa only [ContinuousLinearMap.comp_add,I,ContinuousLinearMap.comp_id] using hLeft
  have hRId : R = I - R.comp E := eq_sub_of_add_eq hRE
  have hRComp : ‖R.comp E‖ ≤ ‖R‖ * r :=
    (R.opNorm_comp_le E).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
  have hRNorm : ‖R‖ ≤ 1 + ‖R‖ * r := by
    calc
      ‖R‖ = ‖I - R.comp E‖ := congrArg norm hRId
      _ ≤ ‖I‖ + ‖R.comp E‖ := norm_sub_le _ _
      _ ≤ 1 + ‖R‖ * r := add_le_add ContinuousLinearMap.norm_id_le hRComp
  refine ⟨R,hLeft,hRight,?_⟩
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hr)).2
  nlinarith only [hRNorm]

run_cmd recordBoundary "ACTUAL_REAL_NEUMANN_RIGHT_AND_LEFT_INVERSE_NORM"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem same_frozen_scalar_H2_graph_gives_both_exact_actual_body_parametrix_defects :
∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W],
  ∀ (J : W →L[ℝ] W) (D : Fin 4 → W →L[ℝ] W)
    (D2 : Fin 4 → Fin 4 → W →L[ℝ] W),
    J - (∑ i : Fin 4, D2 i i) = ContinuousLinearMap.id ℝ W →
    IsCompactOperator J → (∀ i, IsCompactOperator (D i)) →
    (∀ i j, ‖D2 i j‖ ≤ 1) →
    ∀ (a : Fin 4 → Fin 4 → W →L[ℝ] W) (b : Fin 4 → W →L[ℝ] W)
      (c : W →L[ℝ] W) (ε : ℝ),
      0 ≤ ε → 16 * ε < 1 → (∀ i j, ‖a i j‖ ≤ ε) →
      let K := (∑ i : Fin 4, (b i).comp (D i)) + c.comp J - J;
      let E := ∑ i : Fin 4, ∑ j : Fin 4, (a i j).comp (D2 i j);
      let I := ContinuousLinearMap.id ℝ W;
      let P := (-(∑ i : Fin 4, D2 i i)) + E +
        (∑ i : Fin 4, (b i).comp (D i)) + c.comp J;
      P = I + E + K ∧ IsCompactOperator K ∧
      ∃ R : W →L[ℝ] W,
        R.comp (I + E) = I ∧ (I + E).comp R = I ∧
        ‖R‖ ≤ (1 - 16 * ε)⁻¹ ∧
        I - R.comp P = -(R.comp K) ∧ I - P.comp R = -(K.comp R) ∧
        IsCompactOperator (I - R.comp P) ∧ IsCompactOperator (I - P.comp R) ∧
        IsCompactOperator (J.comp R) ∧ (∀ i, IsCompactOperator ((D i).comp R))
:= by
  classical
  intro W _ _ _ J D D2 hFrozen hJ hD hD2 a b c ε hε hSmall ha K E I P
  have hSplit : P = I + E + K := by
    have hI : I = J - (∑ i : Fin 4, D2 i i) := hFrozen.symm
    rw [hI]
    dsimp only [P,K]
    abel
  have hCompactSum (s : Finset (Fin 4)) : IsCompactOperator (∑ i ∈ s, (b i).comp (D i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : W → W))
    | insert i s hNotMem ih =>
      rw [Finset.sum_insert hNotMem]
      exact ((hD i).clm_comp (b i)).add ih
  have hK : IsCompactOperator K :=
    ((hCompactSum Finset.univ).add (hJ.clm_comp c)).sub hJ
  have hTerm (i j : Fin 4) : ‖(a i j).comp (D2 i j)‖ ≤ ε := by
    calc
      _ ≤ ‖a i j‖ * ‖D2 i j‖ := (a i j).opNorm_comp_le (D2 i j)
      _ ≤ ε * 1 := mul_le_mul (ha i j) (hD2 i j) (norm_nonneg _) hε
      _ = ε := mul_one _
  have hE : ‖E‖ ≤ 16 * ε := by
    calc
      _ ≤ ∑ i : Fin 4, ‖∑ j : Fin 4, (a i j).comp (D2 i j)‖ :=
        norm_sum_le Finset.univ _
      _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, ε := Finset.sum_le_sum (fun i _ => by
        exact (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun j _ => hTerm i j)))
      _ = 16 * ε := by norm_num [Finset.sum_const,nsmul_eq_mul,Fintype.card_fin] <;> ring
  run_tac liftM (recordBoundary "SAME_MASS_COMPENSATOR_AND_ALL_SIXTEEN_PRINCIPAL_TERMS")
  obtain ⟨R,hLeft,hRight,hRNorm⟩ := scalar_neumann_inverse E (16*ε) hE hSmall
  have hLeftVal : R.comp P = I + R.comp K := by
    rw [hSplit,ContinuousLinearMap.comp_add,hLeft]
  have hRightVal : P.comp R = I + K.comp R := by
    rw [hSplit,ContinuousLinearMap.add_comp,hRight]
  have hLeftDefect : I - R.comp P = -(R.comp K) := by
    rw [hLeftVal]
    abel
  have hRightDefect : I - P.comp R = -(K.comp R) := by
    rw [hRightVal]
    abel
  have hCLeft : IsCompactOperator (I - R.comp P) := by
    rw [hLeftDefect]
    exact (hK.clm_comp R).neg
  have hCRight : IsCompactOperator (I - P.comp R) := by
    rw [hRightDefect]
    exact (hK.comp_clm R).neg
  exact ⟨hSplit,hK,R,hLeft,hRight,hRNorm,hLeftDefect,hRightDefect,
    hCLeft,hCRight,hJ.comp_clm R,fun i => (hD i).comp_clm R⟩

run_cmd recordBoundary "EXACT_BOTH_PERIODIC_PARAMETRIX_DEFECTS_AND_COMPACT_RESTORATIONS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyHasItsExactTwoPeriodicParametrixDefects
