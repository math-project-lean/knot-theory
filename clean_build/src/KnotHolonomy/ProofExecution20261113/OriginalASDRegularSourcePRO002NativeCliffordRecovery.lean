import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

run_cmd do
  let out ← liftM IO.getStderr
  liftM <| out.putStrLn "V003_NATIVE_CLIFFORD_IMPORTS_LOADED"
  liftM out.flush


open private modelRows modelRowsValue modelExterior modelEntry from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private wedgeCoeff unitVec from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped Topology BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordRecovery

abbrev NativeValue (p : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0

abbrev NativeRows := WithLp 2 (NativeValue 0 × NativeValue 2)

private def recoveryValue (b : NativeValue 1) (y : NativeRows) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i => ∑ c : Fin ASDDomains.coefficientDimension,
    (b.ofLp (![i],c) * y.ofLp.1 (Fin.elim0,c) +
      2 * ∑ j : Fin 4, y.ofLp.2 (![i,j],c) * b.ofLp (![j],c))

/-- The literal contraction of a native source zero row against its scalar and
full rank-two target rows. This fixed bilinear map does not use an orientation
sign or a preferred frame transition. -/
def nativeDirectionRecovery : NativeValue 1 →L[ℝ] NativeRows →L[ℝ]
    EuclideanSpace ℝ (Fin 4) :=
  (LinearMap.mk₂ ℝ recoveryValue
    (by
      intro b d y
      apply PiLp.ext
      intro i
      simp only [recoveryValue, PiLp.toLp_apply, WithLp.ofLp_add, Pi.add_apply,
        PiLp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      ring)
    (by
      intro a b y
      apply PiLp.ext
      intro i
      simp only [recoveryValue, PiLp.toLp_apply, WithLp.ofLp_smul, Pi.smul_apply,
        PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add,
        mul_assoc, mul_left_comm, mul_comm] <;> ring)
    (by
      intro b y z
      apply PiLp.ext
      intro i
      simp only [recoveryValue, PiLp.toLp_apply, WithLp.ofLp_add, Prod.fst_add,
        Prod.snd_add, Pi.add_apply, PiLp.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib]
      ring)
    (by
      intro a b y
      apply PiLp.ext
      intro i
      simp only [recoveryValue, PiLp.toLp_apply, WithLp.ofLp_smul, Prod.smul_fst,
        Prod.smul_snd, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_add, mul_assoc, mul_left_comm, mul_comm] <;> ring)).toContinuousBilinearMap

run_cmd do
  let out ← liftM IO.getStderr
  liftM <| out.putStrLn "V003_NATIVE_CLIFFORD_BILINEAR_READY"
  liftM out.flush

private theorem native_value_norm_sq_by_color (p : ℕ) (v : NativeValue p) :
    ‖v‖ ^ 2 = ∑ c : Fin ASDDomains.coefficientDimension,
      ∑ w : Fin p → Fin 4, (v.ofLp (w,c)) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem rank_one_sum (F : (Fin 1 → Fin 4) → ℝ) :
    (∑ w, F w) = ∑ i : Fin 4, F ![i] := by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
  intro w
  congr 1
  funext i
  fin_cases i
  rfl

private theorem original_slot_apply (v : NativeValue 1) (i : Fin 4)
    (c : Fin ASDDomains.coefficientDimension) :
    (originalCFCCoefficientSlot ASDDomains.coefficientDimension 1 (fun _ => i) v).ofLp c =
      v.ofLp (![i],c) := by
  have h : (fun _ : Fin 1 => i) = ![i] := by
    funext k
    fin_cases k
    rfl
  exact congrArg (fun w : Fin 1 → Fin 4 => v.ofLp (w,c)) h

private theorem model_entry_color (ξ : Fin 4 → ℝ) (b : NativeValue 1)
    (i j : Fin 4) (c : Fin ASDDomains.coefficientDimension) :
    (modelEntry ξ b i j).ofLp c = ξ i * b.ofLp (![j],c) := by
  change (ξ i • originalCFCCoefficientSlot ASDDomains.coefficientDimension 1
    (fun _ => j) b).ofLp c = _
  simp only [PiLp.smul_apply, smul_eq_mul, original_slot_apply]

private theorem model_scalar_row (sign : ℝ) (ξ : Fin 4 → ℝ) (b : NativeValue 1)
    (c : Fin ASDDomains.coefficientDimension) :
    (modelRowsValue sign ξ b).ofLp.1 (Fin.elim0,c) =
      ∑ j : Fin 4, ξ j * b.ofLp (![j],c) := by
  change (∑ j : Fin 4, modelEntry ξ b j j).ofLp c = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, PiLp.add_apply, PiLp.zero_apply, model_entry_color,
    add_zero]

private theorem model_two_row (sign : ℝ) (ξ : Fin 4 → ℝ) (b : NativeValue 1)
    (i j : Fin 4) (c : Fin ASDDomains.coefficientDimension) :
    (modelRowsValue sign ξ b).ofLp.2 (![i,j],c) =
      (1 / 2 : ℝ) * (ξ i * b.ofLp (![j],c) - ξ j * b.ofLp (![i],c) +
        sign * ∑ k : Fin 6, wedgeCoeff (unitVec i) (unitVec j) k *
          (ξ (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) *
            b.ofLp (![ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)],c) -
           ξ (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) *
            b.ofLp (![ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)],c))) := by
  change ((1 / 2 : ℝ) • (modelExterior ξ b i j +
    sign • ∑ k : Fin 6, wedgeCoeff (unitVec i) (unitVec j) k •
      modelExterior ξ b
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))).ofLp c = _
  simp only [modelExterior, Fin.sum_univ_succ, Fin.sum_univ_zero, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.zero_apply, model_entry_color, smul_eq_mul, add_zero]

run_cmd do
  let out ← liftM IO.getStderr
  liftM <| out.putStrLn "V003_NATIVE_CLIFFORD_COMPONENTS_READY"
  liftM out.flush

/-- The original self-dual cutoff symbol has an orientation-independent left
reconstruction. The Hodge term contracts to zero with the same source row,
including at zeros of that row. -/
theorem the_same_native_cutoff_rows_recover_their_direction_without_orientation_measurability
    (sign : ℝ) (ξ : Fin 4 → ℝ) (b : NativeValue 1) :
    nativeDirectionRecovery b (modelRows sign ξ b) =
      ‖b‖ ^ 2 • (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin 4)) := by
  change EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension) at b
  change recoveryValue b (modelRowsValue sign ξ b) = _
  apply PiLp.ext
  intro i
  change (∑ c : Fin ASDDomains.coefficientDimension,
    (b.ofLp (![i],c) * (modelRowsValue sign ξ b).ofLp.1 (Fin.elim0,c) +
      2 * ∑ j : Fin 4, (modelRowsValue sign ξ b).ofLp.2 (![i,j],c) * b.ofLp (![j],c))) =
    ‖b‖ ^ 2 * ξ i
  rw [native_value_norm_sq_by_color 1, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [rank_one_sum]
  rw [model_scalar_row]
  simp_rw [model_two_row]
  let B : Fin 4 → ℝ := fun j => b.ofLp (![j],c)
  change B i * (∑ j : Fin 4, ξ j * B j) +
    2 * (∑ j : Fin 4, ((1 / 2 : ℝ) * (ξ i * B j - ξ j * B i +
      sign * ∑ k : Fin 6, wedgeCoeff (unitVec i) (unitVec j) k *
        (ξ (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) *
          B (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) -
         ξ (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) *
          B (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))))) * B j) =
      (∑ j : Fin 4, B j ^ 2) * ξ i
  clear_value B
  fin_cases i <;>
    norm_num [wedgeCoeff, unitVec, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
      ASDGeometry.complementaryPair, Fin.sum_univ_succ] <;> ring

run_cmd do
  let out ← liftM IO.getStderr
  liftM <| out.putStrLn "V003_NATIVE_CLIFFORD_RECONSTRUCTION_READY"
  liftM out.flush

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordRecovery
