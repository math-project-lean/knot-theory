import NegativeMatrixMultiplier
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace SchwartzMap
open MeasureTheory Filter
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalPositiveCompactMatrixMultiplier
open P038.FourierCompletedMatrix P038.FourierCompletionEnergy
namespace P038.MatrixUniformBounds
private abbrev coefficientLp := nativeMatrixHelper% matrixLp
private abbrev coefficientLp_ae := nativeMatrixHelper% matrixLp_eval
private abbrev coefficientLp_bound := nativeMatrixHelper% matrixLp_le
private abbrev sumLp_ae := nativeMatrixHelper% sumLp_eval
private abbrev sumLp_bound := nativeMatrixHelper% sumLp_le
private abbrev ordered_continuous := nativeMatrixHelper% ord_cont
private abbrev finiteEnergy_bound := nativeMatrixHelper% energy_of_common_rows
variable {d r t m : ℕ}

theorem productJet_energy_uniform (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ (a : JetIndex d m) (x : NativeE d), ‖orderedMatrixWord A a.2 x‖ ≤ M)
    (J : WeakJetData d r m) :
    (∑ a : JetIndex d m, ‖(productJet A hA P hP hAsupp J).slot a‖^2) ≤
      finiteEnergyConstant d m M *
        (∑ a : JetIndex d m, ‖J.slot a‖^2) := by
  classical
  let B (a : JetIndex d m) : NativeE d → (NativeE r →L[ℝ] NativeE t) := orderedMatrixWord A a.2
  have hBc (a : JetIndex d m) : Continuous (B a) :=
    ordered_continuous A hA (Nat.le_of_lt_succ a.1.isLt) a.2
  let L (a : JetIndex d m) : ChartL2 d r →L[ℝ] ChartL2 d t :=
    coefficientLp (B a) (hBc a) M hM (hB a)
  let I (a : JetIndex d m) := originalOrderedMatrixSplits a.1.val a.2
  let V (a : JetIndex d m) : ChartL2 d t :=
    ((I a).map (fun s => L (originalMatrixLeftSlot a s) (J.slot (originalMatrixRightSlot a s)))).sum
  have hV (a : JetIndex d m) :
      (fun x : NativeE d => V a x) =ᵐ[volume] originalMatrixWeakProductRow A J a := by
    apply sumLp_ae (I a)
    intro s
    exact coefficientLp_ae (B (originalMatrixLeftSlot a s))
      (hBc (originalMatrixLeftSlot a s)) M hM (hB (originalMatrixLeftSlot a s)) _
  have hslotEq (a : JetIndex d m) : (productJet A hA P hP hAsupp J).slot a = V a :=
    Lp.ext ((productJet_rows A hA P hP hAsupp J a).trans (hV a).symm)
  simp_rw [hslotEq]
  let S : ℝ := ∑ b : JetIndex d m, ‖J.slot b‖^2
  have hslot (b : JetIndex d m) : ‖J.slot b‖ ≤ Real.sqrt S := by
    have hb : ‖J.slot b‖^2 ≤ S :=
      Finset.single_le_sum (fun a _ => sq_nonneg ‖J.slot a‖) (Finset.mem_univ b)
    calc
      ‖J.slot b‖ = Real.sqrt (‖J.slot b‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hb
  have hRow (a : JetIndex d m) : ‖V a‖ ≤ ((I a).length : ℝ) * (M * Real.sqrt S) := by
    apply sumLp_bound (I a)
    intro s
    have hterm := coefficientLp_bound (B (originalMatrixLeftSlot a s))
      (hBc (originalMatrixLeftSlot a s)) M hM (hB (originalMatrixLeftSlot a s))
      (J.slot (originalMatrixRightSlot a s))
    exact hterm.trans (mul_le_mul_of_nonneg_left (hslot (originalMatrixRightSlot a s)) hM)
  exact finiteEnergy_bound J V M hM hRow

theorem productCompletion_bound_uniform (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ (a : JetIndex d m) (x : NativeE d), ‖orderedMatrixWord A a.2 x‖ ≤ M)
    (u : SchwartzGraphCompletion d r m) :
    ‖productCompletion A hA P hP hAsupp u‖ ≤
      completedMatrixConstant d m M * ‖u‖ := by
  have hIn := (completedWeakJet_energy_bounds d r m u).2
  have hOut := (completedWeakJet_energy_bounds d t m (productCompletion A hA P hP hAsupp u)).1
  rw [productCompletion_weakJet] at hOut
  have hEnergy := productJet_energy_uniform A hA P hP hAsupp M hM hB (completedWeakJet d r m u)
  have hC : 0 ≤ finiteEnergyConstant d m M := by
    unfold finiteEnergyConstant; positivity
  have hSq : ‖productCompletion A hA P hP hAsupp u‖^2 ≤
      (finiteEnergyConstant d m M * (m+1 : ℕ)) * ‖u‖^2 := by
    exact (hOut.trans hEnergy).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hIn hC)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  have hCm : 0 ≤ finiteEnergyConstant d m M * (m+1 : ℕ) :=
    mul_nonneg hC (Nat.cast_nonneg _)
  change _ ≤ (Real.sqrt (finiteEnergyConstant d m M * (m+1 : ℕ)) * ‖u‖)^2
  rw [mul_pow,Real.sq_sqrt hCm]
  exact hSq


theorem completedCompactMatrix_norm_uniform
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ (a : JetIndex d m) (x : NativeE d), ‖orderedMatrixWord A a.2 x‖ ≤ M) :
    ‖completedCompactMatrix A hA P hP hAsupp‖ ≤ completedMatrixConstant d m M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  exact productCompletion_bound_uniform A hA P hP hAsupp M hM hB

/-- Every translate of one fixed coefficient profile uses the SAME finite
Leibniz budget. No chosen per-translate bound enters this assertion. -/
theorem translated_ordered_bound
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (M : ℝ) (hB : ∀ (a : JetIndex d m) (x : NativeE d), ‖orderedMatrixWord A a.2 x‖ ≤ M)
    (y : NativeE d) (a : JetIndex d m) (x : NativeE d) :
    ‖orderedMatrixWord (fun z => A (z-y)) a.2 x‖ ≤ M := by
  unfold orderedMatrixWord
  rw [iteratedFDeriv_comp_sub]
  exact hB a (x-y)

theorem translated_completedCompactMatrix_norm
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (y : NativeE d)
    (P' : Set (NativeE d)) (hP' : IsCompact P')
    (hSupp' : tsupport (fun z => A (z-y)) ⊆ P') :
    ‖completedCompactMatrix (fun z => A (z-y))
      (hA.comp (contDiff_id.sub contDiff_const)) P' hP' hSupp'‖ ≤
      completedMatrixConstant d m (coefficientBound A hA P hP hAsupp) :=
  completedCompactMatrix_norm_uniform _ _ _ _ _ _
    (coefficientBound_spec A hA P hP hAsupp).1
    (translated_ordered_bound A _ (coefficientBound_spec A hA P hP hAsupp).2 y)

/-- The translated compact support is constructed from the fixed profile. -/
def translatedCarrier (P : Set (NativeE d)) (y : NativeE d) : Set (NativeE d) :=
  (fun z => z+y) '' P

theorem translatedCarrier_compact (P : Set (NativeE d)) (hP : IsCompact P) (y : NativeE d) :
    IsCompact (translatedCarrier P y) := hP.image (continuous_id.add continuous_const)

theorem translated_support (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (P : Set (NativeE d)) (hP : IsCompact P) (hAsupp : tsupport A ⊆ P) (y : NativeE d) :
    tsupport (fun z => A (z-y)) ⊆ translatedCarrier P y := by
  apply closure_minimal _ (translatedCarrier_compact P hP y).isClosed
  intro z hz
  exact ⟨z-y,hAsupp (subset_tsupport A hz),sub_add_cancel z y⟩

/-- A single profile bound is valid for EVERY translate, including the
actual completed operator and its exact real dual transpose. -/
theorem translated_positive_and_dual_uniform
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : NativeE d,
      let L := completedCompactMatrix (fun z => A (z-y))
        (hA.comp (contDiff_id.sub contDiff_const))
        (translatedCarrier P y) (translatedCarrier_compact P hP y)
        (translated_support A P hP hAsupp y)
      ‖L‖ ≤ C ∧ ∀ T : P038.NegativeFourierDual.Negative d t m,
        ‖P038.NegativeMatrixMultiplier.pullback L T‖ ≤ C * ‖T‖ := by
  refine ⟨completedMatrixConstant d m (coefficientBound A hA P hP hAsupp),Real.sqrt_nonneg _,?_⟩
  intro y L
  have hL : ‖L‖ ≤ completedMatrixConstant d m (coefficientBound A hA P hP hAsupp) :=
    translated_completedCompactMatrix_norm A hA P hP hAsupp y _ _ _
  exact ⟨hL,fun T => (P038.NegativeMatrixMultiplier.pullback_norm L T).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

end P038.MatrixUniformBounds
