import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

local instance b383ExponentTop : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombGradientPerturbation

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B383:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a52f62e34440_B383_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B383" then
    IO.FS.withFile "B383_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev EVolume : Measure E4 := volume
private abbrev ScalarLp (p : ENNReal) := Lp ℝ p EVolume
private abbrev JetLp (p : ENNReal) := Fin 4 → Fin 4 → ScalarLp p

section ScalarProduct

variable {α β γ : ENNReal} [Fact (1 ≤ α)] [Fact (1 ≤ β)] [Fact (1 ≤ γ)]
  [ENNReal.HolderTriple α β γ]

private def mulFixed (a : ScalarLp α) : ScalarLp β →L[ℝ] ScalarLp γ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL EVolume α β γ a

private theorem mulFixed_ae (a : ScalarLp α) (f : ScalarLp β) :
    (fun x : E4 => mulFixed (γ := γ) a f x) =ᵐ[EVolume] fun x : E4 => a x * f x := by
  exact (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := γ) a f

private theorem mulFixed_norm (a : ScalarLp α) (f : ScalarLp β) :
    ‖mulFixed (γ := γ) a f‖ ≤ ‖a‖ * ‖f‖ := by
  calc
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖a‖ * ‖f‖ :=
      (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le a f
    _ ≤ 1 * ‖a‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) (norm_nonneg a))
        (norm_nonneg f)
    _ = _ := by rw [one_mul]

end ScalarProduct


private def gradientReadout {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (d : Fin m) (j i : Fin 4) : (Fin m → JetLp p) →L[ℝ] ScalarLp p :=
  let color : (Fin m → JetLp p) →L[ℝ] JetLp p := ContinuousLinearMap.proj d
  let direction : JetLp p →L[ℝ] (Fin 4 → ScalarLp p) := ContinuousLinearMap.proj j
  let component : (Fin 4 → ScalarLp p) →L[ℝ] ScalarLp p := ContinuousLinearMap.proj i
  component.comp (direction.comp color)

private theorem gradientReadout_norm {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (w : Fin m → JetLp p) (d : Fin m) (j i : Fin 4) :
    ‖gradientReadout d j i w‖ ≤ ‖w‖ := by
  change ‖w d j i‖ ≤ ‖w‖
  exact (norm_le_pi_norm (w d j) i).trans
    ((norm_le_pi_norm (w d) j).trans (norm_le_pi_norm w d))

run_cmd recordBoundary "ACTUAL_HOLDER_MULTIPLICATION_AND_GRADIENT_TENSOR_PROJECTIONS_END"

private theorem sum_norm_le_uniform {ι F : Type} [Fintype ι] [SeminormedAddCommGroup F]
    (f : ι → F) (B : ℝ) (hB : ∀ i, ‖f i‖ ≤ B) :
    ‖∑ i, f i‖ ≤ (Fintype.card ι : ℝ) * B :=
  (norm_sum_le (Finset.univ : Finset ι) f).trans (by
    calc
      _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun i _ => hB i
      _ = _ := by simp)

private theorem lp_sum_ae {ι : Type} [Fintype ι] {p : ENNReal}
    (u : ι → ScalarLp p) (f : ι → E4 → ℝ)
    (hf : ∀ i, (fun x : E4 => u i x) =ᵐ[EVolume] f i) :
    (fun x : E4 => (∑ i, u i) x) =ᵐ[EVolume] fun x : E4 => ∑ i, f i x := by
  apply (Lp.coeFn_fun_finsetSum Finset.univ u).trans
  filter_upwards [ae_all_iff.2 hf] with x hx
  exact Finset.sum_congr rfl (fun i _ => hx i)


theorem original_finite_color_coulomb_gradient_perturbation :
    let μ : Measure E4 := volume;
      ∀ (p : ENNReal) [Fact (1 ≤ p)] [ENNReal.HolderTriple ⊤ p p],
        ∀ (m : ℕ),
          let V := Fin m → Fin 4 → Lp ℝ p μ;
          let J := Fin m → Fin 4 → Fin 4 → Lp ℝ p μ;
          ∀ (K : Set E4), IsCompact K →
            ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
              (M_E : ℝ), 0 ≤ M_E →
              (∀ c a d j i, ‖E c a d j i‖ ≤ M_E) →
              (∀ c a d j i, (fun x : E4 => E c a d j i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
              ∃ P : J →L[ℝ] V,
                ‖P‖ ≤ (m : ℝ) * (16 * M_E) ∧
                ∀ (w : J) (c : Fin m) (a : Fin 4),
                  ((fun x : E4 => P w c a x) =ᵐ[μ]
                    (fun x : E4 => ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
                      E c a d j i x * w d j i x)) ∧
                  (fun x : E4 => P w c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ) := by
  intro μ p hp hpHolder m V J K hK E M_E hM hE hSupp
  let term (c : Fin m) (a : Fin 4) (d : Fin m) (j i : Fin 4) : J →L[ℝ] ScalarLp p :=
    (mulFixed (E c a d j i)).comp (gradientReadout d j i)
  let P : J →L[ℝ] V := ContinuousLinearMap.pi fun c => ContinuousLinearMap.pi fun a =>
    ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, term c a d j i
  have hValue (w : J) (c : Fin m) (a : Fin 4) :
      P w c a = ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, term c a d j i w := by
    change (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, term c a d j i) w = _
    simp only [sum_apply]
  refine ⟨P, ?_, ?_⟩
  · have hConst : 0 ≤ (m : ℝ) * (16 * M_E) := by positivity
    apply ContinuousLinearMap.opNorm_le_bound _ hConst
    intro w
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hConst (norm_nonneg w))).2
    intro c
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hConst (norm_nonneg w))).2
    intro a
    have hTerm (d : Fin m) (j i : Fin 4) : ‖term c a d j i w‖ ≤ M_E * ‖w‖ := by
      change ‖mulFixed (γ := p) (E c a d j i) (gradientReadout d j i w)‖ ≤ _
      exact (mulFixed_norm _ _).trans
        (mul_le_mul (hE c a d j i) (gradientReadout_norm w d j i) (norm_nonneg _) hM)
    have hSum :
        ‖∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, term c a d j i w‖ ≤
          (m : ℝ) * (4 * (4 * (M_E * ‖w‖))) := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using
        (sum_norm_le_uniform (fun d : Fin m => ∑ j : Fin 4, ∑ i : Fin 4, term c a d j i w)
          ((Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) * (M_E * ‖w‖)))
          (fun d => sum_norm_le_uniform _ _ (fun j => sum_norm_le_uniform _ _ (hTerm d j))))
    rw [hValue]
    exact hSum.trans (le_of_eq (by ring))
  · intro w c a
    let f (d : Fin m) (j i : Fin 4) (x : E4) := E c a d j i x * w d j i x
    have hProduct (d : Fin m) (j i : Fin 4) :
        (fun x : E4 => term c a d j i w x) =ᵐ[μ] f d j i :=
      mulFixed_ae (E c a d j i) (w d j i)
    have hPoint : (fun x : E4 => P w c a x) =ᵐ[μ]
        fun x : E4 => ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, f d j i x := by
      rw [hValue]
      exact lp_sum_ae _ _ (fun d => lp_sum_ae _ _ (fun j => lp_sum_ae _ _ (hProduct d j)))
    refine ⟨hPoint, Filter.EventuallyEq.trans (ae_restrict_of_ae (s := Kᶜ) hPoint) ?_⟩
    have hCoefficientsZero : ∀ᵐ x : E4 ∂(μ.restrict Kᶜ),
        ∀ (d : Fin m) (j i : Fin 4), E c a d j i x = 0 :=
      ae_all_iff.2 fun d => ae_all_iff.2 fun j => ae_all_iff.2 fun i => hSupp c a d j i
    filter_upwards [hCoefficientsZero] with x hx
    simp only [f, hx, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

run_cmd recordBoundary "EXACT_FINITE_COLOR_GRADIENT_OPERATOR_NORM_AND_AE_SUPPORT_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombGradientPerturbation

set_option linter.ambiguousOpen false
