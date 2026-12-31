import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false


namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombQuadraticPolarization

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B392:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_26d796ffe877_B392_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B392" then
    IO.FS.withFile "B392_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev EVolume : Measure E4 := volume
private abbrev ScalarLp (p : ENNReal) := Lp ℝ p EVolume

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



private theorem swap_color_coordinate_sums {m : ℕ}
    (f : Fin m → Fin 4 → Fin m → Fin 4 → ℝ) :
    (∑ e : Fin m, ∑ i : Fin 4, ∑ d : Fin m, ∑ j : Fin 4, f d j e i) =
      ∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4, f d j e i := by
  calc
    _ = ∑ e : Fin m, ∑ d : Fin m, ∑ i : Fin 4, ∑ j : Fin 4, f d j e i := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = ∑ d : Fin m, ∑ e : Fin m, ∑ i : Fin 4, ∑ j : Fin 4, f d j e i := Finset.sum_comm
    _ = ∑ d : Fin m, ∑ e : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, f d j e i := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm

private theorem pointwise_polarization {m : ℕ}
    (q : Fin m → Fin 4 → Fin m → Fin 4 → ℝ) (u : Fin m → Fin 4 → ℝ) (s : ℝ) :
    (∑ e : Fin m, ∑ i : Fin 4,
      (∑ d : Fin m, ∑ j : Fin 4, q d j e i * u d j) * (s * u e i)) =
      s * (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
        q d j e i * u d j * u e i) := by
  rw [← swap_color_coordinate_sums (fun d j e i => q d j e i * u d j * u e i)]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro j _
  ring

run_cmd recordBoundary "ACTUAL_HOLDER_MULTIPLICATION_AND_FINITE_POLARIZATION_ALGEBRA_END"

theorem original_coulomb_quadratic_cutoff_polarization :
    let μ : Measure E4 := volume;
      ∀ (p : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ (⊤ : ENNReal))] [ENNReal.HolderTriple ⊤ p p],
        ∀ (m : ℕ) (K : Set E4), IsCompact K →
          ∀ (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
            (a₀ : Fin m → Fin 4 → Lp ℝ p μ) (M_q M_a : ℝ),
            0 ≤ M_q → 0 ≤ M_a →
            (∀ c a d j e i, ‖q c a d j e i‖ ≤ M_q) →
            (∀ d j, ‖a₀ d j‖ ≤ M_a) →
            (∀ d j, (fun x : E4 => a₀ d j x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
            ∃ B : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ p μ,
              (∀ c a e i, ‖B c a e i‖ ≤ ((4 * m : ℕ) : ℝ) * (M_q * M_a)) ∧
              (∀ c a e i, (fun x : E4 => B c a e i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) ∧
              (∀ c a e i, (fun x : E4 => B c a e i x) =ᵐ[μ]
                (fun x : E4 => ∑ d : Fin m, ∑ j : Fin 4, q c a d j e i x * a₀ d j x)) ∧
              (∀ (χ ρ : E4 → ℝ) (u : Fin m → Fin 4 → E4 → ℝ),
                (∀ x : E4, χ x ≠ 0 → ρ x = 1) →
                (∀ d j, (fun x : E4 => a₀ d j x) =ᵐ[μ] (fun x : E4 => ρ x * u d j x)) →
                ∀ c a, (fun x : E4 => ∑ e : Fin m, ∑ i : Fin 4, B c a e i x * (χ x * u e i x)) =ᵐ[μ]
                  (fun x : E4 => χ x * (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
                    q c a d j e i x * u d j x * u e i x))) := by
  intro μ p hp hTop hHolder m K hK q a₀ M_q M_a hMq hMa hq ha hSupp
  let term (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) : ScalarLp p :=
    mulFixed (γ := p) (q c a d j e i) (a₀ d j)
  let B (c : Fin m) (a : Fin 4) (e : Fin m) (i : Fin 4) : ScalarLp p :=
    ∑ d : Fin m, ∑ j : Fin 4, term c a d j e i
  have hProduct (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) :
      (fun x : E4 => term c a d j e i x) =ᵐ[μ] (fun x : E4 => q c a d j e i x * a₀ d j x) :=
    mulFixed_ae (q c a d j e i) (a₀ d j)
  have hValue (c : Fin m) (a : Fin 4) (e : Fin m) (i : Fin 4) :
      (fun x : E4 => B c a e i x) =ᵐ[μ]
        (fun x : E4 => ∑ d : Fin m, ∑ j : Fin 4, q c a d j e i x * a₀ d j x) :=
    lp_sum_ae _ _ (fun d => lp_sum_ae _ _ (fun j => hProduct c a d j e i))
  refine ⟨B, ?_, ?_, hValue, ?_⟩
  · intro c a e i
    have hTerm (d : Fin m) (j : Fin 4) : ‖term c a d j e i‖ ≤ M_q * M_a :=
      (mulFixed_norm _ _).trans
        (mul_le_mul (hq c a d j e i) (ha d j) (norm_nonneg _) hMq)
    have hSum : ‖B c a e i‖ ≤ (m : ℝ) * (4 * (M_q * M_a)) := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using
        (sum_norm_le_uniform (fun d : Fin m => ∑ j : Fin 4, term c a d j e i)
          ((Fintype.card (Fin 4) : ℝ) * (M_q * M_a))
          (fun d => sum_norm_le_uniform _ _ (hTerm d)))
    refine hSum.trans (le_of_eq ?_)
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  · intro c a e i
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae (s := Kᶜ) (hValue c a e i)) ?_
    have hAll : ∀ᵐ x : E4 ∂(μ.restrict Kᶜ), ∀ (d : Fin m) (j : Fin 4), a₀ d j x = 0 :=
      ae_all_iff.2 fun d => ae_all_iff.2 fun j => hSupp d j
    filter_upwards [hAll] with x hx
    simp only [hx, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  · intro χ ρ u hρ hExtend c a
    have hAllValue : ∀ᵐ x : E4 ∂μ, ∀ (e : Fin m) (i : Fin 4),
        B c a e i x = ∑ d : Fin m, ∑ j : Fin 4, q c a d j e i x * a₀ d j x :=
      ae_all_iff.2 fun e => ae_all_iff.2 fun i => hValue c a e i
    have hAllExtend : ∀ᵐ x : E4 ∂μ, ∀ (d : Fin m) (j : Fin 4), a₀ d j x = ρ x * u d j x :=
      ae_all_iff.2 fun d => ae_all_iff.2 fun j => hExtend d j
    filter_upwards [hAllValue, hAllExtend] with x hB hExt
    by_cases hx : χ x = 0
    · simp only [hx, zero_mul, mul_zero, Finset.sum_const_zero]
    · have hρx : ρ x = 1 := hρ x hx
      simp only [hB, hExt, hρx, one_mul]
      exact pointwise_polarization (fun d j e i => q c a d j e i x) (fun d j => u d j x) (χ x)

run_cmd recordBoundary "EXACT_POLARIZED_COEFFICIENTS_BOUND_SUPPORT_AND_CUTOFF_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombQuadraticPolarization

set_option linter.ambiguousOpen false
