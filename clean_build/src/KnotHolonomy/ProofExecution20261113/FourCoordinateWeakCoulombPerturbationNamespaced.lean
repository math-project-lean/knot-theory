import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import Mathlib.MeasureTheory.Function.Holder

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombPerturbationNamespaced.b378R1FactOneLeFour : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
local instance KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombPerturbationNamespaced.b378R1FactOneLeTop : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombPerturbationNamespaced

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B378:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4576250138c3_B378_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B378" then
    IO.FS.withFile "B378_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev EVolume : Measure E4 := volume
private abbrev ScalarLp (p : ENNReal) := Lp ℝ p EVolume
private abbrev VectorLp (r : ENNReal) := Fin 4 → ScalarLp r
private abbrev JetLp (p : ENNReal) := Fin 4 → Fin 4 → ScalarLp p
private abbrev Ambient (p r : ENNReal) := WithLp 1 (VectorLp r × JetLp p)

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

section GraphReadout

variable {p r : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  (X : Submodule ℝ (Ambient p r))

private def sectionReadout (i : Fin 4) : X →L[ℝ] ScalarLp r :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    ((WithLp.fstL 1 ℝ (VectorLp r) (JetLp p)).comp X.subtypeL)

private def jetReadout (j i : Fin 4) : X →L[ℝ] ScalarLp p :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp ((ContinuousLinearMap.proj (R := ℝ) j).comp
    ((WithLp.sndL 1 ℝ (VectorLp r) (JetLp p)).comp X.subtypeL))

private theorem sectionReadout_norm (u : X) (i : Fin 4) : ‖sectionReadout X i u‖ ≤ ‖u‖ := by
  change ‖(WithLp.ofLp u.val).1 i‖ ≤ ‖u.val‖
  exact (norm_le_pi_norm _ i).trans (by simpa only [WithLp.ofLp_fst] using WithLp.norm_fst_le (α := VectorLp r) u.val)

private theorem jetReadout_norm (u : X) (j i : Fin 4) : ‖jetReadout X j i u‖ ≤ ‖u‖ := by
  change ‖(WithLp.ofLp u.val).2 j i‖ ≤ ‖u.val‖
  exact (norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ j).trans
    (by simpa only [WithLp.ofLp_snd] using WithLp.norm_snd_le (α := VectorLp r) u.val))

end GraphReadout

run_cmd recordBoundary "ACTUAL_HOLDER_MAPS_AND_ORIGINAL_GRAPH_PROJECTIONS_END"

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

theorem original_finite_color_weak_coulomb_perturbation :
  let μ : Measure E4 := volume;
    ∀ (p p' r r' : ENNReal)
      [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
      [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r']
      [ENNReal.HolderTriple ⊤ p p] [ENNReal.HolderTriple 4 r p],
      let X := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r';
      ∀ (m : ℕ),
        let V := Fin m → Fin 4 → Lp ℝ p μ;
        let U := Fin m → X;
        ∀ (K : Set E4), IsCompact K →
          ∀ (A : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
            (B : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ 4 μ)
            (M_A M_B : ℝ), 0 ≤ M_A → 0 ≤ M_B →
            (∀ c a d j i, ‖A c a d j i‖ ≤ M_A) →
            (∀ c a d i, ‖B c a d i‖ ≤ M_B) →
            (∀ c a d j i, (fun x : E4 => A c a d j i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
            (∀ c a d i, (fun x : E4 => B c a d i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
            ∃ P : U →L[ℝ] V,
              ‖P‖ ≤ (m : ℝ) * (16 * M_A + 4 * M_B) ∧
              ∀ (w : U) (c : Fin m) (a : Fin 4),
                ((fun x : E4 => P w c a x) =ᵐ[μ]
                  (fun x : E4 =>
                    (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
                      A c a d j i x * ((WithLp.ofLp (w d).1).2 j i) x) -
                    (∑ d : Fin m, ∑ i : Fin 4,
                      B c a d i x * ((WithLp.ofLp (w d).1).1 i) x))) ∧
                (fun x : E4 => P w c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ) := by
  intro μ p p' r r' hp hp' hr hr' hPP hRR hpHolder hBHolder X m V U K hK
    A B M_A M_B hMA hMB hA hB hSuppA hSuppB
  let AL (c : Fin m) (a : Fin 4) (d : Fin m) (j i : Fin 4) : U →L[ℝ] ScalarLp p :=
    (mulFixed (A c a d j i)).comp
      ((jetReadout X j i).comp (ContinuousLinearMap.proj (R := ℝ) d))
  let BL (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) : U →L[ℝ] ScalarLp p :=
    (mulFixed (B c a d i)).comp
      ((sectionReadout X i).comp (ContinuousLinearMap.proj (R := ℝ) d))
  let P : U →L[ℝ] V := ContinuousLinearMap.pi fun c => ContinuousLinearMap.pi fun a =>
    (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, AL c a d j i) -
      (∑ d : Fin m, ∑ i : Fin 4, BL c a d i)
  have hValue (w : U) (c : Fin m) (a : Fin 4) :
      P w c a = (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, AL c a d j i w) -
        (∑ d : Fin m, ∑ i : Fin 4, BL c a d i w) := by
    change (((∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, AL c a d j i) -
      (∑ d : Fin m, ∑ i : Fin 4, BL c a d i)) w) = _
    simp only [sub_apply, sum_apply]
  refine ⟨P, ?_, ?_⟩
  · have hConst : 0 ≤ (m : ℝ) * (16 * M_A + 4 * M_B) := by positivity
    apply ContinuousLinearMap.opNorm_le_bound _ hConst
    intro w
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hConst (norm_nonneg w))).2
    intro c
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hConst (norm_nonneg w))).2
    intro a
    have hAEach (d : Fin m) (j i : Fin 4) : ‖AL c a d j i w‖ ≤ M_A * ‖w‖ := by
      change ‖mulFixed (γ := p) (A c a d j i) (jetReadout X j i (w d))‖ ≤ _
      exact (mulFixed_norm _ _).trans
        (mul_le_mul (hA c a d j i) ((jetReadout_norm X (w d) j i).trans (norm_le_pi_norm w d))
          (norm_nonneg _) hMA)
    have hBEach (d : Fin m) (i : Fin 4) : ‖BL c a d i w‖ ≤ M_B * ‖w‖ := by
      change ‖mulFixed (γ := p) (B c a d i) (sectionReadout X i (w d))‖ ≤ _
      exact (mulFixed_norm _ _).trans
        (mul_le_mul (hB c a d i) ((sectionReadout_norm X (w d) i).trans (norm_le_pi_norm w d))
          (norm_nonneg _) hMB)
    have hASum :
        ‖∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, AL c a d j i w‖ ≤
          (m : ℝ) * (4 * (4 * (M_A * ‖w‖))) := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using
        (sum_norm_le_uniform (fun d : Fin m => ∑ j : Fin 4, ∑ i : Fin 4, AL c a d j i w)
          ((Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) * (M_A * ‖w‖)))
          (fun d => sum_norm_le_uniform _ _ (fun j => sum_norm_le_uniform _ _ (hAEach d j))))
    have hBSum :
        ‖∑ d : Fin m, ∑ i : Fin 4, BL c a d i w‖ ≤ (m : ℝ) * (4 * (M_B * ‖w‖)) := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using
        (sum_norm_le_uniform (fun d : Fin m => ∑ i : Fin 4, BL c a d i w)
          ((Fintype.card (Fin 4) : ℝ) * (M_B * ‖w‖))
          (fun d => sum_norm_le_uniform _ _ (hBEach d)))
    rw [hValue]
    calc
      _ ≤ ‖∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, AL c a d j i w‖ +
          ‖∑ d : Fin m, ∑ i : Fin 4, BL c a d i w‖ := norm_sub_le _ _
      _ ≤ (m : ℝ) * (4 * (4 * (M_A * ‖w‖))) + (m : ℝ) * (4 * (M_B * ‖w‖)) :=
        add_le_add hASum hBSum
      _ = _ := by ring
  · intro w c a
    let f (d : Fin m) (j i : Fin 4) (x : E4) := A c a d j i x * ((WithLp.ofLp (w d).1).2 j i) x
    let g (d : Fin m) (i : Fin 4) (x : E4) := B c a d i x * ((WithLp.ofLp (w d).1).1 i) x
    let aSum := ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, AL c a d j i w
    let bSum := ∑ d : Fin m, ∑ i : Fin 4, BL c a d i w
    have hAProd (d : Fin m) (j i : Fin 4) : (fun x : E4 => AL c a d j i w x) =ᵐ[μ] f d j i :=
      mulFixed_ae (A c a d j i) (jetReadout X j i (w d))
    have hBProd (d : Fin m) (i : Fin 4) : (fun x : E4 => BL c a d i w x) =ᵐ[μ] g d i :=
      mulFixed_ae (B c a d i) (sectionReadout X i (w d))
    have hAPoint : (fun x : E4 => aSum x) =ᵐ[μ] fun x : E4 => ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, f d j i x :=
      lp_sum_ae _ _ (fun d => lp_sum_ae _ _ (fun j => lp_sum_ae _ _ (hAProd d j)))
    have hBPoint : (fun x : E4 => bSum x) =ᵐ[μ] fun x : E4 => ∑ d : Fin m, ∑ i : Fin 4, g d i x :=
      lp_sum_ae _ _ (fun d => lp_sum_ae _ _ (hBProd d))
    have hPoint : (fun x : E4 => P w c a x) =ᵐ[μ] fun x : E4 =>
        (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, f d j i x) -
        (∑ d : Fin m, ∑ i : Fin 4, g d i x) := by
      rw [hValue]
      exact (Lp.coeFn_sub aSum bSum).trans (hAPoint.sub hBPoint)
    refine ⟨hPoint, Filter.EventuallyEq.trans (ae_restrict_of_ae (s := Kᶜ) hPoint) ?_⟩
    have hAZero : ∀ᵐ x : E4 ∂(μ.restrict Kᶜ), ∀ (d : Fin m) (j i : Fin 4), A c a d j i x = 0 :=
      ae_all_iff.2 fun d => ae_all_iff.2 fun j => ae_all_iff.2 fun i => hSuppA c a d j i
    have hBZero : ∀ᵐ x : E4 ∂(μ.restrict Kᶜ), ∀ (d : Fin m) (i : Fin 4), B c a d i x = 0 :=
      ae_all_iff.2 fun d => ae_all_iff.2 fun i => hSuppB c a d i
    filter_upwards [hAZero, hBZero] with x ha hb
    simp only [f, g, ha, hb, zero_mul, Finset.sum_const_zero, sub_self, Pi.zero_apply]

run_cmd recordBoundary "EXACT_FINITE_COLOR_OPERATOR_NORM_AND_SUPPORTED_AE_READOUT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombPerturbationNamespaced

set_option linter.ambiguousOpen false
