import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open MeasureTheory
open KnotHolonomy.ProofExecution20261113
open scoped ENNReal InnerProductSpace BigOperators
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4RoundMeasuredJetEvaluation

private abbrev S4 := S4StereographicMetric.S4
private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Blocks (n : ℕ) := PiLp 2 (fun _ : Fin 5 => Coordinates n)
private abbrev RoundL2 (n : ℕ) := Lp (Coordinates n) 2 S4RoundVolume.roundVolume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B243:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e2291f934847_B243_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B243" then
    IO.FS.withFile "B243_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def directionalProjection (n : ℕ) (e : Blocks n ≃ₗᵢ[ℂ] Coordinates (5 * n))
    (i : Fin 5) : Coordinates (5 * n) →L[ℂ] Coordinates n :=
  (PiLp.proj 2 (fun _ : Fin 5 => Coordinates n) i).comp
    e.symm.toLinearIsometry.toContinuousLinearMap

private theorem directionalProjection_norm (n : ℕ)
    (e : Blocks n ≃ₗᵢ[ℂ] Coordinates (5 * n)) (i : Fin 5) :
    ‖directionalProjection n e i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul]
  calc
    ‖directionalProjection n e i y‖ = ‖e.symm y i‖ := rfl
    _ ≤ ‖e.symm y‖ := PiLp.norm_apply_le (e.symm y) i
    _ = ‖y‖ := e.symm.norm_map y

run_cmd recordBoundary "DIRECTIONAL_LINEAR_PROJECTION_END"

private theorem pairing_sum_of_coordinates (n : ℕ)
    (e : Blocks n ≃ₗᵢ[ℂ] Coordinates (5 * n))
    (f g : RoundL2 (5 * n)) (a b : Fin 5 → RoundL2 n)
    (ha : ∀ i, (fun p : S4 => a i p) =ᵐ[S4RoundVolume.roundVolume]
      (fun p : S4 => e.symm (f p) i))
    (hb : ∀ i, (fun p : S4 => b i p) =ᵐ[S4RoundVolume.roundVolume]
      (fun p : S4 => e.symm (g p) i)) :
    inner ℂ f g = ∑ i : Fin 5, inner ℂ (a i) (b i) := by
  have haAll : ∀ᵐ p ∂S4RoundVolume.roundVolume, ∀ i : Fin 5, a i p = e.symm (f p) i :=
    Filter.eventually_all.mpr ha
  have hbAll : ∀ᵐ p ∂S4RoundVolume.roundVolume, ∀ i : Fin 5, b i p = e.symm (g p) i :=
    Filter.eventually_all.mpr hb
  have hPointwise : (fun p : S4 => inner ℂ (f p) (g p)) =ᵐ[S4RoundVolume.roundVolume]
      (fun p : S4 => ∑ i : Fin 5, inner ℂ (a i p) (b i p)) := by
    filter_upwards [haAll, hbAll] with p hpa hpb
    calc
      inner ℂ (f p) (g p) = inner ℂ (e.symm (f p)) (e.symm (g p)) :=
        (e.symm.inner_map_map _ _).symm
      _ = ∑ i : Fin 5, inner ℂ (e.symm (f p) i) (e.symm (g p) i) :=
        PiLp.inner_apply _ _
      _ = _ := Finset.sum_congr rfl (fun i _ => by rw [hpa i, hpb i])
  calc
    inner ℂ f g = ∫ p : S4, inner ℂ (f p) (g p) ∂S4RoundVolume.roundVolume :=
      L2.inner_def (𝕜 := ℂ) f g
    _ = ∫ p : S4, (∑ i : Fin 5, inner ℂ (a i p) (b i p)) ∂S4RoundVolume.roundVolume :=
      integral_congr_ae hPointwise
    _ = ∑ i : Fin 5, ∫ p : S4, inner ℂ (a i p) (b i p) ∂S4RoundVolume.roundVolume :=
      integral_finsetSum Finset.univ (fun i _ => L2.integrable_inner (𝕜 := ℂ) (a i) (b i))
    _ = _ := Finset.sum_congr rfl (fun i _ => (L2.inner_def (𝕜 := ℂ) (a i) (b i)).symm)

run_cmd recordBoundary "MEASURED_PAIRING_SUM_END"


theorem round_measured_jet_evaluations :
    ∀ (n : ℕ),
      let S4 := S4StereographicMetric.S4;
      let C := EuclideanSpace ℂ (Fin n);
      let B := PiLp 2 (fun _ : Fin 5 => C);
      let W := EuclideanSpace ℂ (Fin (5 * n));
      let μ := S4RoundVolume.roundVolume;
      ∀ (P : S4 → C →L[ℂ] C) (hP : Continuous P)
        (hPn : ∀ (p : S4) (x : C), ‖P p x‖ ≤ ‖x‖),
        (∀ (p : S4) (x : C), P p (P p x) = P p x) →
        ∀ (e : B ≃ₗᵢ[ℂ] W) (K : S4 → W →L[ℂ] W) (hK : Continuous K)
          (hKn : ∀ (p : S4) (y : W), ‖K p y‖ ≤ ‖y‖),
        let Q := S4RoundL2Projection.roundL2FieldOperator n P hP hPn;
        let QJ := S4RoundL2Projection.roundL2FieldOperator (5 * n) K hK hKn;
        let R := LinearMap.range Q.toLinearMap;
        let RJ := LinearMap.range QJ.toLinearMap;
        let c := fun (p : S4) (i : Fin 5) =>
          inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
        (∀ f : Lp W 2 μ, f ∈ RJ ↔
          ∀ᵐ p ∂μ, (∀ i : Fin 5, P p (e.symm (f p) i) = e.symm (f p) i) ∧
            (∑ i : Fin 5, (c p i : ℂ) • e.symm (f p) i) = 0) →
        ∃ eval : Fin 5 → RJ →L[ℂ] R,
          (∀ (i : Fin 5) (f : RJ),
            (fun p : S4 => (eval i f).1 p) =ᵐ[μ] (fun p : S4 => e.symm (f.1 p) i)) ∧
          (∀ (i : Fin 5) (f : RJ), ‖eval i f‖ ≤ ‖f‖) ∧
          (∀ f g : RJ, inner ℂ f.1 g.1 = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1) ∧
          (∀ f : RJ, ‖f‖ ^ 2 = ∑ i : Fin 5, ‖eval i f‖ ^ 2) := by
  intro n
  dsimp only
  intro P hP hPn hIdem e K hK hKn hJetRange
  let Q := S4RoundL2Projection.roundL2FieldOperator n P hP hPn
  let QJ := S4RoundL2Projection.roundL2FieldOperator (5 * n) K hK hKn
  let R := LinearMap.range Q.toLinearMap
  let RJ := LinearMap.range QJ.toLinearMap
  let A := directionalProjection n e
  let evalLp (i : Fin 5) : RJ →L[ℂ] RoundL2 n :=
    ((A i).compLpL 2 S4RoundVolume.roundVolume).domRestrict RJ
  have hEvalLp (i : Fin 5) (f : RJ) :
      (fun p : S4 => evalLp i f p) =ᵐ[S4RoundVolume.roundVolume]
        (fun p : S4 => e.symm (f.1 p) i) :=
    (A i).coeFn_compLpL (p := 2) (μ := S4RoundVolume.roundVolume) f.1
  have hSectionRange (g : RoundL2 n) : g ∈ R ↔
      (fun p : S4 => P p (g p)) =ᵐ[S4RoundVolume.roundVolume] g := by
    change g ∈ Set.range Q ↔ _
    exact (S4RoundL2Projection.roundL2FieldOperator_projection n P hP hPn hIdem).2.2.2 g
  have hEvalMem (i : Fin 5) (f : RJ) : evalLp i f ∈ R := by
    apply (hSectionRange (evalLp i f)).2
    filter_upwards [hEvalLp i f, (hJetRange f.1).1 f.2] with p hValue hRange
    rw [hValue]
    exact hRange.1 i
  let eval (i : Fin 5) : RJ →L[ℂ] R := (evalLp i).codRestrict R (hEvalMem i)
  have hEval (i : Fin 5) (f : RJ) :
      (fun p : S4 => (eval i f).1 p) =ᵐ[S4RoundVolume.roundVolume]
        (fun p : S4 => e.symm (f.1 p) i) :=
    hEvalLp i f
  have hContraction (i : Fin 5) (f : RJ) : ‖eval i f‖ ≤ ‖f‖ := by
    change ‖(A i).compLp f.1‖ ≤ ‖f.1‖
    calc
      _ ≤ ‖A i‖ * ‖f.1‖ := (A i).norm_compLp_le f.1
      _ ≤ 1 * ‖f.1‖ :=
        mul_le_mul_of_nonneg_right (directionalProjection_norm n e i) (norm_nonneg _)
      _ = _ := one_mul _
  have hInner (f g : RJ) :
      inner ℂ f.1 g.1 = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1 :=
    pairing_sum_of_coordinates n e f.1 g.1
      (fun i => (eval i f).1) (fun i => (eval i g).1)
      (fun i => hEval i f) (fun i => hEval i g)
  refine ⟨eval, hEval, hContraction, hInner, ?_⟩
  intro f
  calc
    ‖f‖ ^ 2 = Complex.re (inner ℂ f.1 f.1) :=
      norm_sq_eq_re_inner (𝕜 := ℂ) f.1
    _ = Complex.re (∑ i : Fin 5, inner ℂ (eval i f).1 (eval i f).1) :=
      congrArg Complex.re (hInner f f)
    _ = ∑ i : Fin 5, Complex.re (inner ℂ (eval i f).1 (eval i f).1) :=
      Complex.re_sum Finset.univ (fun i : Fin 5 => inner ℂ (eval i f).1 (eval i f).1)
    _ = _ := Finset.sum_congr rfl (fun i _ =>
      (norm_sq_eq_re_inner (𝕜 := ℂ) (eval i f).1).symm)

run_cmd recordBoundary "ORIGINAL_MEASURED_EVALUATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4RoundMeasuredJetEvaluation

