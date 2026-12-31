import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.FourTorusActualScalarChartContinuousReadout

universe u

open MeasureTheory
open Set
open Complex
open Function
open UnitAddTorus
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Filter
open scoped BigOperators
open scoped ENNReal
open scoped _root_.Topology
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B508:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a912d41bae1c_B508_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B508" then
    IO.FS.withFile "B508_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem l2_norm_sq {X : Type} [MeasurableSpace X] (ν : Measure X)
    (G : Lp ℂ 2 ν) : (∫ z : X, ‖G z‖ ^ 2 ∂ν) = ‖G‖ ^ 2 := by
  calc
    _ = ∫ z : X, RCLike.re (inner ℂ (G z) (G z)) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z =>
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (G z)
    _ = RCLike.re (∫ z : X, inner ℂ (G z) (G z) ∂ν) :=
      integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) G G)
    _ = _ := by
      rw [← MeasureTheory.L2.inner_def]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) G).symm

private theorem physical_readout_norm_sq {X : Type} [MeasurableSpace X]
    (ν : Measure X) (μ : Measure E4) (C : Set E4) (xMap : X → E4)
    (c : ℝ) (hc : 0 ≤ c) (hEmbed : MeasurableEmbedding xMap)
    (hMeasure : MeasurePreserving xMap ν (ENNReal.ofReal c • μ.restrict C))
    (G : Lp ℂ 2 ν) (g : E4 → ℂ) (hAE : (fun z : X => G z) =ᵐ[ν] g ∘ xMap)
    (hSupp : Function.support g ⊆ C) :
    ‖G‖ ^ 2 = c * (∫ x : E4, ‖g x‖ ^ 2 ∂μ) := by
  calc
    ‖G‖ ^ 2 = ∫ z : X, ‖G z‖ ^ 2 ∂ν := (l2_norm_sq ν G).symm
    _ = ∫ z : X, ‖g (xMap z)‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [hAE] with z hz
      change G z = g (xMap z) at hz
      rw [hz]
    _ = ∫ x : E4, ‖g x‖ ^ 2 ∂(Measure.map xMap ν) :=
      (hEmbed.integral_map (fun x : E4 => ‖g x‖ ^ 2)).symm
    _ = c * (∫ x : E4 in C, ‖g x‖ ^ 2 ∂μ) := by
      simp only [hMeasure.map_eq, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
    _ = c * (∫ x : E4, ‖g x‖ ^ 2 ∂μ) := by
      apply congrArg (fun t : ℝ => c * t)
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have h₀ : g x = 0 := notMem_support.mp (fun h => hx (hSupp h))
      simp [h₀]

run_cmd recordBoundary "ACTUAL_PHYSICAL_L2_NORM_IDENTITY"

theorem original_actual_scalar_chart_readouts_form_bounded_torus_linear_map :
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let X := UnitAddTorus (Fin 4);
    let V := Fin 4 → ℝ;
    let a := fun _ : Fin 4 => -(1 / 2 : ℝ);
    let w : ℝ := 2 * Real.pi;
    let c : ℝ := (w ^ 4)⁻¹;
    let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Set.Ioc (-Real.pi) Real.pi};
    let ν : Measure X := volume;
    let μ : Measure E4 := volume;
    let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1;
    let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z);
    let zMap : E4 → X := fun x j => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle);
    let H := Lp ℂ 2 ν;
    ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℂ G]
      (K : Set E4), IsCompact K → K ⊆ C →
    ∀ (z : G → E4 → ℂ) (M : ℝ), 0 ≤ M →
      (∀ x : G, MemLp (z x) 2 μ ∧ Function.support (z x) ⊆ K) →
      (∀ x y : G, z (x + y) =ᵐ[μ] fun p : E4 => z x p + z y p) →
      (∀ (a : ℂ) (x : G), z (a • x) =ᵐ[μ] fun p : E4 => a • z x p) →
      (∀ x : G, (∫ p : E4, ‖z x p‖ ^ 2 ∂μ) ≤ M * ‖x‖ ^ 2) →
      ∃ R : G →L[ℂ] H,
        ‖R‖ ≤ Real.sqrt (c * M) ∧
        (∀ x : G, (fun t : X => R x t) =ᵐ[ν] z x ∘ xMap) ∧
        ∀ x : G, ‖R x‖ ^ 2 = c * (∫ p : E4, ‖z x p‖ ^ 2 ∂μ) := by
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  let X := UnitAddTorus (Fin 4)
  let V := Fin 4 → ℝ
  let a := fun _ : Fin 4 => -(1 / 2 : ℝ)
  let w : ℝ := 2 * Real.pi
  let c : ℝ := (w ^ 4)⁻¹
  let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Set.Ioc (-Real.pi) Real.pi}
  let ν : Measure X := volume
  let μ : Measure E4 := volume
  let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1
  let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z)
  let H := Lp ℂ 2 ν
  intro G _ _ K _hCompact hKC z M hM hZ hAdd hSmul hEnergy
  have hw : 0 < w := mul_pos (by norm_num) Real.pi_pos
  have hc : 0 ≤ c := (inv_pos.mpr (pow_pos hw 4)).le
  have hChart :=
    FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  dsimp only at hChart
  obtain ⟨hEmbed, hPreserve, _, _, hLp, _⟩ := hChart
  have hPreserve : MeasurePreserving xMap ν (ENNReal.ofReal c • μ.restrict C) := hPreserve
  have hPullback (x : G) : MemLp (z x ∘ xMap) 2 ν :=
    (hLp (z x)).2 ((hZ x).1.restrict C)
  let F (x : G) : H := (hPullback x).toLp (z x ∘ xMap)
  have hRep (x : G) : (fun t : X => F x t) =ᵐ[ν] z x ∘ xMap :=
    (hPullback x).coeFn_toLp
  have hTransport {f g : E4 → ℂ} (h : f =ᵐ[μ] g) :
      f ∘ xMap =ᵐ[ν] g ∘ xMap :=
    hPreserve.quasiMeasurePreserving.ae_eq_comp
      (Measure.ae_smul_measure (ae_restrict_of_ae (s := C) h) (ENNReal.ofReal c))
  run_tac do
    liftM (recordBoundary "EXACT_PHYSICAL_MEASURE_AND_L2_VALUES")
  let L : G →ₗ[ℂ] H :=
    { toFun := F
      map_add' := by
        intro x y
        change F (x + y) = F x + F y
        apply Lp.ext
        filter_upwards [hRep (x + y), Lp.coeFn_add (F x) (F y), hRep x, hRep y,
          hTransport (hAdd x y)] with t hxy hsum hx hy hz
        change F (x + y) t = (F x + F y) t
        change F (x + y) t = z (x + y) (xMap t) at hxy
        change (F x + F y) t = F x t + F y t at hsum
        change F x t = z x (xMap t) at hx
        change F y t = z y (xMap t) at hy
        change z (x + y) (xMap t) = z x (xMap t) + z y (xMap t) at hz
        rw [hxy, hsum, hx, hy, hz]
      map_smul' := by
        intro b x
        change F (b • x) = b • F x
        apply Lp.ext
        filter_upwards [hRep (b • x), Lp.coeFn_smul b (F x), hRep x,
          hTransport (hSmul b x)] with t hbx hsmul hx hz
        change F (b • x) t = (b • F x) t
        change F (b • x) t = z (b • x) (xMap t) at hbx
        change (b • F x) t = b • F x t at hsmul
        change F x t = z x (xMap t) at hx
        change z (b • x) (xMap t) = b • z x (xMap t) at hz
        rw [hbx, hsmul, hx, hz] }
  run_tac do
    liftM (recordBoundary "EXACT_COMPLEX_LINEAR_LP_MAP")
  have hNorm (x : G) : ‖L x‖ ^ 2 = c * (∫ p : E4, ‖z x p‖ ^ 2 ∂μ) :=
    physical_readout_norm_sq ν μ C xMap c hc hEmbed hPreserve (F x) (z x)
      (hRep x) ((hZ x).2.trans hKC)
  have hBound (x : G) : ‖L x‖ ≤ Real.sqrt (c * M) * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [hNorm x, mul_pow, Real.sq_sqrt (mul_nonneg hc hM), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hEnergy x) hc
  let R : G →L[ℂ] H := L.mkContinuous (Real.sqrt (c * M)) hBound
  exact ⟨R, L.mkContinuous_norm_le (Real.sqrt_nonneg _) hBound, hRep, hNorm⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourTorusActualScalarChartContinuousReadout
