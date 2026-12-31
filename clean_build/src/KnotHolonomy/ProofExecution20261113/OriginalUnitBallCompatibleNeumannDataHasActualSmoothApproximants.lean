import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothNeumannInverseHasActualBesovAPrioriEstimate
import KnotHolonomy.ProofExecution20261113.OriginalSphereBesovDataHasActualSmoothDenseApproximants
import Mathlib.Analysis.Normed.Lp.SmoothApprox

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallCompatibleNeumannDataHasActualSmoothApproximants

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1080:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_895968e6b0b3_B1080_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1080" then
    IO.FS.withFile "B1080_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function

private abbrev X := S4StereographicMetric.E4
private abbrev B := ball (0:X) 1
private abbrev S := ↥(sphere (0:X) 1)
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev F := Lp ℝ 2 μ
private abbrev M := Lp ℝ 2 σ
private abbrev G := WithLp 2 (F × M)
private abbrev V := (μ univ).toReal
private abbrev ep (p : ℝ) := ENNReal.ofReal p
private abbrev angle (x y : S) := Real.arccos (inner ℝ (x:X) (y:X))
private abbrev BN (p : ℝ) (h : S → ℝ) :=
  (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
    ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p / angle q.1 q.2 ^ (p+2)) ∂σ.prod σ
private abbrev compatibility : Set G :=
  {d | (∫ x : X, ((WithLp.ofLp d).1 : F) x ∂μ) =
    (∫ x : S, ((WithLp.ofLp d).2 : M) x ∂σ)}

private theorem μ_finite : IsFiniteMeasure μ := by
  constructor
  change (volume : Measure X).restrict B univ < ⊤
  rw [Measure.restrict_apply_univ]
  exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0:X) 1).measure_lt_top

private theorem V_pos : 0 < V :=
  OriginalUnitBallSmoothNeumannInverseHasActualBesovAPrioriEstimate.the_same_smooth_mean_zero_inverse_has_the_actual_sphere_Besov_estimate.1

private theorem ep_two_le {p : ℝ} (hp : 2 < p) : (2 : ℝ≥0∞) ≤ ep p := by
  have h := ENNReal.ofReal_le_ofReal hp.le
  simpa only [ENNReal.ofReal_ofNat] using h

private theorem ep_one_le {p : ℝ} (hp : 2 < p) : (1 : ℝ≥0∞) ≤ ep p :=
  (by norm_num : (1:ℝ≥0∞) ≤ 2).trans (ep_two_le hp)

private theorem squeeze_zero {f g : ℕ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ n, f n ≤ g n) : Tendsto f atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro d hd
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hg d hd] with n hn
  exact (h n).trans hn

private theorem ofReal_abs_zero {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal |a n|) atTop (𝓝 0) := by
  let A (x : ℝ) := ENNReal.ofReal |x|
  have hA : Continuous A := ENNReal.continuous_ofReal.comp continuous_abs
  have h0 : A 0 = 0 := by simp only [A,abs_zero,ENNReal.ofReal_zero]
  rw [← h0]
  change Tendsto (A ∘ a) atTop (𝓝 (A 0))
  exact (hA.tendsto 0).comp h

private theorem norm_down {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : 0 < q) (hqp : q ≤ p)
    {f : ℕ → α → ℝ} (ht : Tendsto (fun n => eLpNorm (f n) p ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) q ν) atTop (𝓝 0) := by
  let C := ν univ ^ (1 / q.toReal - 1 / p.toReal)
  have hqF : q ≠ ⊤ := ne_top_of_le_ne_top hp hqp
  have hqR : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqF
  have hR : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp hqp
  have hExp : 0 ≤ 1 / q.toReal - 1 / p.toReal :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hqR hR)
  have hC : C ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hExp (measure_ne_top _ _)).ne
  have hB : Tendsto (fun n => eLpNorm (f n) p ν * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (ENNReal.Tendsto.mul_const ht (Or.inr hC))
  exact squeeze_zero hB (fun _ => eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hqp hq)

private theorem norm_root {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : Measurable f) :
    eLpNorm f (ep p) ν = (∫⁻ x, ENNReal.ofReal (|f x|^p) ∂ν)^(1/p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := ν) (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]
  have h (x : α) : ‖f x‖ₑ ^ p = ENNReal.ofReal (|f x|^p) := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp.le
  simp only [h]

private theorem boundary_MemLp {p : ℝ} (hp : 0 < p) {h : S → ℝ}
    (hm : Measurable h) (hf : BN p h < ⊤) : MemLp h (ep p) σ := by
  change eLpNorm h (ep p) σ < ⊤
  rw [norm_root σ hp hm]
  have hm₀ : (∫⁻ x : S, ENNReal.ofReal (|h x|^p) ∂σ) < ⊤ := le_self_add.trans_lt hf
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hm₀.ne

private theorem boundary_strong {p : ℝ} (hp : 0 < p) {h : ℕ → S → ℝ} (hm : ∀ n, Measurable (h n))
    (hBN : Tendsto (fun n => BN p (h n)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (h n) (ep p) σ) atTop (𝓝 0) := by
  let P (e : ℝ≥0∞) := e ^ (1/p)
  have hP : Continuous P := ENNReal.continuous_rpow_const
  have hP0 : P 0 = 0 := ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)
  have hu : Tendsto (fun n => ∫⁻ x : S, ENNReal.ofReal (|h n x|^p) ∂σ) atTop (𝓝 0) :=
    squeeze_zero hBN (fun n => le_self_add)
  have hRoot : Tendsto (fun n => P (∫⁻ x : S, ENNReal.ofReal (|h n x|^p) ∂σ)) atTop (𝓝 0) := by
    rw [← hP0]
    exact (hP.tendsto 0).comp hu
  exact hRoot.congr (fun n => (norm_root σ hp (hm n)).symm)

private theorem norm_toReal_zero {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => (f n).toReal) atTop (𝓝 0) := by
  rw [← ENNReal.toReal_zero]
  change Tendsto (ENNReal.toReal ∘ f) atTop (𝓝 ((0:ℝ≥0∞).toReal))
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

private theorem integrals_tendsto {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {g : ℕ → α → ℝ} {f : α → ℝ} (hg : ∀ n, Integrable (g n) ν) (hf : Integrable f ν)
    (h : Tendsto (fun n => eLpNorm (g n - f) 1 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hErr (n : ℕ) : dist (∫ x, g n x ∂ν) (∫ x, f x ∂ν) ≤
      (eLpNorm (g n-f) 1 ν).toReal := by
    rw [dist_eq_norm,← integral_sub (hg n) hf]
    calc
      _ ≤ ∫ x, ‖(g n-f) x‖ ∂ν := norm_integral_le_integral_norm _
      _ = _ := by
        rw [integral_norm_eq_lintegral_enorm ((hg n).sub hf).aestronglyMeasurable]
        rw [eLpNorm_one_eq_lintegral_enorm ((hg n).sub hf).aestronglyMeasurable]
  apply Metric.tendsto_nhds.2
  intro r hr
  filter_upwards [(norm_toReal_zero h).eventually (gt_mem_nhds hr)] with n hn
  exact (hErr n).trans_lt hn

private theorem toLp_two_tendsto {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : ℕ → α → ℝ} {f : α → ℝ} (hg : ∀ n, MemLp (g n) 2 ν) {a : Lp ℝ 2 ν}
    (hA : (a : α → ℝ) =ᵐ[ν] f)
    (h : Tendsto (fun n => eLpNorm (g n - f) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 a) := by
  have hEq (n : ℕ) : dist ((hg n).toLp (g n)) a = (eLpNorm (g n - f) 2 ν).toReal := by
    rw [Lp.dist_def,eLpNorm_congr_ae ((hg n).coeFn_toLp.sub hA)]
  apply Metric.tendsto_nhds.2
  intro r hr
  filter_upwards [(norm_toReal_zero h).eventually (gt_mem_nhds hr)] with n hn
  exact (hEq n).trans_lt hn

run_cmd recordBoundary "THE_EXACT_ANGULAR_MOMENT_AND_FINITE_MEASURE_NORM_TRANSFERS"


private theorem interior_sequence {p : ℝ} (hp : 2 < p) {f : X → ℝ} (hf : MemLp f (ep p) μ) :
    ∃ f₀ : ℕ → X → ℝ,
      (∀ n, ContDiff ℝ ∞ (f₀ n) ∧ HasCompactSupport (f₀ n)) ∧
      Tendsto (fun n => eLpNorm (f₀ n - f) (ep p) μ) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure μ := μ_finite
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  have hFor (n : ℕ) : ∃ g : X → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      eLpNorm (f-g) (ep p) μ ≤ ENNReal.ofReal (ε n) :=
    MemLp.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top (ep_one_le hp) hf (by dsimp only [ε]; positivity)
  choose f₀ hc hs hB using hFor
  refine ⟨f₀,fun n => ⟨hs n,hc n⟩,?_⟩
  have hR : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    change Tendsto (ENNReal.ofReal ∘ ε) atTop (𝓝 (ENNReal.ofReal (0:ℝ)))
    exact (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp hε
  apply squeeze_zero hR
  intro n
  rw [eLpNorm_sub_comm]
  exact hB n

private theorem constant_error_zero {p : ℝ} (hp : 0 < p) {c : ℕ → ℝ}
    (h : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun _ : X => c n) (ep p) μ) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure μ := μ_finite
  let C := μ univ ^ (1 / (ep p).toReal)
  have hC : C ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top _ _)).ne
  have hProd : Tendsto (fun n => ENNReal.ofReal |c n| * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (ENNReal.Tendsto.mul_const (ofReal_abs_zero h) (Or.inr hC))
  apply hProd.congr
  intro n
  rw [eLpNorm_const' (μ := μ) (c n) (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    Real.enorm_eq_ofReal_abs]

private theorem norm_after_shift {p : ℝ} (hp : 2 < p) {f : X → ℝ}
    {f₀ : ℕ → X → ℝ} {c : ℕ → ℝ}
    (hf : Tendsto (fun n => eLpNorm (f₀ n-f) (ep p) μ) atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => f₀ n x+c n)-f) (ep p) μ) atTop (𝓝 0) := by
  have hC := constant_error_zero (by linarith : 0 < p) hc
  have hSum : Tendsto (fun n => eLpNorm (f₀ n-f) (ep p) μ +
      eLpNorm (fun _ : X => c n) (ep p) μ) atTop (𝓝 0) := by
    simpa only [add_zero] using hf.add hC
  apply squeeze_zero hSum
  intro n
  have he : (fun x => f₀ n x+c n)-f = (f₀ n-f) + (fun _ => c n) := by
    funext x
    change f₀ n x+c n-f x = (f₀ n x-f x)+c n
    ring
  rw [he]
  exact eLpNorm_add_le (ep_one_le hp)

private theorem compatible_integrals {P : Submodule ℝ G} (hP : (P : Set G) = compatibility)
    (d : P) {h : S → ℝ} (hh : (((WithLp.ofLp d.val).2 : M) : S → ℝ) =ᵐ[σ] h) :
    (∫ x, ((WithLp.ofLp d.val).1 : F) x ∂μ) = ∫ x, h x ∂σ := by
  have hd : d.val ∈ (P : Set G) := d.property
  rw [hP] at hd
  change (∫ x, ((WithLp.ofLp d.val).1 : F) x ∂μ) =
    (∫ x, ((WithLp.ofLp d.val).2 : M) x ∂σ) at hd
  exact hd.trans (integral_congr_ae hh)

private theorem shifted_integral {f : X → ℝ} (hf : Integrable f μ) {g : S → ℝ} :
    (∫ x, f x + ((∫ y, g y ∂σ) - ∫ y, f y ∂μ) / V ∂μ) = ∫ y, g y ∂σ := by
  let _ : IsFiniteMeasure μ := μ_finite
  let c := ((∫ y, g y ∂σ) - ∫ y, f y ∂μ) / V
  have hEq : V*c = (∫ y, g y ∂σ) - ∫ y, f y ∂μ := by
    dsimp only [c]
    exact mul_div_cancel₀ _ V_pos.ne' 
  change (∫ x, f x + c ∂μ) = _
  rw [integral_add hf (integrable_const c),integral_const,smul_eq_mul]
  change (∫ y, f y ∂μ) + V*c = _
  rw [hEq]
  ring

private theorem pack_same_compatible_data {P : Submodule ℝ G} (hP : (P : Set G) = compatibility)
    (d : P) {f : X → ℝ} {bdy : S → ℝ} {fN : ℕ → X → ℝ} {gN : ℕ → S → ℝ}
    (hf : (((WithLp.ofLp d.val).1 : F) : X → ℝ) =ᵐ[μ] f)
    (hg : (((WithLp.ofLp d.val).2 : M) : S → ℝ) =ᵐ[σ] bdy)
    (hF : ∀ n, MemLp (fN n) 2 μ) (hG : ∀ n, MemLp (gN n) 2 σ)
    (hInt : ∀ n, (∫ x, fN n x ∂μ) = ∫ x, gN n x ∂σ)
    (hTf : Tendsto (fun n => eLpNorm (fN n-f) 2 μ) atTop (𝓝 0))
    (hTg : Tendsto (fun n => eLpNorm (gN n-bdy) 2 σ) atTop (𝓝 0)) :
    ∃ dN : ℕ → P, (∀ n, (((WithLp.ofLp (dN n).val).1 : F) : X → ℝ) =ᵐ[μ] fN n ∧
        (((WithLp.ofLp (dN n).val).2 : M) : S → ℝ) =ᵐ[σ] gN n) ∧
      Tendsto dN atTop (𝓝 d) := by
  let fLp (n : ℕ) : F := (hF n).toLp (fN n)
  let gLp (n : ℕ) : M := (hG n).toLp (gN n)
  let D (n : ℕ) : G := WithLp.toLp 2 (fLp n,gLp n)
  have hDF (n : ℕ) : (((WithLp.ofLp (D n)).1 : F) : X → ℝ) =ᵐ[μ] fN n := (hF n).coeFn_toLp
  have hDG (n : ℕ) : (((WithLp.ofLp (D n)).2 : M) : S → ℝ) =ᵐ[σ] gN n := (hG n).coeFn_toLp
  have hDP (n : ℕ) : D n ∈ (P : Set G) := by
    rw [hP]
    change (∫ x, ((WithLp.ofLp (D n)).1 : F) x ∂μ) =
      ∫ x, ((WithLp.ofLp (D n)).2 : M) x ∂σ
    rw [integral_congr_ae (hDF n),integral_congr_ae (hDG n)]
    exact hInt n
  let dN (n : ℕ) : P := ⟨D n,hDP n⟩
  refine ⟨dN,fun n => ⟨hDF n,hDG n⟩,?_⟩
  have hTLpF : Tendsto fLp atTop (𝓝 (WithLp.ofLp d.val).1) := toLp_two_tendsto hF hf hTf
  have hTLpG : Tendsto gLp atTop (𝓝 (WithLp.ofLp d.val).2) := toLp_two_tendsto hG hg hTg
  have hPair : Tendsto (fun n => (fLp n,gLp n)) atTop (𝓝 (WithLp.ofLp d.val)) := hTLpF.prodMk_nhds hTLpG
  have hLift : Tendsto D atTop (𝓝 d.val) :=
    ((WithLp.prod_continuous_toLp 2 F M).tendsto (WithLp.ofLp d.val)).comp hPair
  exact tendsto_subtype_rng.2 hLift

run_cmd recordBoundary "ACTUAL_MEAN_SHIFT_AND_COMPATIBLE_PAIR_IN_THE_SAME_SUBMODULE"


set_option linter.unusedTactic false in
theorem the_same_compatible_data_has_actual_smooth_compatible_approximants :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  ∀ (P : Submodule ℝ G),
    (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                      (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} →
    ∀ (p : ℝ), 2 < p →
      let ep := ENNReal.ofReal p;
      let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
      let BN := fun h : S → ℝ =>
        (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
        ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p / (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
      ∀ (d : P) (h : S → ℝ),
        let f : E4 → ℝ := (WithLp.ofLp d.val).1;
        MemLp f ep μ → Measurable h → BN h < ⊤ →
        (((WithLp.ofLp d.val).2 : M) : S → ℝ) =ᵐ[σ] h →
        ∃ (f₀ hN : ℕ → E4 → ℝ),
          let gN := fun (n : ℕ) (x : S) => hN n (x : E4);
          let shift := fun n => ((∫ x : S, gN n x ∂σ) - ∫ x : E4, f₀ n x ∂μ) / V;
          let fN := fun (n : ℕ) (x : E4) => f₀ n x + shift n;
          (∀ n, ContDiff ℝ ∞ (f₀ n) ∧ HasCompactSupport (f₀ n) ∧
            ContDiff ℝ ∞ (fN n) ∧ ContDiff ℝ ∞ (hN n) ∧
            MemLp (fN n) ep μ ∧ BN (gN n) < ⊤) ∧
          Tendsto shift atTop (𝓝 0) ∧
          Tendsto (fun n => eLpNorm (fN n - f) ep μ) atTop (𝓝 0) ∧
          Tendsto (fun n => BN (gN n - h)) atTop (𝓝 0) ∧
          ∃ dN : ℕ → P,
            (∀ n, (((WithLp.ofLp (dN n).val).1 : F) : E4 → ℝ) =ᵐ[μ] fN n ∧
              (((WithLp.ofLp (dN n).val).2 : M) : S → ℝ) =ᵐ[σ] gN n) ∧
            Tendsto dN atTop (𝓝 d) := by
  intro E4 ball sphere volumeBall volumeSphere bulkSpace traceSpace pairSpace volumeReal P hP p hp pₑ dS surf d h f hf hh hBN hRead
  let _ : IsFiniteMeasure μ := μ_finite
  have hp0 : 0 < p := by linarith
  obtain ⟨f₀,h₀,hT₀⟩ := interior_sequence hp hf
  obtain ⟨hN,hB,hTB⟩ :=
    OriginalSphereBesovDataHasActualSmoothDenseApproximants.the_same_angular_sphere_Besov_data_is_a_strong_limit_of_ambient_smooth_values
      p hp h hh hBN
  let gN (n : ℕ) (x : S) := hN n (x:X)
  let shift (n : ℕ) := ((∫ x, gN n x ∂σ) - ∫ x, f₀ n x ∂μ) / V
  let fN (n : ℕ) (x : X) := f₀ n x + shift n
  have hMem₀ (n : ℕ) : MemLp (f₀ n) (ep p) μ :=
    (h₀ n).1.continuous.memLp_of_hasCompactSupport (h₀ n).2
  have hgMeas (n : ℕ) : Measurable (gN n) := (hB n).1.continuous.measurable.comp measurable_subtype_coe
  have hgMem (n : ℕ) : MemLp (gN n) (ep p) σ := boundary_MemLp hp0 (hgMeas n) (hB n).2
  have hhMem : MemLp h (ep p) σ := boundary_MemLp hp0 hh hBN
  have hBoundary : Tendsto (fun n => eLpNorm (gN n-h) (ep p) σ) atTop (𝓝 0) :=
    boundary_strong hp0 (fun n => (hgMeas n).sub hh) hTB
  have hIntF (n : ℕ) : Integrable (f₀ n) μ := (hMem₀ n).integrable (ep_one_le hp)
  have hTI₀ : Tendsto (fun n => ∫ x, f₀ n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    integrals_tendsto μ hIntF (hf.integrable (ep_one_le hp))
      (norm_down μ ENNReal.ofReal_ne_top zero_lt_one (ep_one_le hp) hT₀)
  have hTIG : Tendsto (fun n => ∫ y, gN n y ∂σ) atTop (𝓝 (∫ y, h y ∂σ)) :=
    integrals_tendsto σ (fun n => (hgMem n).integrable (ep_one_le hp)) (hhMem.integrable (ep_one_le hp))
      (norm_down σ ENNReal.ofReal_ne_top zero_lt_one (ep_one_le hp) hBoundary)
  have hIntCompat : (∫ x, f x ∂μ) = ∫ y, h y ∂σ := compatible_integrals hP d hRead
  have hDiff : Tendsto (fun n => (∫ y, gN n y ∂σ) - ∫ x, f₀ n x ∂μ) atTop (𝓝 0) := by
    have hT := hTIG.sub hTI₀
    rw [hIntCompat,sub_self] at hT
    exact hT
  have hShift : Tendsto shift atTop (𝓝 0) := by
    simpa only [shift,zero_div] using hDiff.div_const V
  have hTFN : Tendsto (fun n => eLpNorm (fN n-f) (ep p) μ) atTop (𝓝 0) :=
    norm_after_shift hp hT₀ hShift
  have hFNMem (n : ℕ) : MemLp (fN n) (ep p) μ := (hMem₀ n).add (memLp_const (shift n))
  have hFNSmooth (n : ℕ) : ContDiff ℝ ∞ (fN n) := (h₀ n).1.add contDiff_const
  have hExactInt (n : ℕ) : (∫ x, fN n x ∂μ) = ∫ y, gN n y ∂σ := shifted_integral (hIntF n)
  refine ⟨f₀,hN,fun n => ⟨(h₀ n).1,(h₀ n).2,hFNSmooth n,(hB n).1,hFNMem n,(hB n).2⟩,hShift,hTFN,hTB,?_⟩
  exact pack_same_compatible_data hP d (Filter.EventuallyEq.rfl) hRead
    (fun n => (hFNMem n).mono_exponent (ep_two_le hp)) (fun n => (hgMem n).mono_exponent (ep_two_le hp))
    hExactInt (norm_down μ ENNReal.ofReal_ne_top (by norm_num : (0:ℝ≥0∞)<2) (ep_two_le hp) hTFN)
    (norm_down σ ENNReal.ofReal_ne_top (by norm_num : (0:ℝ≥0∞)<2) (ep_two_le hp) hBoundary)


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallCompatibleNeumannDataHasActualSmoothApproximants
