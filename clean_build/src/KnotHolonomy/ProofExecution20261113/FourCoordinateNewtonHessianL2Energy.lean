import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonDerivativeL2
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactDivCurlEnergy
import KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothSobolevCutoff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

open scoped _root_.Topology ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianL2Energy

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Filter
open Set
open scoped ContDiff
open scoped MeasureTheory
open scoped BigOperators
open scoped Topology
open scoped InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B316:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_81b03f448d47_B316_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B316" then
    IO.FS.withFile "B316_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev volume4 : Measure E4 := volume
private abbrev L2Real := Lp ℝ 2 volume4

private abbrev coordinateDerivative (u : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ u x (basis i)

private theorem coordinateDerivative_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (coordinateDerivative u i) := by
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact hDerivative.clm_apply contDiff_const

private theorem mixed_symmetry {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (x : E4) (i j : Fin 4) :
    coordinateDerivative (coordinateDerivative u i) j x =
      coordinateDerivative (coordinateDerivative u j) i x := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have hEval (v w : E4) :
      fderiv ℝ (fun y : E4 => fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
    let E := ContinuousLinearMap.apply ℝ ℝ v
    have hComp := E.hasFDerivAt.comp x ((hD.differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun T : E4 →L[ℝ] ℝ => T w) hComp.fderiv
  have hSymm : IsSymmSndFDerivAt ℝ u x :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun y : E4 => fderiv ℝ u y (basis i)) x (basis j) =
    fderiv ℝ (fun y : E4 => fderiv ℝ u y (basis j)) x (basis i)
  rw [hEval, hEval]
  exact hSymm.eq (basis j) (basis i)

private theorem integrable_square_of_rep (z : L2Real) (a : E4 → ℝ)
    (h : (⇑z : E4 → ℝ) =ᵐ[volume4] a) : Integrable (fun x : E4 => a x ^ 2) volume4 := by
  have ha : MemLp a 2 volume4 := (Lp.memLp z).ae_eq h
  exact (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).1 ha

private theorem norm_sq_of_rep (z : L2Real) (a : E4 → ℝ)
    (h : (⇑z : E4 → ℝ) =ᵐ[volume4] a) : ‖z‖ ^ 2 = ∫ x : E4, a x ^ 2 := by
  calc
    _ = inner ℝ z z := (real_inner_self_eq_norm_sq z).symm
    _ = ∫ x : E4, inner ℝ (z x) (z x) := MeasureTheory.L2.inner_def z z
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h] with x hx
      rw [hx, Real.inner_apply, pow_two]

private theorem sub_rep (z w : L2Real) (a b : E4 → ℝ)
    (hz : (⇑z : E4 → ℝ) =ᵐ[volume4] a) (hw : (⇑w : E4 → ℝ) =ᵐ[volume4] b) :
    (⇑(z - w) : E4 → ℝ) =ᵐ[volume4] fun x => a x - b x := by
  filter_upwards [Lp.coeFn_sub z w, hz, hw] with x hzx ha hb
  change (z - w) x = z x - w x at hzx
  rw [hzx, ha, hb]

private theorem sum_rep (z : Fin 4 → L2Real) (a : Fin 4 → E4 → ℝ)
    (hz : ∀ i, (⇑(z i) : E4 → ℝ) =ᵐ[volume4] a i) :
    (⇑(∑ i, z i) : E4 → ℝ) =ᵐ[volume4] fun x => ∑ i, a i x := by
  have hPoint : ∀ᵐ x ∂volume4, ∀ i ∈ (Finset.univ : Finset (Fin 4)), z i x = a i x := by
    rw [eventually_all_finset]
    exact fun i _ => hz i
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ z, hPoint] with x hx ha
  exact hx.trans (Finset.sum_congr rfl ha)

private theorem tendsto_toLp_of_sq_error {a : ℕ → E4 → ℝ} {b : E4 → ℝ}
    (ha : ∀ n, MemLp (a n) 2 volume4) (hb : MemLp b 2 volume4)
    (hErr : Tendsto (fun n : ℕ => ∫ x : E4, (a n x - b x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hb.toLp b)) := by
  let z (n : ℕ) : L2Real := (ha n).toLp (a n)
  let w : L2Real := hb.toLp b
  have hSq (n : ℕ) : ‖z n - w‖ ^ 2 = ∫ x : E4, (a n x - b x) ^ 2 :=
    norm_sq_of_rep (z n - w) _ (sub_rep (z n) w (a n) b (ha n).coeFn_toLp hb.coeFn_toLp)
  have hNorm : Tendsto (fun n : ℕ => ‖z n - w‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
    hErr.congr (fun n => (hSq n).symm)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hNorm (ε ^ 2) (pow_pos hε 2)] with n hn
  change dist (z n) w < ε
  rw [dist_eq_norm]
  change dist (‖z n - w‖ ^ 2) (0 : ℝ) < ε ^ 2 at hn
  rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (sq_nonneg _)] at hn
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hn

run_cmd recordBoundary "ACTUAL_MIXED_SYMMETRY_AND_L2_REPRESENTATIVE_BRIDGE_END"

private abbrev normEnergy (z : Fin 4 → Fin 4 → L2Real) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ‖z i j‖ ^ 2

private abbrev curlEnergy (z : Fin 4 → Fin 4 → L2Real) : ℝ :=
  normEnergy (fun i j => z i j - z j i)

private abbrev trace (z : Fin 4 → Fin 4 → L2Real) : L2Real :=
  ∑ i : Fin 4, z i i

private theorem matrix_energy_rep (z : Fin 4 → Fin 4 → L2Real) (a : Fin 4 → Fin 4 → E4 → ℝ)
    (ha : ∀ i j, (⇑(z i j) : E4 → ℝ) =ᵐ[volume4] a i j) :
    Integrable (fun x : E4 => ∑ i : Fin 4, ∑ j : Fin 4, (a i j x) ^ 2) volume4 ∧
    normEnergy z = ∫ x : E4, ∑ i : Fin 4, ∑ j : Fin 4, (a i j x) ^ 2 := by
  have hInt (i j : Fin 4) : Integrable (fun x : E4 => (a i j x) ^ 2) volume4 :=
    integrable_square_of_rep (z i j) (a i j) (ha i j)
  have hRow (i : Fin 4) : Integrable (fun x : E4 => ∑ j : Fin 4, (a i j x) ^ 2) volume4 :=
    integrable_finsetSum Finset.univ fun j _ => hInt i j
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hRow i), ?_⟩
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, (a i j x) ^ 2 := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        norm_sq_of_rep (z i j) (a i j) (ha i j)
    _ = ∑ i : Fin 4, ∫ x : E4, ∑ j : Fin 4, (a i j x) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => (integral_finsetSum Finset.univ fun j _ => hInt i j).symm)
    _ = _ := (integral_finsetSum Finset.univ fun i _ => hRow i).symm

private theorem compact_l2_energy (v : Fin 4 → E4 → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (v i)) (hc : ∀ i, HasCompactSupport (v i))
    (z : Fin 4 → Fin 4 → L2Real)
    (hz : ∀ i j, (⇑(z i j) : E4 → ℝ) =ᵐ[volume4] coordinateDerivative (v i) j) :
    normEnergy z = ‖trace z‖ ^ 2 + (1 / 2 : ℝ) * curlEnergy z := by
  have hMatrix := (matrix_energy_rep z (fun i j => coordinateDerivative (v i) j) hz).2
  have hDiv := norm_sq_of_rep (trace z) (fun x : E4 => ∑ i : Fin 4, coordinateDerivative (v i) i x)
    (sum_rep (fun i => z i i) (fun i => coordinateDerivative (v i) i) (fun i => hz i i))
  have hCurl := (matrix_energy_rep (fun i j => z i j - z j i)
    (fun i j x => coordinateDerivative (v i) j x - coordinateDerivative (v j) i x)
    (fun i j => sub_rep (z i j) (z j i) _ _ (hz i j) (hz j i))).2
  change normEnergy z = ‖trace z‖ ^ 2 + (1 / 2 : ℝ) * normEnergy (fun i j => z i j - z j i)
  rw [hMatrix, hDiv, hCurl]
  exact (FourCoordinateCompactDivCurlEnergy.original_compact_vector_div_curl_energy v hs hc).2.2.2

private theorem energy_limit (z : ℕ → Fin 4 → Fin 4 → L2Real) (w : Fin 4 → Fin 4 → L2Real)
    (h : ∀ i j, Tendsto (fun n => z n i j) atTop (𝓝 (w i j)))
    (hEq : ∀ n, normEnergy (z n) = ‖trace (z n)‖ ^ 2 + (1 / 2 : ℝ) * curlEnergy (z n)) :
    normEnergy w = ‖trace w‖ ^ 2 + (1 / 2 : ℝ) * curlEnergy w := by
  have hNorm : Tendsto (fun n => normEnergy (z n)) atTop (𝓝 (normEnergy w)) := by
    exact tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => (h i j).norm.pow 2
  have hTrace : Tendsto (fun n => trace (z n)) atTop (𝓝 (trace w)) :=
    tendsto_finsetSum Finset.univ fun i _ => h i i
  have hCurl : Tendsto (fun n => curlEnergy (z n)) atTop (𝓝 (curlEnergy w)) := by
    exact tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => ((h i j).sub (h j i)).norm.pow 2
  have hRight :
      Tendsto (fun n => ‖trace (z n)‖ ^ 2 + (1 / 2 : ℝ) * curlEnergy (z n)) atTop
        (𝓝 (‖trace w‖ ^ 2 + (1 / 2 : ℝ) * curlEnergy w)) :=
    (hTrace.norm.pow 2).add (tendsto_const_nhds.mul hCurl)
  exact tendsto_nhds_unique hNorm (hRight.congr fun n => (hEq n).symm)

run_cmd recordBoundary "TRUE_COMPACT_DIV_CURL_ENERGY_AND_STRONG_LIMIT_END"

private abbrev cutoff : ContDiffBump (0 : E4) := ⟨1, 2, by norm_num, by norm_num⟩

theorem original_newton_hessian_exact_l2_energy :
    ∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ w x (basis i);
      let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y);
      let H := fun x : E4 => ∑ i : Fin 4, ∑ j : Fin 4, (D (D u i) j x) ^ 2;
      Integrable H volume ∧
        (∫ x : E4, H x) = (∫ x : E4, f x ^ 2) ∧
        ∀ i j : Fin 4, (∫ x : E4, (D (D u i) j x) ^ 2) ≤ ∫ x : E4, f x ^ 2 := by
  intro f hf hSupport Φ D u H
  have hConvolution :=
    FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian f hf hSupport
  have hSmooth : ContDiff ℝ ∞ u := hConvolution.1
  obtain ⟨hFirst, hSecond⟩ :=
    FourCoordinateNewtonDerivativeL2.original_newton_gradient_and_hessian_memLp_two f hf hSupport
  let g (i : Fin 4) := D u i
  let v (n : ℕ) (i : Fin 4) (x : E4) := cutoff (((n : ℝ) + 1)⁻¹ • x) * g i x
  have hCutoff (i : Fin 4) :=
    FourCoordinateSmoothSobolevCutoff.original_smooth_l2_first_jet_cutoff_approximation
      (g i) (coordinateDerivative_smooth hSmooth i) (hFirst i) (hSecond i)
  have hvSmooth (n : ℕ) (i : Fin 4) : ContDiff ℝ ∞ (v n i) := ((hCutoff i).1 n).1
  have hvCompact (n : ℕ) (i : Fin 4) : HasCompactSupport (v n i) := ((hCutoff i).1 n).2
  have hApproxMem (n : ℕ) (i j : Fin 4) : MemLp (D (v n i) j) 2 volume4 := by
    have hCont : Continuous (D (v n i) j) := (coordinateDerivative_smooth (hvSmooth n i) j).continuous
    have hCompact : HasCompactSupport (D (v n i) j) :=
      HasCompactSupport.fderiv_apply ℝ (hvCompact n i) (basis j)
    have hSquareSupport : HasCompactSupport (fun x : E4 => (D (v n i) j x) ^ 2) := by
      apply hCompact.mono
      intro x hx
      change D (v n i) j x ≠ 0
      intro hZero
      exact hx (by simp [hZero])
    have hSquareCont : Continuous (fun x : E4 => (D (v n i) j x) ^ 2) := hCont.pow 2
    apply (memLp_two_iff_integrable_sq hCont.aestronglyMeasurable).2
    exact hSquareCont.integrable_of_hasCompactSupport hSquareSupport
  let z (n : ℕ) (i j : Fin 4) : L2Real := (hApproxMem n i j).toLp (D (v n i) j)
  let w (i j : Fin 4) : L2Real := (hSecond i j).toLp (D (g i) j)
  have hz (n : ℕ) (i j : Fin 4) :
      (⇑(z n i j) : E4 → ℝ) =ᵐ[volume4] D (v n i) j := (hApproxMem n i j).coeFn_toLp
  have hw (i j : Fin 4) : (⇑(w i j) : E4 → ℝ) =ᵐ[volume4] D (g i) j :=
    (hSecond i j).coeFn_toLp
  have hStrong (i j : Fin 4) : Tendsto (fun n => z n i j) atTop (𝓝 (w i j)) :=
    tendsto_toLp_of_sq_error (fun n => hApproxMem n i j) (hSecond i j) ((hCutoff i).2.2 j)
  have hAtN (n : ℕ) : normEnergy (z n) = ‖trace (z n)‖ ^ 2 + (1 / 2 : ℝ) * curlEnergy (z n) :=
    compact_l2_energy (v n) (hvSmooth n) (hvCompact n) (z n) (hz n)
  have hLimit := energy_limit z w hStrong hAtN
  have hSymm (i j : Fin 4) : w i j = w j i := by
    apply Lp.ext
    filter_upwards [hw i j, hw j i] with x h₁ h₂
    rw [h₁, h₂]
    exact mixed_symmetry hSmooth x i j
  have hCurlZero : curlEnergy w = 0 := by
    change (∑ i : Fin 4, ∑ j : Fin 4, ‖w i j - w j i‖ ^ 2) = 0
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    simp [hSymm i j]
  have hTraceRep : (⇑(trace w) : E4 → ℝ) =ᵐ[volume4] f :=
    (sum_rep (fun i => w i i) (fun i => D (g i) i) (fun i => hw i i)).trans
      (Eventually.of_forall fun x => (hConvolution.2 x).2.2.2)
  have hTraceEnergy : ‖trace w‖ ^ 2 = ∫ x : E4, f x ^ 2 :=
    norm_sq_of_rep (trace w) f hTraceRep
  have hMatrix := matrix_energy_rep w (fun i j => D (g i) j) hw
  have hEnergy : (∫ x : E4, H x) = ∫ x : E4, f x ^ 2 := by
    rw [hCurlZero, mul_zero, add_zero] at hLimit
    exact hMatrix.2.symm.trans (hLimit.trans hTraceEnergy)
  refine ⟨hMatrix.1, hEnergy, fun i j => ?_⟩
  rw [← hEnergy]
  apply integral_mono (integrable_square_of_rep (w i j) (D (g i) j) (hw i j)) hMatrix.1
  intro x
  change (D (g i) j x) ^ 2 ≤ ∑ a : Fin 4, ∑ b : Fin 4, (D (g a) b x) ^ 2
  have hRow : (D (g i) j x) ^ 2 ≤ ∑ b : Fin 4, (D (g i) b x) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (D (g i) b x)) (Finset.mem_univ j)
  have hRows : (∑ b : Fin 4, (D (g i) b x) ^ 2) ≤
      ∑ a : Fin 4, ∑ b : Fin 4, (D (g a) b x) ^ 2 :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg (D (g a) b x)))
      (Finset.mem_univ i)
  exact hRow.trans hRows

run_cmd recordBoundary "ACTUAL_ORIGINAL_NEWTON_HESSIAN_ENERGY_AND_COMPONENT_BOUNDS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianL2Energy
