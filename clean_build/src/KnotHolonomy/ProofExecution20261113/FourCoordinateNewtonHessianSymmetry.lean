import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialPairing
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianSymmetry

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
open KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialPairing
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B344:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ef710ee7b0e8_B344_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B344" then
    IO.FS.withFile "B344_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"






private abbrev μ : Measure E4 := volume
private abbrev H := Lp ℝ 2 μ

private def potential (x : E4) : ℝ := -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹

private def U (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ y : E4, potential y * f (x - y) ∂μ

private abbrev D (w : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ := fderiv ℝ w x (basis i)

private theorem direction_smooth {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w) (i : Fin 4) :
    ContDiff ℝ ∞ (D w i) := by
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  exact hDerivative.clm_apply contDiff_const

private theorem direction_support {w : E4 → ℝ} (hw : HasCompactSupport w) (i : Fin 4) :
    HasCompactSupport (D w i) := HasCompactSupport.fderiv_apply ℝ hw (basis i)

private theorem mixed_symmetry {w : E4 → ℝ} (hw : ContDiff ℝ ∞ w) (x : E4) (i j : Fin 4) :
    D (D w i) j x = D (D w j) i x := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have hEval (v u : E4) :
      fderiv ℝ (fun y : E4 => fderiv ℝ w y v) x u = fderiv ℝ (fderiv ℝ w) x u v := by
    let E := ContinuousLinearMap.apply ℝ ℝ v
    have hComp := E.hasFDerivAt.comp x ((hD.differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun T : E4 →L[ℝ] ℝ => T u) hComp.fderiv
  have hSymm : IsSymmSndFDerivAt ℝ w x := hw.contDiffAt.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun y : E4 => fderiv ℝ w y (basis i)) x (basis j) =
    fderiv ℝ (fun y : E4 => fderiv ℝ w y (basis j)) x (basis i)
  rw [hEval, hEval]
  exact hSymm.eq (basis j) (basis i)

private theorem integrable_mul_compact_right {a b : E4 → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hbc : HasCompactSupport b) :
    Integrable (fun x : E4 => a x * b x) μ :=
  (ha.mul hb).integrable_of_hasCompactSupport (hbc.mul_left (f := a))

private theorem direction_ibp {a b : E4 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (i : Fin 4) :
    (∫ x : E4, D a i x * b x ∂μ) = -(∫ x : E4, a x * D b i x ∂μ) := by
  have ha'b := integrable_mul_compact_right (direction_smooth ha i).continuous hb.continuous hbc
  have hab' := integrable_mul_compact_right ha.continuous (direction_smooth hb i).continuous
    (direction_support hbc i)
  have hab := integrable_mul_compact_right ha.continuous hb.continuous hbc
  have hParts : (∫ x : E4, a x * D b i x ∂μ) = -(∫ x : E4, D a i x * b x ∂μ) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ha'b hab' hab
      (fun x _ => ha.differentiable (by simp) x) (fun x _ => hb.differentiable (by simp) x)
  calc
    _ = -(-(∫ x : E4, D a i x * b x ∂μ)) := (neg_neg _).symm
    _ = _ := congrArg Neg.neg hParts.symm

run_cmd recordBoundary "ACTUAL_SCALAR_IBP_AND_MIXED_DERIVATIVE_SYMMETRY_END"

private theorem symmetric_on_tests (i j : Fin 4) {f g : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x : E4, D (D (U f) i) j x * g x ∂μ) =
      ∫ x : E4, f x * D (D (U g) i) j x ∂μ := by
  have hu : ContDiff ℝ ∞ (U f) :=
    (actual_newton_convolution_smooth_and_solves_laplacian f hf hfc).1
  have hDg := direction_smooth hg j
  have hDgc := direction_support hgc j
  let q := D (D g i) j
  have hq : ContDiff ℝ ∞ q := direction_smooth (direction_smooth hg i) j
  have hqc : HasCompactSupport q := direction_support (direction_support hgc i) j
  have hPotential :
      (∫ x : E4, U f x * q x ∂μ) = ∫ x : E4, f x * U q x ∂μ :=
    (original_newton_potential_symmetric_pairing f q hf.continuous hfc hq.continuous hqc).2.2
  have hComm (x : E4) : D (D (U g) i) j x = U q x :=
    (((actual_newton_convolution_smooth_and_solves_laplacian g hg hgc).2 x).2.2.1 j i).2
  calc
    _ = -(∫ x : E4, D (U f) i x * D g j x ∂μ) :=
      direction_ibp (direction_smooth hu i) hg hgc j
    _ = ∫ x : E4, U f x * D (D g j) i x ∂μ := by
      have h := direction_ibp hu hDg hDgc i
      exact (congrArg Neg.neg h).trans (neg_neg _)
    _ = ∫ x : E4, U f x * q x ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (fun a : ℝ => U f x * a) (mixed_symmetry hg x j i)
    _ = ∫ x : E4, f x * U q x ∂μ := hPotential
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (fun a : ℝ => f x * a) (hComm x).symm

run_cmd recordBoundary "ACTUAL_DOUBLE_IBP_AND_NEWTON_POTENTIAL_PAIRING_END"

private theorem inner_eq_integral (a b : H) : inner ℝ a b = ∫ x : E4, a x * b x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [Real.inner_apply, mul_comm]

private theorem integrable_pair (a b : H) : Integrable (fun x : E4 => a x * b x) μ := by
  simpa only [Real.inner_apply, mul_comm] using (L2.integrable_inner (𝕜 := ℝ) a b)

private def smoothCore : Set H :=
  {a | ∃ w : E4 → ℝ, (fun x : E4 => a x) =ᵐ[μ] w ∧ HasCompactSupport w ∧ ContDiff ℝ ∞ w}

private theorem smoothCore_dense : Dense smoothCore :=
  Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := μ) (p := 2) ENNReal.ofNat_ne_top

private def HasSmoothAction (i j : Fin 4) (T : H →L[ℝ] H) : Prop :=
  ∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
    (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D (U f) i) j

private theorem inner_symmetric_core (i j : Fin 4) (T : H →L[ℝ] H)
    (hAction : HasSmoothAction i j T) {a b : H} (ha : a ∈ smoothCore) (hb : b ∈ smoothCore) :
    inner ℝ (T a) b = inner ℝ a (T b) := by
  obtain ⟨f, hf, hfc, hfs⟩ := ha
  obtain ⟨g, hg, hgc, hgs⟩ := hb
  have hf₂ : MemLp f 2 μ := (Lp.memLp a).ae_eq hf
  have hg₂ : MemLp g 2 μ := (Lp.memLp b).ae_eq hg
  have hToA : hf₂.toLp f = a := Lp.ext (hf₂.coeFn_toLp.trans hf.symm)
  have hToB : hg₂.toLp g = b := Lp.ext (hg₂.coeFn_toLp.trans hg.symm)
  have hTf : (fun x : E4 => T a x) =ᵐ[μ] D (D (U f) i) j := by
    simpa only [hToA] using hAction f hfs hfc hf₂
  have hTg : (fun x : E4 => T b x) =ᵐ[μ] D (D (U g) i) j := by
    simpa only [hToB] using hAction g hgs hgc hg₂
  calc
    _ = ∫ x : E4, D (D (U f) i) j x * g x ∂μ := by
      rw [inner_eq_integral]
      apply integral_congr_ae
      filter_upwards [hTf, hg] with x h₁ h₂
      exact congrArg₂ (· * ·) h₁ h₂
    _ = ∫ x : E4, f x * D (D (U g) i) j x ∂μ := symmetric_on_tests i j hfs hfc hgs hgc
    _ = _ := by
      rw [inner_eq_integral]
      apply integral_congr_ae
      filter_upwards [hf, hTg] with x h₁ h₂
      exact congrArg₂ (· * ·) h₁.symm h₂.symm

private theorem equal_on_dense_core {F G : H → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hEq : ∀ x : H, x ∈ smoothCore → F x = G x) (x : H) : F x = G x := by
  have hSubset : smoothCore ⊆ {z : H | F z = G z} := fun z hz => hEq z hz
  exact closure_minimal hSubset (isClosed_eq hF hG) (smoothCore_dense x)

private theorem inner_symmetric (i j : Fin 4) (T : H →L[ℝ] H)
    (hAction : HasSmoothAction i j T) (a b : H) :
    inner ℝ (T a) b = inner ℝ a (T b) := by
  have hLeft (y : H) (hy : y ∈ smoothCore) (x : H) :
      inner ℝ (T x) y = inner ℝ x (T y) :=
    equal_on_dense_core
      (F := fun z : H => inner ℝ (T z) y) (G := fun z : H => inner ℝ z (T y))
      (T.continuous.inner continuous_const) (continuous_id.inner continuous_const)
      (fun z hz => inner_symmetric_core i j T hAction hz hy) x
  exact equal_on_dense_core
    (F := fun z : H => inner ℝ (T a) z) (G := fun z : H => inner ℝ a (T z))
    (continuous_const.inner continuous_id) (continuous_const.inner T.continuous)
    (fun z hz => hLeft z hz a) b

run_cmd recordBoundary "ACTUAL_L2_PAIRING_AND_DENSE_EXTENSION_END"


theorem original_newton_hessian_real_l2_symmetry :
  let μ : Measure E4 := volume;
  let H := Lp ℝ 2 μ;
  let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  let U := fun (f : E4 → ℝ) (x : E4) => ∫ y : E4, Φ y * f (x - y) ∂μ;
  ∀ (i j : Fin 4) (T : H →L[ℝ] H),
    (∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
      (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D (U f) i) j) →
    ∀ f g : H, Integrable (fun x : E4 => T f x * g x) μ ∧
      Integrable (fun x : E4 => f x * T g x) μ ∧
      (∫ x : E4, T f x * g x ∂μ) = ∫ x : E4, f x * T g x ∂μ := by
  dsimp only
  intro i j T hAction f g
  refine ⟨integrable_pair (T f) g, integrable_pair f (T g), ?_⟩
  rw [← inner_eq_integral, ← inner_eq_integral]
  exact inner_symmetric i j T hAction f g

run_cmd recordBoundary "ACTUAL_ORIGINAL_NEWTON_HESSIAN_SYMMETRY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianSymmetry
