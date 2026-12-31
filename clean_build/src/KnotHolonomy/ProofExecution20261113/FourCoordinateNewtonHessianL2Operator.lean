import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianOffSupport
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonDerivativeL2
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianL2Energy
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

open scoped _root_.Topology ENNReal NNReal InnerProductSpace

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianL2Operator

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped ContDiff
open scoped MeasureTheory
open scoped Topology
open Filter

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B319:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b8a3be289c21_B319_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B319" then
    IO.FS.withFile "B319_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev volume4 : Measure E4 := volume
private abbrev L2Real := Lp ℝ 2 volume4

private abbrev newton (x : E4) : ℝ := -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹

private abbrev potential (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ y : E4, newton y * f (x - y)

private abbrev derivative (f : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis i)

private abbrev hessianComponent (f : E4 → ℝ) (i j : Fin 4) : E4 → ℝ :=
  derivative (derivative (potential f) i) j

private theorem derivative_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (derivative f i) := by
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hDerivative.clm_apply contDiff_const

private theorem derivative_add {f g : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) :
    derivative (fun x => f x + g x) i = fun x => derivative f i x + derivative g i x := by
  funext x
  exact congrArg (fun A : E4 →L[ℝ] ℝ => A (basis i))
    (fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x))

private theorem derivative_scale {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (i : Fin 4) :
    derivative (fun x => r * f x) i = fun x => r * derivative f i x := by
  funext x
  exact congrArg (fun A : E4 →L[ℝ] ℝ => A (basis i))
    (fderiv_fun_const_smul (hf.differentiable (by simp) x) r)

private theorem potential_is_smooth {f : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ContDiff ℝ ∞ (potential f) :=
  (FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian f hf hc).1

private theorem potential_add {f g : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    potential (fun x => f x + g x) = fun x => potential f x + potential g x := by
  funext x
  have hIntF :=
    ((FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian
      f hf hfc).2 x).1
  have hIntG :=
    ((FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian
      g hg hgc).2 x).1
  calc
    _ = ∫ y : E4, newton y * f (x - y) + newton y * g (x - y) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change newton y * (f (x - y) + g (x - y)) = _
      rw [mul_add]
    _ = _ := integral_add hIntF hIntG

private theorem potential_scale (f : E4 → ℝ) (r : ℝ) :
    potential (fun x => r * f x) = fun x => r * potential f x := by
  funext x
  calc
    _ = ∫ y : E4, r * (newton y * f (x - y)) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change newton y * (r * f (x - y)) = r * (newton y * f (x - y))
      ring
    _ = _ := integral_const_mul r _

private theorem component_add {f g : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i j : Fin 4) :
    hessianComponent (fun x => f x + g x) i j =
      fun x => hessianComponent f i j x + hessianComponent g i j x := by
  have hsF := potential_is_smooth hf hfc
  have hsG := potential_is_smooth hg hgc
  unfold hessianComponent
  rw [potential_add hf hfc hg hgc, derivative_add hsF hsG i,
    derivative_add (derivative_smooth hsF i) (derivative_smooth hsG i) j]

private theorem component_scale {f : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (r : ℝ) (i j : Fin 4) :
    hessianComponent (fun x => r * f x) i j = fun x => r * hessianComponent f i j x := by
  have hs := potential_is_smooth hf hfc
  unfold hessianComponent
  rw [potential_scale f r, derivative_scale hs r i, derivative_scale (derivative_smooth hs i) r j]

run_cmd recordBoundary "ACTUAL_NEWTON_HESSIAN_LINEARITY_END"

private theorem add_rep (a b : L2Real) (f g : E4 → ℝ)
    (ha : (⇑a : E4 → ℝ) =ᵐ[volume4] f) (hb : (⇑b : E4 → ℝ) =ᵐ[volume4] g) :
    (⇑(a + b) : E4 → ℝ) =ᵐ[volume4] fun x => f x + g x := by
  filter_upwards [Lp.coeFn_add a b, ha, hb] with x hSum hf hg
  change (a + b) x = a x + b x at hSum
  rw [hSum, hf, hg]

private theorem scale_rep (r : ℝ) (a : L2Real) (f : E4 → ℝ)
    (ha : (⇑a : E4 → ℝ) =ᵐ[volume4] f) :
    (⇑(r • a) : E4 → ℝ) =ᵐ[volume4] fun x => r * f x := by
  filter_upwards [Lp.coeFn_smul r a, ha] with x hScale hf
  change (r • a) x = r * a x at hScale
  rw [hScale, hf]

private def smoothCore : Submodule ℝ L2Real where
  carrier := {a | ∃ f : E4 → ℝ, (⇑a : E4 → ℝ) =ᵐ[volume4] f ∧
    HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  zero_mem' := ⟨0, Lp.coeFn_zero ℝ 2 volume4, HasCompactSupport.zero, contDiff_const⟩
  add_mem' := by
    rintro a b ⟨f, ha, hfc, hfs⟩ ⟨g, hb, hgc, hgs⟩
    exact ⟨fun x => f x + g x, add_rep a b f g ha hb, hfc.add hgc, hfs.add hgs⟩
  smul_mem' := by
    rintro r a ⟨f, ha, hfc, hfs⟩
    exact ⟨fun x => r * f x, scale_rep r a f ha,
      hfc.comp_left (g := fun t : ℝ => r * t) (mul_zero r),
      (contDiff_const (c := r)).mul hfs⟩

private theorem smoothCore_dense : Dense (smoothCore : Set L2Real) :=
  Lp.dense_hasCompactSupport_contDiff (p := 2) (by norm_num)

private def representative (a : smoothCore) : E4 → ℝ :=
  Classical.choose a.property

private theorem representative_spec (a : smoothCore) :
    (⇑(a : L2Real) : E4 → ℝ) =ᵐ[volume4] representative a ∧
      HasCompactSupport (representative a) ∧ ContDiff ℝ ∞ (representative a) :=
  Classical.choose_spec a.property

private theorem representative_eq (a : smoothCore) {f : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hRep : (⇑(a : L2Real) : E4 → ℝ) =ᵐ[volume4] f) :
    representative a = f :=
  ((representative_spec a).2.2.continuous.ae_eq_iff_eq volume4 hf.continuous).1
    ((representative_spec a).1.symm.trans hRep)

private theorem coreValue_memLp (i j : Fin 4) (a : smoothCore) :
    MemLp (hessianComponent (representative a) i j) 2 volume4 :=
  (FourCoordinateNewtonDerivativeL2.original_newton_gradient_and_hessian_memLp_two
    (representative a) (representative_spec a).2.2 (representative_spec a).2.1).2 i j

private def coreValue (i j : Fin 4) (a : smoothCore) : L2Real :=
  (coreValue_memLp i j a).toLp (hessianComponent (representative a) i j)

private theorem coreValue_ae (i j : Fin 4) (a : smoothCore) :
    (⇑(coreValue i j a) : E4 → ℝ) =ᵐ[volume4] hessianComponent (representative a) i j :=
  (coreValue_memLp i j a).coeFn_toLp

private theorem coreValue_matches (i j : Fin 4) (a : smoothCore) {f : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hRep : (⇑(a : L2Real) : E4 → ℝ) =ᵐ[volume4] f) :
    (⇑(coreValue i j a) : E4 → ℝ) =ᵐ[volume4] hessianComponent f i j := by
  rw [← representative_eq a hf hRep]
  exact coreValue_ae i j a

run_cmd recordBoundary "ACTUAL_DENSE_SMOOTH_CORE_AND_REPRESENTATIVE_END"

private def coreLinear (i j : Fin 4) : smoothCore →ₗ[ℝ] L2Real where
  toFun := coreValue i j
  map_add' := by
    intro a b
    let f := representative a
    let g := representative b
    have ha := representative_spec a
    have hb := representative_spec b
    have hSum : (⇑((a + b : smoothCore) : L2Real) : E4 → ℝ) =ᵐ[volume4]
        (fun x => f x + g x) := add_rep (a : L2Real) (b : L2Real) f g ha.1 hb.1
    have hAdd := coreValue_matches i j (a + b) (ha.2.2.add hb.2.2) hSum
    have hPoint := congrFun (component_add ha.2.2 ha.2.1 hb.2.2 hb.2.1 i j)
    apply Lp.ext
    filter_upwards [hAdd, add_rep (coreValue i j a) (coreValue i j b)
      (hessianComponent f i j) (hessianComponent g i j) (coreValue_ae i j a)
      (coreValue_ae i j b)] with x hx hy
    exact hx.trans ((hPoint x).trans hy.symm)
  map_smul' := by
    intro r a
    let f := representative a
    have ha := representative_spec a
    have hScale : (⇑((r • a : smoothCore) : L2Real) : E4 → ℝ) =ᵐ[volume4]
        (fun x => r * f x) := scale_rep r (a : L2Real) f ha.1
    have hOut := coreValue_matches i j (r • a) ((contDiff_const (c := r)).mul ha.2.2) hScale
    have hPoint := congrFun (component_scale ha.2.2 ha.2.1 r i j)
    apply Lp.ext
    filter_upwards [hOut, scale_rep r (coreValue i j a) (hessianComponent f i j)
      (coreValue_ae i j a)] with x hx hy
    exact hx.trans ((hPoint x).trans hy.symm)

private theorem norm_sq_of_rep (a : L2Real) (f : E4 → ℝ)
    (ha : (⇑a : E4 → ℝ) =ᵐ[volume4] f) : ‖a‖ ^ 2 = ∫ x : E4, f x ^ 2 := by
  calc
    _ = inner ℝ a a := (real_inner_self_eq_norm_sq a).symm
    _ = ∫ x : E4, inner ℝ (a x) (a x) := MeasureTheory.L2.inner_def a a
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [hx, Real.inner_apply, pow_two]

private theorem coreValue_norm (i j : Fin 4) (a : smoothCore) :
    ‖coreValue i j a‖ ≤ ‖a‖ := by
  have hs := representative_spec a
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  change ‖coreValue i j a‖ ^ 2 ≤ ‖(a : L2Real)‖ ^ 2
  rw [norm_sq_of_rep (coreValue i j a) _ (coreValue_ae i j a),
    norm_sq_of_rep (a : L2Real) _ hs.1]
  exact (FourCoordinateNewtonHessianL2Energy.original_newton_hessian_exact_l2_energy
    (representative a) hs.2.2 hs.2.1).2.2 i j

private def coreContinuous (i j : Fin 4) : smoothCore →L[ℝ] L2Real :=
  (coreLinear i j).mkContinuous 1 fun a => by
    change ‖coreValue i j a‖ ≤ 1 * ‖a‖
    simpa only [one_mul] using coreValue_norm i j a

private theorem coreContinuous_norm (i j : Fin 4) : ‖coreContinuous i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  change ‖coreValue i j a‖ ≤ 1 * ‖a‖
  simpa only [one_mul] using coreValue_norm i j a

run_cmd recordBoundary "ACTUAL_CORE_CONTRACTION_END"

private theorem inclusion_dense : DenseRange (smoothCore.subtypeL : smoothCore → L2Real) := by
  have hRange : Set.range (smoothCore.subtypeL : smoothCore → L2Real) = (smoothCore : Set L2Real) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · intro ha
      exact ⟨⟨a, ha⟩, rfl⟩
  show Dense (Set.range (smoothCore.subtypeL : smoothCore → L2Real))
  rw [hRange]
  exact smoothCore_dense

private theorem inclusion_isometry : Isometry (smoothCore.subtypeL : smoothCore → L2Real) :=
  isometry_subtype_coe

theorem original_newton_hessian_component_l2_operator :
    let H := Lp ℝ 2 (volume : Measure E4);
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ w x (basis i);
      let u := fun (f : E4 → ℝ) (x : E4) => ∫ y : E4, Φ y * f (x - y);
      let K := fun (i j : Fin 4) (x : E4) =>
        (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
          (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3);
      ∀ i j : Fin 4, ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧
        ∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 volume,
          ((fun x : E4 => (T (hf.toLp f)) x) =ᵐ[(volume : Measure E4)] D (D (u f) i) j) ∧
          ((fun x : E4 => (T (hf.toLp f)) x) =ᵐ[(volume : Measure E4).restrict (tsupport f)ᶜ]
            fun x : E4 => ∫ z : E4, K i j (x - z) * f z) := by
  intro H Φ D u K i j
  let T := (coreContinuous i j).extend smoothCore.subtypeL
  have hExtensionNorm : ‖T‖ ≤ 1 := by
    have h := (coreContinuous i j).opNorm_extend_le (N := (1 : ℝ≥0)) inclusion_dense
      (fun a => by change ‖a‖ ≤ (1 : ℝ) * ‖a‖; rw [one_mul])
    have hNorm : ‖T‖ ≤ ‖coreContinuous i j‖ := by simpa using h
    exact hNorm.trans (coreContinuous_norm i j)
  refine ⟨T, hExtensionNorm, ?_⟩
  intro f hSmooth hCompact hf
  let a : smoothCore := ⟨hf.toLp f, ⟨f, hf.coeFn_toLp, hCompact, hSmooth⟩⟩
  have hExtend : T (hf.toLp f) = coreValue i j a :=
    (coreContinuous i j).extend_eq inclusion_dense inclusion_isometry.isUniformInducing a
  have hValue : (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[volume4] D (D (u f) i) j := by
    rw [hExtend]
    exact coreValue_matches i j a hSmooth hf.coeFn_toLp
  refine ⟨hValue, ?_⟩
  have hOff := (FourCoordinateNewtonHessianOffSupport.original_newton_hessian_convolution_off_support
    f hSmooth hCompact).1
  filter_upwards [ae_restrict_of_ae hValue, ae_restrict_mem (μ := volume4)
    (isClosed_tsupport f).measurableSet.compl] with x hx hOutside
  exact hx.trans (hOff x hOutside i j).2

run_cmd recordBoundary "ACTUAL_EXTENSION_DENSE_CORE_AND_OFF_SUPPORT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianL2Operator
