import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombNewtonPotential
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Lp.SmoothApprox

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

local instance b371LpThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
local instance b371LpFour : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
local instance b371LpTwelve : Fact (1 ≤ (12 : ENNReal)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombWeakRightInverse

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B371:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2b24205e37c3_B371_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B371" then
    IO.FS.withFile "B371_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def directional (f : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis i)

private theorem directional_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (directional f i) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem directional_compactSupport {f : E4 → ℝ} (hf : HasCompactSupport f)
    (i : Fin 4) : HasCompactSupport (directional f i) :=
  HasCompactSupport.fderiv_apply ℝ hf (basis i)

private theorem chart_divergence_rank_one (f : E4 → ℝ) (i : Fin 4) (x : E4)
    (hf : DifferentiableAt ℝ f x) :
    (∑ k : Fin 4,
      inner ℝ (fderiv ℝ (fun y : E4 => f y • basis i) x (basis k)) (basis k)) =
      directional f i x := by
  have hOrthonormal : Orthonormal ℝ basis := EuclideanSpace.orthonormal_single
  have hBasis (k : Fin 4) :
      inner ℝ (basis i) (basis k) = (if k = i then 1 else 0) := by
    simpa only [eq_comm] using (orthonormal_iff_ite.mp hOrthonormal) i k
  simp [fderiv_smul_const hf, real_inner_smul_left, hBasis, mul_ite, directional]

private theorem first_directional_green (g φ : E4 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) (hφCompact : HasCompactSupport φ)
    (i : Fin 4) :
    (∫ x : E4, directional g i x * φ x) = -(∫ x : E4, g x * directional φ i x) := by
  let f : E4 → ℝ := fun x => g x * φ x
  let W : E4 → E4 := fun x => f x • basis i
  have hf : ContDiff ℝ ∞ f := hg.mul hφ
  have hfCompact : HasCompactSupport f := hφCompact.mul_left
  have hW : ContDiff ℝ 1 W := (hf.smul_const (basis i)).of_le (by simp)
  have hWCompact : HasCompactSupport W := hfCompact.smul_right
  have hDiv :=
    KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
      W hW hWCompact
  have hLeft : Integrable (fun x : E4 => g x * directional φ i x) volume :=
    (hg.continuous.mul (directional_smooth hφ i).continuous).integrable_of_hasCompactSupport
      (directional_compactSupport hφCompact i).mul_left
  have hRight : Integrable (fun x : E4 => φ x * directional g i x) volume :=
    (hφ.continuous.mul (directional_smooth hg i).continuous).integrable_of_hasCompactSupport
      hφCompact.mul_right
  have hZero : (∫ x : E4, g x * directional φ i x + φ x * directional g i x) = 0 := by
    calc
      _ = (∫ x : E4, directional f i x) := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        have hg' : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
        have hφ' : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
        simp [directional, f, fderiv_fun_mul hg' hφ', smul_eq_mul]
      _ = (∫ x : E4, ∑ k : Fin 4, inner ℝ (fderiv ℝ W x (basis k)) (basis k)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          (chart_divergence_rank_one f i x (hf.differentiable (by simp) x)).symm
      _ = 0 := hDiv
  rw [integral_add hLeft hRight] at hZero
  have hComm : (∫ x : E4, directional g i x * φ x) = ∫ x : E4, φ x * directional g i x :=
    integral_congr_ae (Eventually.of_forall (fun _ => mul_comm _ _))
  rw [hComm]
  linarith

run_cmd recordBoundary "ACTUAL_B215_GREEN_ON_COMPACT_TESTS_END"


private abbrev μ : Measure E4 := volume
private abbrev LpReal (p : ENNReal) := Lp ℝ p μ
private abbrev VectorLp (p : ENNReal) := Fin 4 → LpReal p
private abbrev JetLp (p : ENNReal) := Fin 4 → Fin 4 → LpReal p

private abbrev dualExponent (p : ENNReal) : ENNReal := (1 - p⁻¹)⁻¹

private theorem actual_dual_conjugate (p : ENNReal) (hp : 1 ≤ p) :
    ENNReal.HolderConjugate p (dualExponent p) := by
  rw [ENNReal.holderConjugate_iff, show (dualExponent p)⁻¹ = 1 - p⁻¹ from inv_inv _]
  have hInv : p⁻¹ ≤ 1 := by
    simpa only [inv_one] using (ENNReal.inv_le_inv.mpr hp)
  rw [add_comm, tsub_add_cancel_of_le hInv]

section Pairing

variable (p : ENNReal) [Fact (1 ≤ p)]

local instance actualDualHolder : ENNReal.HolderConjugate p (dualExponent p) :=
  actual_dual_conjugate p (Fact.out : 1 ≤ p)

local instance actualDualExponentOneLe : Fact (1 ≤ dualExponent p) :=
  ⟨ENNReal.HolderConjugate.one_le (dualExponent p) p⟩

private def testFunctional (ψ : E4 → ℝ) (hψ : MemLp ψ (dualExponent p) μ) :
    LpReal p →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p (dualExponent p)).flip (hψ.toLp ψ)

private theorem testFunctional_apply {ψ : E4 → ℝ} (hψ : MemLp ψ (dualExponent p) μ)
    (f : LpReal p) : testFunctional p ψ hψ f = ∫ x : E4, f x * ψ x ∂μ := by
  rw [testFunctional, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp] with x hx
  change hψ.toLp ψ x = ψ x at hx
  rw [ContinuousLinearMap.mul_apply', hx]

private theorem test_product_integrable {ψ : E4 → ℝ} (hψ : MemLp ψ (dualExponent p) μ)
    (f : LpReal p) : Integrable (fun x : E4 => f x * ψ x) μ :=
  memLp_one_iff_integrable.mp <|
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (Lp.memLp f) hψ

end Pairing

run_cmd recordBoundary "ACTUAL_HOLDER_PAIRINGS_AND_INTEGRABLE_TEST_PRODUCTS_END"


private abbrev RawField := Fin 4 → E4 → ℝ
private abbrev Coefficients := Fin 4 → Matrix (Fin 4) (Fin 4) ℝ

private abbrev coreLift (p : ENNReal) (g : RawField) (hg : ∀ a, MemLp (g a) p μ) :
    VectorLp p :=
  fun a => (hg a).toLp (g a)

private abbrev smoothCore (p : ENNReal) : Set (VectorLp p) :=
  {u | ∀ a, ∃ g : E4 → ℝ, (fun x : E4 => u a x) =ᵐ[μ] g ∧
    HasCompactSupport g ∧ ContDiff ℝ ∞ g}

private theorem smoothCore_dense (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Dense (smoothCore p) := by
  let S : Set (LpReal p) := {f | ∃ g : E4 → ℝ, (fun x : E4 => f x) =ᵐ[μ] g ∧
    HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hS : Dense S := Lp.dense_hasCompactSupport_contDiff (μ := μ) (p := p) hp
  refine (dense_pi (univ : Set (Fin 4)) (s := fun _ => S) (fun _ _ => hS)).mono ?_
  intro u hu a
  exact hu a (mem_univ a)

private theorem smoothCore_rep {p : ENNReal} {u : VectorLp p} (hu : u ∈ smoothCore p) :
    ∃ g : RawField, (∀ a, ContDiff ℝ ∞ (g a)) ∧ (∀ a, HasCompactSupport (g a)) ∧
      ∃ hg : ∀ a, MemLp (g a) p μ, coreLift p g hg = u := by
  change ∀ a, ∃ g : E4 → ℝ, (fun x : E4 => u a x) =ᵐ[μ] g ∧
    HasCompactSupport g ∧ ContDiff ℝ ∞ g at hu
  choose g hAE hCompact hSmooth using hu
  let hg : ∀ a, MemLp (g a) p μ :=
    fun a => (hSmooth a).continuous.memLp_of_hasCompactSupport (hCompact a)
  refine ⟨g, hSmooth, hCompact, hg, ?_⟩
  funext a
  exact Lp.ext ((hg a).coeFn_toLp.trans (hAE a).symm)

private abbrev SmoothKernel (A : Coefficients) (Q : RawField → RawField) : Prop :=
  ∀ g : RawField, (∀ a, ContDiff ℝ ∞ (g a)) → (∀ a, HasCompactSupport (g a)) →
    (∀ i, ContDiff ℝ ∞ (Q g i)) ∧
      ∀ a : Fin 4, ∀ x : E4, (∑ j : Fin 4, ∑ i : Fin 4, A j a i * directional (Q g i) j x) = g a x

private abbrev ValueMatch (p r : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (Q : RawField → RawField) (R : VectorLp p →L[ℝ] VectorLp r) : Prop :=
  ∀ g : RawField, (∀ a, ContDiff ℝ ∞ (g a)) → (∀ a, HasCompactSupport (g a)) →
    ∀ (hg : ∀ a, MemLp (g a) p μ) (i : Fin 4),
      (fun x : E4 => R (coreLift p g hg) i x) =ᵐ[μ] Q g i

private abbrev GradientMatch (p : ENNReal) [Fact (1 ≤ p)]
    (Q : RawField → RawField) (G : VectorLp p →L[ℝ] JetLp p) : Prop :=
  ∀ g : RawField, (∀ a, ContDiff ℝ ∞ (g a)) → (∀ a, HasCompactSupport (g a)) →
    ∀ (hg : ∀ a, MemLp (g a) p μ) (j i : Fin 4),
      (fun x : E4 => G (coreLift p g hg) j i x) =ᵐ[μ] directional (Q g i) j

run_cmd recordBoundary "ACTUAL_FINITE_PRODUCT_DENSE_SMOOTH_CORE_END"

private theorem weak_gradient_component {p r : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ⊤) (Q : RawField → RawField)
    (hKernel : ∀ g : RawField, (∀ a, ContDiff ℝ ∞ (g a)) → (∀ a, HasCompactSupport (g a)) →
      ∀ i, ContDiff ℝ ∞ (Q g i))
    (R : VectorLp p →L[ℝ] VectorLp r) (G : VectorLp p →L[ℝ] JetLp p)
    (hR : ValueMatch p r Q R) (hG : GradientMatch p Q G)
    (u : VectorLp p) (i j : Fin 4) (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφCompact : HasCompactSupport φ) :
    Integrable (fun x : E4 => G u j i x * φ x) μ ∧
      Integrable (fun x : E4 => R u i x * directional φ j x) μ ∧
      (∫ x : E4, G u j i x * φ x ∂μ) = -(∫ x : E4, R u i x * directional φ j x ∂μ) := by
  have hTest : MemLp φ (dualExponent p) μ :=
    hφ.continuous.memLp_of_hasCompactSupport hφCompact
  have hTestDeriv : MemLp (directional φ j) (dualExponent r) μ :=
    (directional_smooth hφ j).continuous.memLp_of_hasCompactSupport
      (directional_compactSupport hφCompact j)
  let leftReadout : VectorLp p →L[ℝ] LpReal p :=
    (ContinuousLinearMap.proj i : VectorLp p →L[ℝ] LpReal p).comp
      ((ContinuousLinearMap.proj j : JetLp p →L[ℝ] VectorLp p).comp G)
  let rightReadout : VectorLp p →L[ℝ] LpReal r :=
    (ContinuousLinearMap.proj i : VectorLp r →L[ℝ] LpReal r).comp R
  let left := (testFunctional p φ hTest).comp leftReadout
  let right := -((testFunctional r (directional φ j) hTestDeriv).comp rightReadout)
  have hLeft (v : VectorLp p) : left v = ∫ x : E4, G v j i x * φ x ∂μ :=
    testFunctional_apply p hTest (G v j i)
  have hRight (v : VectorLp p) : right v = -(∫ x : E4, R v i x * directional φ j x ∂μ) :=
    congrArg Neg.neg (testFunctional_apply r hTestDeriv (R v i))
  have hOn : EqOn left right (smoothCore p) := by
    intro v hv
    obtain ⟨g, hg, hgc, hgLp, hLift⟩ := smoothCore_rep hv
    rw [← hLift, hLeft, hRight]
    have hGI : (∫ x : E4, G (coreLift p g hgLp) j i x * φ x ∂μ) =
        ∫ x : E4, directional (Q g i) j x * φ x ∂μ :=
      integral_congr_ae ((hG g hg hgc hgLp j i).mono (fun x hx => congrArg (fun t => t * φ x) hx))
    have hRI : (∫ x : E4, R (coreLift p g hgLp) i x * directional φ j x ∂μ) =
        ∫ x : E4, Q g i x * directional φ j x ∂μ :=
      integral_congr_ae ((hR g hg hgc hgLp i).mono
        (fun x hx => congrArg (fun t => t * directional φ j x) hx))
    rw [hGI, hRI]
    exact first_directional_green (Q g i) φ (hKernel g hg hgc i) hφ hφCompact j
  have hEq := (hOn.closure left.continuous right.continuous) ((smoothCore_dense p hp) u)
  exact ⟨test_product_integrable p hTest (G u j i),
    test_product_integrable r hTestDeriv (R u i), (hLeft u).symm.trans (hEq.trans (hRight u))⟩

run_cmd recordBoundary "ACTUAL_WEAK_DERIVATIVE_ON_WHOLE_ORIGINAL_INPUTS_END"


private def firstOrderAssembly (p : ENNReal) [Fact (1 ≤ p)] (A : Coefficients) (a : Fin 4) :
    JetLp p →L[ℝ] LpReal p :=
  ∑ j : Fin 4, ∑ i : Fin 4, A j a i •
    (ContinuousLinearMap.proj i : VectorLp p →L[ℝ] LpReal p).comp
      (ContinuousLinearMap.proj j : JetLp p →L[ℝ] VectorLp p)

private theorem firstOrderAssembly_apply (p : ENNReal) [Fact (1 ≤ p)]
    (A : Coefficients) (a : Fin 4) (v : JetLp p) :
    firstOrderAssembly p A a v = ∑ j : Fin 4, ∑ i : Fin 4, A j a i • v j i := by
  simp only [firstOrderAssembly, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private theorem firstOrderAssembly_ae (p : ENNReal) [Fact (1 ≤ p)]
    (A : Coefficients) (a : Fin 4) (v : JetLp p) :
    (fun x : E4 => firstOrderAssembly p A a v x)
      =ᵐ[μ] fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * v j i x := by
  rw [firstOrderAssembly_apply]
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 4 =>
    ∑ i : Fin 4, A j a i • v j i)).trans ?_
  have hRow (j : Fin 4) :
      (fun x : E4 => (∑ i : Fin 4, A j a i • v j i : LpReal p) x) =ᵐ[μ]
        fun x : E4 => ∑ i : Fin 4, A j a i * v j i x := by
    refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 4 => A j a i • v j i)).trans ?_
    have hEach (i : Fin 4) :
        (fun x : E4 => (A j a i • v j i) x) =ᵐ[μ] fun x : E4 => A j a i * v j i x :=
      Lp.coeFn_smul (A j a i) (v j i)
    filter_upwards [ae_all_iff.2 hEach] with x hx
    exact Finset.sum_congr rfl (fun i _ => hx i)
  filter_upwards [ae_all_iff.2 hRow] with x hx
  exact Finset.sum_congr rfl (fun j _ => hx j)

private theorem right_inverse_component {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : Coefficients) (Q : RawField → RawField) (hKernel : SmoothKernel A Q)
    (G : VectorLp p →L[ℝ] JetLp p) (hG : GradientMatch p Q G)
    (u : VectorLp p) (a : Fin 4) :
    (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G u j i x)
      =ᵐ[μ] fun x : E4 => u a x := by
  let left := (firstOrderAssembly p A a).comp G
  let right : VectorLp p →L[ℝ] LpReal p := ContinuousLinearMap.proj a
  have hOn : EqOn left right (smoothCore p) := by
    intro v hv
    obtain ⟨g, hg, hgc, hgLp, hLift⟩ := smoothCore_rep hv
    rw [← hLift]
    change firstOrderAssembly p A a (G (coreLift p g hgLp)) = (hgLp a).toLp (g a)
    apply Lp.ext
    refine (firstOrderAssembly_ae p A a (G (coreLift p g hgLp))).trans ?_
    refine Filter.EventuallyEq.trans ?_ (hgLp a).coeFn_toLp.symm
    have hEach := hG g hg hgc hgLp
    filter_upwards [ae_all_iff.2 (fun j : Fin 4 => ae_all_iff.2 (hEach j))] with x hx
    calc
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * G (coreLift p g hgLp) j i x) =
          ∑ j : Fin 4, ∑ i : Fin 4, A j a i * directional (Q g i) j x := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun t => A j a i * t) (hx j i)
      _ = g a x := (hKernel g hg hgc).2 a x
  have hEq : firstOrderAssembly p A a (G u) = u a :=
    (hOn.closure left.continuous right.continuous) ((smoothCore_dense p hp) u)
  have hVal := (firstOrderAssembly_ae p A a (G u)).symm
  rw [hEq] at hVal
  exact hVal

run_cmd recordBoundary "ACTUAL_FINITE_FIRST_ORDER_MAP_AND_DENSE_RIGHT_INVERSE_END"

private theorem weak_and_right_inverse {p r : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ⊤) (A : Coefficients) (Q : RawField → RawField) (hKernel : SmoothKernel A Q)
    (R : VectorLp p →L[ℝ] VectorLp r) (G : VectorLp p →L[ℝ] JetLp p)
    (hR : ValueMatch p r Q R) (hG : GradientMatch p Q G) (u : VectorLp p) :
    (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => G u j i x * φ x) μ ∧
      Integrable (fun x : E4 => R u i x * directional φ j x) μ ∧
      (∫ x : E4, G u j i x * φ x ∂μ) = -(∫ x : E4, R u i x * directional φ j x ∂μ)) ∧
    (∀ a : Fin 4, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G u j i x)
      =ᵐ[μ] fun x : E4 => u a x) :=
  ⟨weak_gradient_component hp Q (fun g hs hc => (hKernel g hs hc).1) R G hR hG u,
    right_inverse_component hp A Q hKernel G hG u⟩

theorem original_coulomb_weak_right_inverse_l2 :
    let μ : Measure E4 := volume;
      let S0 := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S0 (Pi.single k (1 : ℝ));
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      let U := fun (g : Fin 4 → E4 → ℝ) (a : Fin 4) (x : E4) =>
        ∫ y : E4, Φ y * g a (x - y) ∂μ;
      let Q := fun (g : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
        ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (U g a) k x;
      let V := Fin 4 → Lp ℝ 2 μ;
      let W := Fin 4 → Lp ℝ 4 μ;
      let J := Fin 4 → Fin 4 → Lp ℝ 2 μ;
      ∀ (R : V →L[ℝ] W) (G : V →L[ℝ] J),
        (∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
          ∀ (hg : ∀ a : Fin 4, MemLp (g a) 2 μ) (i : Fin 4),
            (fun x : E4 => R (fun a => (hg a).toLp (g a)) i x) =ᵐ[μ] Q g i) →
        (∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
          ∀ (hg : ∀ a : Fin 4, MemLp (g a) 2 μ) (j i : Fin 4),
            (fun x : E4 => G (fun a => (hg a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j) →
        ∀ g : V,
          (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            Integrable (fun x : E4 => G g j i x * φ x) μ ∧
            Integrable (fun x : E4 => R g i x * D φ j x) μ ∧
            (∫ x : E4, G g j i x * φ x ∂μ) = -(∫ x : E4, R g i x * D φ j x ∂μ)) ∧
          (∀ a : Fin 4, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G g j i x)
            =ᵐ[μ] fun x : E4 => g a x) := by
  intro μ S0 A Φ D U Q V W J R G hR hG
  have hKernel : SmoothKernel A Q := by
    intro g hg hc
    obtain ⟨_, _, hCore, _⟩ :=
      KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombNewtonPotential.original_flat_coulomb_newton_right_inverse_and_gradient
    exact ⟨(hCore g hg hc).1, (hCore g hg hc).2.1⟩
  exact weak_and_right_inverse (p := 2) (r := 4) (by norm_num) A Q hKernel R G hR hG

run_cmd recordBoundary "ACTUAL_ORIGINAL_L2_WHOLE_WEAK_AND_RIGHT_INVERSE_END"

theorem original_coulomb_weak_right_inverse_l3 :
    let μ : Measure E4 := volume;
      let S0 := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S0 (Pi.single k (1 : ℝ));
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      let U := fun (g : Fin 4 → E4 → ℝ) (a : Fin 4) (x : E4) =>
        ∫ y : E4, Φ y * g a (x - y) ∂μ;
      let Q := fun (g : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
        ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (U g a) k x;
      let V := Fin 4 → Lp ℝ 3 μ;
      let W := Fin 4 → Lp ℝ 12 μ;
      let J := Fin 4 → Fin 4 → Lp ℝ 3 μ;
      ∀ (R : V →L[ℝ] W) (G : V →L[ℝ] J),
        (∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
          ∀ (hg : ∀ a : Fin 4, MemLp (g a) 3 μ) (i : Fin 4),
            (fun x : E4 => R (fun a => (hg a).toLp (g a)) i x) =ᵐ[μ] Q g i) →
        (∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
          ∀ (hg : ∀ a : Fin 4, MemLp (g a) 3 μ) (j i : Fin 4),
            (fun x : E4 => G (fun a => (hg a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j) →
        ∀ g : V,
          (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            Integrable (fun x : E4 => G g j i x * φ x) μ ∧
            Integrable (fun x : E4 => R g i x * D φ j x) μ ∧
            (∫ x : E4, G g j i x * φ x ∂μ) = -(∫ x : E4, R g i x * D φ j x ∂μ)) ∧
          (∀ a : Fin 4, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G g j i x)
            =ᵐ[μ] fun x : E4 => g a x) := by
  intro μ S0 A Φ D U Q V W J R G hR hG
  have hKernel : SmoothKernel A Q := by
    intro g hg hc
    obtain ⟨_, _, hCore, _⟩ :=
      KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombNewtonPotential.original_flat_coulomb_newton_right_inverse_and_gradient
    exact ⟨(hCore g hg hc).1, (hCore g hg hc).2.1⟩
  exact weak_and_right_inverse (p := 3) (r := 12) (by norm_num) A Q hKernel R G hR hG

run_cmd recordBoundary "ACTUAL_ORIGINAL_L3_WHOLE_WEAK_AND_RIGHT_INVERSE_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombWeakRightInverse

set_option linter.ambiguousOpen false
