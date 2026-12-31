import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false


namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B375:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ae7bfd71635f_B375_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B375" then
    IO.FS.withFile "B375_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private abbrev directional (f : E4 → ℝ) (j : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis j)

private theorem directional_smooth {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 4) :
    ContDiff ℝ ∞ (directional φ j) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis j)).contDiff.comp (hφ.fderiv_right (by simp))

private theorem directional_compact {φ : E4 → ℝ} (hφ : HasCompactSupport φ) (j : Fin 4) :
    HasCompactSupport (directional φ j) :=
  HasCompactSupport.fderiv_apply ℝ hφ (basis j)

section Pairing

variable (p p' : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ p')] [ENNReal.HolderConjugate p p']

private def testFunctional (φ : E4 → ℝ) (hφ : MemLp φ p' EVolume) : ScalarLp p →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing EVolume p p').flip (hφ.toLp φ)

private theorem testFunctional_apply {φ : E4 → ℝ} (hφ : MemLp φ p' EVolume) (u : ScalarLp p) :
    testFunctional p p' φ hφ u = ∫ x : E4, u x * φ x ∂EVolume := by
  rw [testFunctional, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  change hφ.toLp φ x = φ x at hx
  rw [ContinuousLinearMap.mul_apply', hx]

omit [Fact (1 ≤ p)] [Fact (1 ≤ p')] in
private theorem test_product_integrable {φ : E4 → ℝ} (hφ : MemLp φ p' EVolume) (u : ScalarLp p) :
    Integrable (fun x : E4 => u x * φ x) EVolume :=
  memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (Lp.memLp u) hφ)

end Pairing

run_cmd recordBoundary "ACTUAL_HOLDER_TEST_PAIRINGS_END"

private structure WeakTest where
  component : Fin 4
  direction : Fin 4
  fn : E4 → ℝ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn

private theorem WeakTest.memLp (t : WeakTest) (s : ENNReal) : MemLp t.fn s EVolume :=
  t.smooth.continuous.memLp_of_hasCompactSupport t.compact

private theorem WeakTest.directional_memLp (t : WeakTest) (s : ENNReal) :
    MemLp (directional t.fn t.direction) s EVolume :=
  (directional_smooth t.smooth t.direction).continuous.memLp_of_hasCompactSupport
    (directional_compact t.compact t.direction)

section AmbientGraph

variable (p p' r r' : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
  [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r']

private def sectionReadout (i : Fin 4) : Ambient p r →L[ℝ] ScalarLp r :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (WithLp.fstL 1 ℝ (VectorLp r) (JetLp p))

private def jetReadout (j i : Fin 4) : Ambient p r →L[ℝ] ScalarLp p :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    ((ContinuousLinearMap.proj (R := ℝ) j).comp (WithLp.sndL 1 ℝ (VectorLp r) (JetLp p)))

private def testResidual (t : WeakTest) : Ambient p r →L[ℝ] ℝ :=
  (testFunctional p p' t.fn (t.memLp p')).comp (jetReadout p r t.direction t.component) +
  (testFunctional r r' (directional t.fn t.direction) (t.directional_memLp r')).comp
    (sectionReadout p r t.component)

private theorem testResidual_apply (t : WeakTest) (z : Ambient p r) :
    testResidual p p' r r' t z =
      (∫ x : E4, (WithLp.ofLp z).2 t.direction t.component x * t.fn x ∂EVolume) +
      (∫ x : E4, (WithLp.ofLp z).1 t.component x * directional t.fn t.direction x ∂EVolume) := by
  change testFunctional p p' t.fn (t.memLp p')
      ((WithLp.ofLp z).2 t.direction t.component) +
    testFunctional r r' (directional t.fn t.direction) (t.directional_memLp r')
      ((WithLp.ofLp z).1 t.component) = _
  rw [testFunctional_apply, testFunctional_apply]

end AmbientGraph

run_cmd recordBoundary "ACTUAL_ORIGINAL_WITHLP_PROJECTED_TEST_RESIDUAL_END"

def originalFourCoordinateWeakSobolevGraph :
  let μ : Measure E4 := volume;
    ∀ (p p' r r' : ENNReal)
      [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
      [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'],
      let V := Fin 4 → Lp ℝ r μ;
      let J := Fin 4 → Fin 4 → Lp ℝ p μ;
      let E := WithLp 1 (V × J);
      Submodule ℝ E := by
  intro μ p p' r r' hp hp' hr hr' hpp hrr V J E
  exact ⨅ t : WeakTest, (testResidual p p' r r' t).ker

theorem originalFourCoordinateWeakSobolevGraph_value :
  let μ : Measure E4 := volume;
    ∀ (p p' r r' : ENNReal)
      [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
      [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'],
      let V := Fin 4 → Lp ℝ r μ;
      let J := Fin 4 → Fin 4 → Lp ℝ p μ;
      let E := WithLp 1 (V × J);
      let X := originalFourCoordinateWeakSobolevGraph p p' r r';
      let D := fun (φ : E4 → ℝ) (j : Fin 4) (x : E4) => fderiv ℝ φ x (basis j);
      ∀ z : E, z ∈ X ↔
        ∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => (WithLp.ofLp z).2 j i x * φ x) μ ∧
          Integrable (fun x : E4 => (WithLp.ofLp z).1 i x * D φ j x) μ ∧
          (∫ x : E4, (WithLp.ofLp z).2 j i x * φ x ∂μ) =
            -(∫ x : E4, (WithLp.ofLp z).1 i x * D φ j x ∂μ) := by
  intro μ p p' r r' hp hp' hr hr' hpp hrr V J E X D z
  change z ∈ (⨅ t : WeakTest, (testResidual p p' r r' t).ker) ↔ _
  rw [Submodule.mem_iInf]
  constructor
  · intro hAll i j φ hSmooth hCompact
    let t : WeakTest := ⟨i, j, φ, hSmooth, hCompact⟩
    have hZero : testResidual p p' r r' t z = 0 := hAll t
    rw [testResidual_apply] at hZero
    refine ⟨test_product_integrable p p' (t.memLp p') ((WithLp.ofLp z).2 j i),
      test_product_integrable r r' (t.directional_memLp r') ((WithLp.ofLp z).1 i), ?_⟩
    exact eq_neg_of_add_eq_zero_left hZero
  · intro hAll t
    change testResidual p p' r r' t z = 0
    rw [testResidual_apply]
    have h := (hAll t.component t.direction t.fn t.smooth t.compact).2.2
    change (∫ x : E4, (WithLp.ofLp z).2 t.direction t.component x * t.fn x ∂EVolume) =
      -(∫ x : E4, (WithLp.ofLp z).1 t.component x * directional t.fn t.direction x ∂EVolume) at h
    rw [h, neg_add_cancel]

run_cmd recordBoundary "ACTUAL_WEAK_GRAPH_DATA_AND_LITERAL_ALL_POINT_MEMBERSHIP_END"

theorem originalFourCoordinateWeakSobolevGraph_closed_complete_unique :
  let μ : Measure E4 := volume;
    ∀ (p p' r r' : ENNReal)
      [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
      [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'],
      let V := Fin 4 → Lp ℝ r μ;
      let J := Fin 4 → Fin 4 → Lp ℝ p μ;
      let E := WithLp 1 (V × J);
      let X := originalFourCoordinateWeakSobolevGraph p p' r r';
      IsClosed (X : Set E) ∧ CompleteSpace X ∧
      (∀ x : X, ‖x‖ = ‖(WithLp.ofLp x.1).1‖ + ‖(WithLp.ofLp x.1).2‖) ∧
      (∀ x y : X, (WithLp.ofLp x.1).1 = (WithLp.ofLp y.1).1 →
        (WithLp.ofLp x.1).2 = (WithLp.ofLp y.1).2) := by
  intro μ p p' r r' hp hp' hr hr' hpp hrr V J E X
  have hClosed : IsClosed (X : Set E) := by
    change IsClosed ((↑(⨅ t : WeakTest, (testResidual p p' r r' t).ker)) : Set E)
    rw [Submodule.coe_iInf]
    exact isClosed_iInter (fun t => (testResidual p p' r r' t).isClosed_ker)
  refine ⟨hClosed, hClosed.isComplete.completeSpace_coe, ?_, ?_⟩
  · intro x
    change ‖x.val‖ = ‖(WithLp.ofLp x.val).1‖ + ‖(WithLp.ofLp x.val).2‖
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one, WithLp.ofLp_fst, WithLp.ofLp_snd] using
      (WithLp.prod_norm_eq_add (p := (1 : ENNReal)) (by simp) x.val)
  · intro x y hSame
    funext j i
    let u : ScalarLp p := (WithLp.ofLp x.val).2 j i
    let v : ScalarLp p := (WithLp.ofLp y.val).2 j i
    let d : ScalarLp p := u - v
    have hSub : (fun z : E4 => d z) =ᵐ[μ] fun z : E4 => u z - v z :=
      Lp.coeFn_sub u v
    have hLocal : LocallyIntegrable (fun z : E4 => d z) μ :=
      (Lp.memLp d).locallyIntegrable (Fact.out : 1 ≤ p)
    have hX := (originalFourCoordinateWeakSobolevGraph_value p p' r r' x.val).mp x.property
    have hY := (originalFourCoordinateWeakSobolevGraph_value p p' r r' y.val).mp y.property
    have hZero : ∀ᵐ z : E4 ∂μ, d z = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal
      intro φ hSmooth hCompact
      obtain ⟨hU, _, hx⟩ := hX i j φ hSmooth hCompact
      obtain ⟨hV, _, hy⟩ := hY i j φ hSmooth hCompact
      have hEquals : (∫ z : E4, u z * φ z ∂μ) = ∫ z : E4, v z * φ z ∂μ := by
        rw [hSame] at hx
        exact hx.trans hy.symm
      calc
        _ = ∫ z : E4, (u z * φ z - v z * φ z) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hSub] with z hz
          change φ z * d z = _
          rw [hz]
          ring
        _ = (∫ z : E4, u z * φ z ∂μ) - (∫ z : E4, v z * φ z ∂μ) :=
          integral_sub hU hV
        _ = 0 := sub_eq_zero.mpr hEquals
    change u = v
    apply Lp.ext
    filter_upwards [hSub, hZero] with z hDiff hz
    exact sub_eq_zero.mp (hDiff.symm.trans hz)

run_cmd recordBoundary "ACTUAL_CLOSED_COMPLETE_SUM_NORM_AND_UNIQUE_DERIVATIVE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph

set_option linter.ambiguousOpen false
