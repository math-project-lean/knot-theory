import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateMollifierWeakDerivative
import KnotHolonomy.ProofExecution20261113.FourCoordinateRealL6MollifierApproximation

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateActualRealMollifierWeakGradient

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal Pointwise BigOperators
  BoundedContinuousFunction InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B493:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_938c2535c220_B493_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B493" then
    IO.FS.withFile "B493_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ : Measure E4 := volume
private abbrev C4 := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev scalarMollify (k : E4 → ℝ) (ε : ℝ) (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ z : E4, k z • f (x - ε • z) ∂μ
private abbrev complexMollify (k : E4 → ℝ) (ε : ℝ) (f : E4 → C4) (x : E4) : C4 :=
  ∫ z : E4, k z • f (x - ε • z) ∂μ

private def testVector : C4 := EuclideanSpace.single ((0, 0) : Fin 2 × Fin 2) (1 : ℂ)

private theorem testVector_norm : ‖testVector‖ = 1 := by simp [testVector]

private def embedReal : ℝ →ₗᵢ[ℝ] C4 where
  toLinearMap :=
    { toFun := fun t => t • testVector
      map_add' := fun x y => add_smul x y testVector
      map_smul' := fun r t => mul_smul r t testVector }
  norm_map' := fun t => by simp [norm_smul, testVector_norm]

private def complexProbe : C4 →L[ℝ] ℂ := (innerSL ℂ testVector).restrictScalars ℝ

private theorem inner_embedReal (r : ℝ) (v : C4) :
    inner ℂ (embedReal r) v = (r : ℂ) * complexProbe v := by
  change inner ℂ (r • testVector) v = (r : ℂ) * inner ℂ testVector v
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left]
  rfl

private theorem integrate_complex_of_parts (f : E4 → ℂ)
    (hr : Integrable (fun x => (f x).re) μ) (hi : Integrable (fun x => (f x).im) μ) :
    Integrable f μ := by
  have hReal : Integrable (fun x => ((f x).re : ℂ)) μ :=
    Complex.ofRealLI.toContinuousLinearMap.integrable_comp hr
  have hImag : Integrable (fun x => ((f x).im : ℂ)) μ :=
    Complex.ofRealLI.toContinuousLinearMap.integrable_comp hi
  apply (hReal.add (hImag.mul_const Complex.I)).congr
  exact Eventually.of_forall fun x => by
    apply Complex.ext <;> simp

private theorem compact_supported_l2 (K : Set E4) (hK : IsCompact K) (u : E4 → ℝ)
    (hu : MemLp u 6 μ) (hs : support u ⊆ K) : MemLp u 2 μ :=
  hu.mono_exponent_of_measure_support_ne_top (s := K)
    (fun x hx => notMem_support.mp (fun h => hx (hs h))) hK.measure_lt_top.ne (by norm_num)

private theorem real_directional_mollification (k : E4 → ℝ)
    (hk : ContDiff ℝ ∞ k) (hkCompact : HasCompactSupport k) (u g : E4 → ℝ) (i : Fin 4)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hWD : ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => g x * φ x) μ ∧
      Integrable (fun x => u x * fderiv ℝ φ x (basis i)) μ ∧
      (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x (basis i) ∂μ))
    (ε : ℝ) (hε : 0 < ε) (hs : ContDiff ℝ ∞ (scalarMollify k ε u)) :
    ∀ x, fderiv ℝ (scalarMollify k ε u) x (basis i) = scalarMollify k ε g x := by
  let U := embedReal ∘ u
  let G := embedReal ∘ g
  have hU : MemLp U 2 μ := embedReal.toContinuousLinearMap.comp_memLp' hu
  have hG : MemLp G 2 μ := embedReal.toContinuousLinearMap.comp_memLp' hg
  have hWeak : ∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => inner ℂ (G x) (φ x)) μ ∧
      Integrable (fun x => inner ℂ (U x) (fderiv ℝ φ x (basis i))) μ ∧
      (∫ x, inner ℂ (G x) (φ x) ∂μ) = -(∫ x, inner ℂ (U x) (fderiv ℝ φ x (basis i)) ∂μ) := by
    intro φ hφ hφc
    let Lr := Complex.reCLM.comp complexProbe
    let Li := Complex.imCLM.comp complexProbe
    let φr := Lr ∘ φ
    let φi := Li ∘ φ
    obtain ⟨hgr, hur, hIdr⟩ := hWD φr (Lr.contDiff.comp hφ) (hφc.comp_left Lr.map_zero)
    obtain ⟨hgi, hui, hIdi⟩ := hWD φi (Li.contDiff.comp hφ) (hφc.comp_left Li.map_zero)
    have hD (L : C4 →L[ℝ] ℝ) (x : E4) :
        fderiv ℝ (L ∘ φ) x (basis i) = L (fderiv ℝ φ x (basis i)) := by
      have h := (L.hasFDerivAt.comp x ((hφ.differentiable (by simp)) x).hasFDerivAt).fderiv
      exact congrArg (fun T : E4 →L[ℝ] ℝ => T (basis i)) h
    let a := fun x => inner ℂ (G x) (φ x)
    let b := fun x => inner ℂ (U x) (fderiv ℝ φ x (basis i))
    have haR (x : E4) : (a x).re = g x * φr x := by
      change (inner ℂ (embedReal (g x)) (φ x)).re = _
      rw [inner_embedReal]
      simp [φr, Lr, Complex.mul_re]
    have haI (x : E4) : (a x).im = g x * φi x := by
      change (inner ℂ (embedReal (g x)) (φ x)).im = _
      rw [inner_embedReal]
      simp [φi, Li, Complex.mul_im]
    have hbR (x : E4) : (b x).re = u x * fderiv ℝ φr x (basis i) := by
      change (inner ℂ (embedReal (u x)) (fderiv ℝ φ x (basis i))).re = _
      rw [inner_embedReal, hD Lr x]
      simp [Lr, Complex.mul_re]
    have hbI (x : E4) : (b x).im = u x * fderiv ℝ φi x (basis i) := by
      change (inner ℂ (embedReal (u x)) (fderiv ℝ φ x (basis i))).im = _
      rw [inner_embedReal, hD Li x]
      simp [Li, Complex.mul_im]
    have ha := integrate_complex_of_parts a
      (hgr.congr (Eventually.of_forall (fun x => (haR x).symm)))
      (hgi.congr (Eventually.of_forall (fun x => (haI x).symm)))
    have hb := integrate_complex_of_parts b
      (hur.congr (Eventually.of_forall (fun x => (hbR x).symm)))
      (hui.congr (Eventually.of_forall (fun x => (hbI x).symm)))
    refine ⟨ha, hb, ?_⟩
    change (∫ x, a x ∂μ) = -(∫ x, b x ∂μ)
    apply Complex.ext
    · change RCLike.re (∫ x, a x ∂μ) = -RCLike.re (∫ x, b x ∂μ)
      rw [← integral_re ha, ← integral_re hb]
      change (∫ x, (a x).re ∂μ) = -(∫ x, (b x).re ∂μ)
      simpa only [haR, hbR] using hIdr
    · change RCLike.im (∫ x, a x ∂μ) = -RCLike.im (∫ x, b x ∂μ)
      rw [← integral_im ha, ← integral_im hb]
      change (∫ x, (a x).im ∂μ) = -(∫ x, (b x).im ∂μ)
      simpa only [haI, hbI] using hIdi
  have hM (v : E4 → ℝ) : complexMollify k ε (embedReal ∘ v) = embedReal ∘ scalarMollify k ε v := by
    funext x
    simpa only [complexMollify, scalarMollify, Function.comp_def, map_smul] using
      embedReal.integral_comp_comm (μ := μ) (fun z : E4 => k z • v (x - ε • z))
  intro x
  have hAct := S4FourCoordinateMollifierWeakDerivative.four_coordinate_mollification_commutes_with_weak_derivative
    k hk hkCompact U G i hU hG hWeak ε hε x
  change fderiv ℝ (complexMollify k ε (embedReal ∘ u)) x (basis i) =
    complexMollify k ε (embedReal ∘ g) x at hAct
  rw [hM u, hM g] at hAct
  have hD := (embedReal.toContinuousLinearMap.hasFDerivAt.comp x
    ((hs.differentiable (by simp)) x).hasFDerivAt).fderiv
  apply embedReal.injective
  calc
    _ = fderiv ℝ (embedReal ∘ scalarMollify k ε u) x (basis i) :=
      (congrArg (fun T : E4 →L[ℝ] C4 => T (basis i)) hD).symm
    _ = _ := hAct


run_cmd recordBoundary "ORIGINAL_REAL_EMBEDDING_AND_SIGNED_WEAK_TEST_TRANSFER_READY"

theorem original_actual_real_mollification_commutes_with_all_weak_gradient_coordinates :
  let μ : Measure E4 := volume;
  let WD := fun (i : Fin 4) (u v : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => v x * φ x) μ ∧
      Integrable (fun x : E4 => u x * fderiv ℝ φ x (basis i)) μ ∧
      (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * fderiv ℝ φ x (basis i) ∂μ);
  ∀ (k : E4 → ℝ), ContDiff ℝ ∞ k → tsupport k ⊆ Metric.closedBall (0 : E4) 1 →
    (∀ z : E4, 0 ≤ k z) → (∫ z : E4, k z ∂μ) = 1 →
  ∀ (K : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
    IsCompact K → MemLp u 6 μ → Function.support u ⊆ K →
    (∀ i, MemLp (g i) 6 μ ∧ Function.support (g i) ⊆ K ∧ WD i u (g i)) →
    let m := fun (ε : ℝ) (a : E4 → ℝ) (x : E4) =>
      ∫ z : E4, k z • a (x - ε • z) ∂μ;
    ∀ ε : ℝ, 0 < ε →
      ContDiff ℝ ∞ (m ε u) ∧ (∀ i, ContDiff ℝ ∞ (m ε (g i))) ∧
      ∀ (x : E4) (i : Fin 4), fderiv ℝ (m ε u) x (basis i) = m ε (g i) x := by
  intro μ WD k hk hkBall hkNonneg hkMass K u g hK hu huK hg m ε hε
  have hkCompact : HasCompactSupport k :=
    (isCompact_closedBall (0 : E4) 1).of_isClosed_subset isClosed_closure hkBall
  have hApprox :=
    FourCoordinateRealL6MollifierApproximation.original_compact_four_coordinate_l6_mollifier
      k hk hkBall hkNonneg hkMass
  have hUSmooth : ContDiff ℝ ∞ (m ε u) := ((hApprox K u hK huK hu).1 ε hε).1
  have hGSmooth (i : Fin 4) : ContDiff ℝ ∞ (m ε (g i)) :=
    ((hApprox K (g i) hK (hg i).2.1 (hg i).1).1 ε hε).1
  have hu₂ : MemLp u 2 μ := compact_supported_l2 K hK u hu huK
  refine ⟨hUSmooth, hGSmooth, ?_⟩
  intro x i
  exact real_directional_mollification k hk hkCompact u (g i) i hu₂
    (compact_supported_l2 K hK (g i) (hg i).1 (hg i).2.1)
    (hg i).2.2 ε hε hUSmooth x

run_cmd recordBoundary "SAME_ACTUAL_REAL_MOLLIFIER_AND_ALL_CLASSICAL_GRADIENT_COORDINATES_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateActualRealMollifierWeakGradient
