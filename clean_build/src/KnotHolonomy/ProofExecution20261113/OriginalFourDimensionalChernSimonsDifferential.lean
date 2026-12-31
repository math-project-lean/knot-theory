import KnotHolonomy.ProofExecution20261113.OriginalFirstLineCurvatureIsTheCurlOfItsDiskConnection
import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity

noncomputable section
open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B786:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f5979819619c_B786_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B786" then
    IO.FS.withFile "B786_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ

private theorem smoothAtOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) : ContDiffAt ℝ ∞ f x :=
  (hf x hx).contDiffAt (ho.mem_nhds hx)

private theorem diffAtOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) : DifferentiableAt ℝ f x :=
  (smoothAtOn ho hf hx).differentiableAt (by simp)

private theorem directionalCommute {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} (ho : IsOpen O) {f : X → KMat} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) (v w : X) :
    fderiv ℝ (fun t => fderiv ℝ f t w) x v =
      fderiv ℝ (fun t => fderiv ℝ f t v) x w := by
  have h (z : X) :
      fderiv ℝ (fun t => fderiv ℝ f t z) x =
        (ContinuousLinearMap.apply ℝ KMat z).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ KMat z).hasFDerivAt.comp x
      (diffAtOn ho (hf.fderiv_of_isOpen ho (by simp)) hx).hasFDerivAt).fderiv
  rw [h w, h v]
  exact (smoothAtOn ho hf hx).isSymmSndFDerivAt (by simp) v w

private def matrixMul : KMat →L[ℝ] KMat →L[ℝ] KMat :=
  (LinearMap.mk₂ ℝ (fun A B : KMat => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private theorem mulDirectional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → KMat} {x v : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x :=
  congrArg (fun L : X →L[ℝ] KMat => L v)
    (matrixMul.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv

private theorem smoothMatrixProduct {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} {f g : X → KMat} (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) O := by
  have hb : IsBoundedBilinearMap ℝ (fun x : KMat × KMat => x.1 * x.2) :=
    matrixMul.isBoundedBilinearMap
  exact hb.contDiff.comp_contDiffOn (hf.prodMk hg)

private theorem smoothDirectional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} (ho : IsOpen O) {f : X → KMat} (hf : ContDiffOn ℝ ∞ f O)
    (v : X) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y v) O :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

private def bracket (P Q : KMat) : KMat := P * Q - Q * P

private def skew (D : Fin 4 → Fin 4 → KMat) (i j : Fin 4) : KMat := D i j - D j i

private def alternating (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) : ℂ :=
  f 0 1 2 3 - f 1 0 2 3 + f 2 0 1 3 - f 3 0 1 2

private def wedgeTrace (F G : Fin 4 → Fin 4 → KMat) : ℂ :=
  Matrix.trace (F 0 1 * G 2 3) - Matrix.trace (F 0 2 * G 1 3) + Matrix.trace (F 0 3 * G 1 2)

private def firstContribution (D : Fin 4 → Fin 4 → KMat) (l i j k : Fin 4) : ℂ :=
  Matrix.trace (D l i * skew D j k + D l j * skew D k i + D l k * skew D i j)

private def secondContribution (A : Fin 4 → KMat) (H : Fin 4 → Fin 4 → Fin 4 → KMat)
    (l i j k : Fin 4) : ℂ :=
  Matrix.trace (A i * (H l j k - H l k j) + A j * (H l k i - H l i k) +
    A k * (H l i j - H l j i))

private def cubicContribution (A : Fin 4 → KMat) (D : Fin 4 → Fin 4 → KMat)
    (l i j k : Fin 4) : ℂ :=
  Matrix.trace (D l i * bracket (A j) (A k) + A i * bracket (D l j) (A k) +
    A i * bracket (A j) (D l k))

private theorem tripleTraceCycle (P Q R : KMat) :
    Matrix.trace (P * Q * R) = Matrix.trace (Q * R * P) := by
  rw [mul_assoc, Matrix.trace_mul_comm P]

private theorem sixCubicTrace (P Q R : KMat) :
    Matrix.trace (P * Q * R + Q * R * P + R * P * Q - P * R * Q - R * Q * P - Q * P * R) =
      3 * Matrix.trace (P * bracket Q R) := by
  simp only [Matrix.trace_add, Matrix.trace_sub, bracket, mul_sub, ← mul_assoc]
  rw [← tripleTraceCycle P Q R, tripleTraceCycle R P Q,
    ← tripleTraceCycle P R Q, tripleTraceCycle Q P R]
  ring

private theorem firstAlternating (D : Fin 4 → Fin 4 → KMat) :
    alternating (firstContribution D) = 2 * wedgeTrace (skew D) (skew D) := by
  simp only [alternating, firstContribution, wedgeTrace, skew, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_two]
  ring

private theorem secondAlternating (A : Fin 4 → KMat) (H : Fin 4 → Fin 4 → Fin 4 → KMat)
    (h : ∀ i j k, H i j k = H j i k) : alternating (secondContribution A H) = 0 := by
  simp only [alternating, secondContribution, h 1 0, h 2 0, h 3 0, h 2 1, h 3 1, h 3 2,
    Matrix.trace_add, Matrix.trace_sub, mul_sub]
  ring

private theorem cubicAlternating (A : Fin 4 → KMat) (D : Fin 4 → Fin 4 → KMat) :
    alternating (cubicContribution A D) =
      wedgeTrace (skew D) (fun i j => bracket (A i) (A j)) +
        wedgeTrace (fun i j => bracket (A i) (A j)) (skew D) := by
  simp only [alternating, cubicContribution, wedgeTrace, bracket, skew, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_two]
  ring

private theorem quarticAlternating (A : Fin 4 → KMat) :
    wedgeTrace (fun i j => bracket (A i) (A j)) (fun i j => bracket (A i) (A j)) = 0 := by
  simp only [wedgeTrace, bracket, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Fin.sum_univ_two]
  ring

private theorem wedgeSplit (D C : Fin 4 → Fin 4 → KMat) :
    wedgeTrace (fun i j => D i j + C i j) (fun i j => D i j + C i j) =
      wedgeTrace D D + (wedgeTrace D C + wedgeTrace C D) + wedgeTrace C C := by
  simp only [wedgeTrace, mul_add, add_mul, Matrix.trace_add]
  ring

run_cmd recordBoundary "TRACE_CYCLICITY_AND_ALTERNATING_POLYNOMIALS"


private def coreMatrix (P Q R U V W : KMat) : KMat :=
  P * U + Q * V + R * W + (2 : ℂ) • (P * bracket Q R)

private def matrixTraceCLM : KMat →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap

private theorem traceDirectional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → KMat} {x v : X} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => Matrix.trace (f y)) x v = Matrix.trace (fderiv ℝ f x v) :=
  congrArg (fun L : X →L[ℝ] ℂ => L v)
    (matrixTraceCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem smoothBracket {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} {f g : X → KMat} (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun y => bracket (f y) (g y)) O :=
  (smoothMatrixProduct hf hg).sub (smoothMatrixProduct hg hf)

run_cmd recordBoundary "REAL_MATRIX_CALCULUS_AND_TRACE_DIRECTION"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_chern_simons_differential_is_the_curvature_square :
let E4 := EuclideanSpace ℝ (Fin 4);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
∀ (O : Set E4) (A : Fin 4 → E4 → K),
  IsOpen O →
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O) →
  let da := fun (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
  let F := fun (i j : Fin 4) (x : E4) => da i j x + A i x * A j x - A j x * A i x;
  let cubic := fun (i j k : Fin 4) (x : E4) =>
    A i x * A j x * A k x + A j x * A k x * A i x + A k x * A i x * A j x -
      A i x * A k x * A j x - A k x * A j x * A i x - A j x * A i x * A k x;
  let CS := fun (i j k : Fin 4) (x : E4) => Matrix.trace
    (A i x * da j k x + A j x * da k i x + A k x * da i j x + (2 / 3 : ℂ) • cubic i j k x);
  let dCS := fun x : E4 =>
    dc 0 (CS 1 2 3) x - dc 1 (CS 0 2 3) x + dc 2 (CS 0 1 3) x - dc 3 (CS 0 1 2) x;
  let wedge := fun x : E4 => (2 : ℂ) * Matrix.trace
    (F 0 1 x * F 2 3 x - F 0 2 x * F 1 3 x + F 0 3 x * F 1 2 x);
  (∀ (i j k : Fin 4), ContDiffOn ℝ ∞ (CS i j k) O) ∧
  ∀ x ∈ O, dCS x = wedge x := by
  intro E4 K b d dc O A hOpen hA da F cubic CS dCS wedge
  have hCS (i j k : Fin 4) : CS i j k = fun y =>
      Matrix.trace (coreMatrix (A i y) (A j y) (A k y) (da j k y) (da k i y) (da i j y)) := by
    funext y
    have hCubic : Matrix.trace (cubic i j k y) = 3 * Matrix.trace (A i y * bracket (A j y) (A k y)) :=
      sixCubicTrace (A i y) (A j y) (A k y)
    simp only [CS, coreMatrix, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [hCubic]
    ring
  have hDaSmooth (i j : Fin 4) : ContDiffOn ℝ ∞ (da i j) O :=
    (smoothDirectional hOpen (hA j) (b i)).sub (smoothDirectional hOpen (hA i) (b j))
  have hCoreSmooth (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun y =>
      coreMatrix (A i y) (A j y) (A k y) (da j k y) (da k i y) (da i j y)) O :=
    (((smoothMatrixProduct (hA i) (hDaSmooth j k)).add
      (smoothMatrixProduct (hA j) (hDaSmooth k i))).add
      (smoothMatrixProduct (hA k) (hDaSmooth i j))).add
      ((smoothMatrixProduct (hA i) (smoothBracket (hA j) (hA k))).const_smul (2 : ℂ))
  refine ⟨fun i j k => ?_, ?_⟩
  · rw [hCS]
    exact matrixTraceCLM.contDiff.comp_contDiffOn (hCoreSmooth i j k)
  intro x hx
  let a : Fin 4 → K := fun i => A i x
  let D : Fin 4 → Fin 4 → K := fun l i => d l (A i) x
  let H : Fin 4 → Fin 4 → Fin 4 → K := fun l i j => d l (d i (A j)) x
  have hMixed (l i j : Fin 4) : H l i j = H i l j :=
    directionalCommute hOpen (hA j) hx (b l) (b i)
  have hadd (l : Fin 4) {f g : E4 → K}
      (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
      d l (fun y => f y + g y) x = d l f x + d l g x :=
    congrArg (fun L : E4 →L[ℝ] K => L (b l))
      (fderiv_add (diffAtOn hOpen hf hx) (diffAtOn hOpen hg hx))
  have hsub (l : Fin 4) {f g : E4 → K}
      (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
      d l (fun y => f y - g y) x = d l f x - d l g x :=
    congrArg (fun L : E4 →L[ℝ] K => L (b l))
      (fderiv_sub (diffAtOn hOpen hf hx) (diffAtOn hOpen hg hx))
  have hmul (l : Fin 4) {f g : E4 → K}
      (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
      d l (fun y => f y * g y) x = f x * d l g x + d l f x * g x :=
    mulDirectional (diffAtOn hOpen hf hx) (diffAtOn hOpen hg hx)
  have hsmul (l : Fin 4) {f : E4 → K} (hf : ContDiffOn ℝ ∞ f O) (c : ℂ) :
      d l (fun y => c • f y) x = c • d l f x :=
    congrArg (fun L : E4 →L[ℝ] K => L (b l))
      (fderiv_const_smul (diffAtOn hOpen hf hx) c)
  have hDa (l i j : Fin 4) : d l (da i j) x = H l i j - H l j i :=
    hsub l (smoothDirectional hOpen (hA j) (b i)) (smoothDirectional hOpen (hA i) (b j))
  have hBracketDer (l i j : Fin 4) :
      d l (fun y => bracket (A i y) (A j y)) x =
        bracket (D l i) (a j) + bracket (a i) (D l j) := by
    dsimp only [bracket, a, D]
    rw [hsub l (smoothMatrixProduct (hA i) (hA j)) (smoothMatrixProduct (hA j) (hA i)),
      hmul l (hA i) (hA j), hmul l (hA j) (hA i)]
    abel
  run_tac do liftM (recordBoundary "ACTUAL_DIRECTIONAL_DERIVATIVES_AND_MIXED_SYMMETRY")
  have hDerivative (l i j k : Fin 4) :
      dc l (CS i j k) x = firstContribution D l i j k + secondContribution a H l i j k +
        2 * cubicContribution a D l i j k := by
    let f₁ := fun y => A i y * da j k y
    let f₂ := fun y => A j y * da k i y
    let f₃ := fun y => A k y * da i j y
    let f₄ := fun y => A i y * bracket (A j y) (A k y)
    have h₁ : ContDiffOn ℝ ∞ f₁ O := smoothMatrixProduct (hA i) (hDaSmooth j k)
    have h₂ : ContDiffOn ℝ ∞ f₂ O := smoothMatrixProduct (hA j) (hDaSmooth k i)
    have h₃ : ContDiffOn ℝ ∞ f₃ O := smoothMatrixProduct (hA k) (hDaSmooth i j)
    have h₄ : ContDiffOn ℝ ∞ f₄ O := smoothMatrixProduct (hA i) (smoothBracket (hA j) (hA k))
    have hCore : d l (fun y => f₁ y + f₂ y + f₃ y + (2 : ℂ) • f₄ y) x =
        d l f₁ x + d l f₂ x + d l f₃ x + (2 : ℂ) • d l f₄ x := by
      rw [hadd l ((h₁.add h₂).add h₃) (h₄.const_smul (2 : ℂ)),
        hadd l (h₁.add h₂) h₃, hadd l h₁ h₂, hsmul l h₄]
    have hF₁ : d l f₁ x = a i * (H l j k - H l k j) + D l i * skew D j k := by
      calc
        _ = A i x * d l (da j k) x + d l (A i) x * da j k x := hmul l (hA i) (hDaSmooth j k)
        _ = _ := by rw [hDa]; rfl
    have hF₂ : d l f₂ x = a j * (H l k i - H l i k) + D l j * skew D k i := by
      calc
        _ = A j x * d l (da k i) x + d l (A j) x * da k i x := hmul l (hA j) (hDaSmooth k i)
        _ = _ := by rw [hDa]; rfl
    have hF₃ : d l f₃ x = a k * (H l i j - H l j i) + D l k * skew D i j := by
      calc
        _ = A k x * d l (da i j) x + d l (A k) x * da i j x := hmul l (hA k) (hDaSmooth i j)
        _ = _ := by rw [hDa]; rfl
    have hF₄ : d l f₄ x = D l i * bracket (a j) (a k) + a i * bracket (D l j) (a k) +
        a i * bracket (a j) (D l k) := by
      calc
        _ = a i * d l (fun y => bracket (A j y) (A k y)) x + D l i * bracket (a j) (a k) :=
          hmul l (hA i) (smoothBracket (hA j) (hA k))
        _ = _ := by rw [hBracketDer, mul_add]; abel
    have hCoreSum : ContDiffOn ℝ ∞ (fun y => f₁ y + f₂ y + f₃ y + (2 : ℂ) • f₄ y) O :=
      hCoreSmooth i j k
    have hTraceDer : dc l (fun y => Matrix.trace (f₁ y + f₂ y + f₃ y + (2 : ℂ) • f₄ y)) x =
        Matrix.trace (d l (fun y => f₁ y + f₂ y + f₃ y + (2 : ℂ) • f₄ y) x) :=
      traceDirectional (v := b l) (diffAtOn hOpen hCoreSum hx)
    rw [hCS]
    change dc l (fun y => Matrix.trace (f₁ y + f₂ y + f₃ y + (2 : ℂ) • f₄ y)) x = _
    rw [hTraceDer, hCore, hF₁, hF₂, hF₃, hF₄]
    have hTraceAdd (L R : K) : Matrix.trace (L + R) = Matrix.trace L + Matrix.trace R :=
      Matrix.trace_add L R
    have hTraceSmul (c : ℂ) (L : K) : Matrix.trace (c • L) = c * Matrix.trace L :=
      (Matrix.trace_smul c L).trans (smul_eq_mul c _)
    simp only [firstContribution, secondContribution, cubicContribution, hTraceAdd, hTraceSmul]
    ring
  run_tac do liftM (recordBoundary "ACTUAL_DIFFERENTIATED_CHERN_SIMONS_COEFFICIENT")
  let C : Fin 4 → Fin 4 → K := fun i j => bracket (a i) (a j)
  have hF (i j : Fin 4) : F i j x = skew D i j + C i j := by
    dsimp only [F, C, da, skew, bracket, a, D]
    abel
  have hLeft : dCS x = alternating (firstContribution D) + alternating (secondContribution a H) +
      2 * alternating (cubicContribution a D) := by
    dsimp only [dCS, alternating]
    rw [hDerivative 0 1 2 3, hDerivative 1 0 2 3, hDerivative 2 0 1 3, hDerivative 3 0 1 2]
    ring
  have hRight : wedge x = 2 * wedgeTrace (fun i j => skew D i j + C i j)
      (fun i j => skew D i j + C i j) := by
    simp only [wedge, wedgeTrace, hF, Matrix.trace_add, Matrix.trace_sub]
  rw [hLeft, hRight, firstAlternating, secondAlternating a H hMixed, cubicAlternating, wedgeSplit]
  have hFourth : wedgeTrace C C = 0 := quarticAlternating a
  rw [hFourth]
  change 2 * wedgeTrace (skew D) (skew D) + 0 +
    2 * (wedgeTrace (skew D) C + wedgeTrace C (skew D)) = _
  ring



run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential
