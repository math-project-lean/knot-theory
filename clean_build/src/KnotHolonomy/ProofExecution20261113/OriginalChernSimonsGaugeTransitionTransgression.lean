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

namespace KnotHolonomy.ProofExecution20261113.OriginalChernSimonsGaugeTransitionTransgression

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B790:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_30e5536bd211_B790_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B790" then
    IO.FS.withFile "B790_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private def triple (P Q R : KMat) : KMat :=
  P * Q * R + Q * R * P + R * P * Q - P * R * Q - R * Q * P - Q * P * R

private def csTrace (P Q R X Y Z : KMat) : ℂ :=
  Matrix.trace (P * X + Q * Y + R * Z + (2 / 3 : ℂ) • triple P Q R)

private theorem tripleNormalized (P Q R : KMat) : Matrix.trace (triple P Q R) =
    3 * Matrix.trace (P * bracket Q R) := sixCubicTrace P Q R

private theorem csTraceNormalized (P Q R X Y Z : KMat) :
    csTrace P Q R X Y Z = Matrix.trace (P * X + Q * Y + R * Z) +
      2 * Matrix.trace (P * bracket Q R) := by
  unfold csTrace
  have hs : Matrix.trace ((2 / 3 : ℂ) • triple P Q R) = (2 / 3 : ℂ) * Matrix.trace (triple P Q R) :=
    (Matrix.trace_smul (2 / 3 : ℂ) (triple P Q R)).trans (smul_eq_mul _ _)
  rw [Matrix.trace_add, hs, tripleNormalized P Q R]
  ring

private def conjugate (g h : KMat) : KMat →ₗ[ℂ] KMat where
  toFun T := g * T * h
  map_add' T S := by simp only [mul_add, add_mul]
  map_smul' c T := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private theorem conjugateProduct (g h : KMat) (hhg : h * g = 1) (T S : KMat) :
    conjugate g h T * conjugate g h S = conjugate g h (T * S) := by
  change (g * T * h) * (g * S * h) = g * (T * S) * h
  calc
    _ = g * T * ((h * g) * S) * h := by simp only [mul_assoc]
    _ = _ := by rw [hhg, one_mul, mul_assoc g T S]

private theorem traceConjugate (g h : KMat) (hhg : h * g = 1) (T : KMat) :
    Matrix.trace (conjugate g h T) = Matrix.trace T := by
  change Matrix.trace (g * T * h) = Matrix.trace T
  rw [Matrix.trace_mul_comm (g * T), ← mul_assoc, hhg, one_mul]

private theorem csTraceConjugate (g h : KMat) (hhg : h * g = 1) (P Q R X Y Z : KMat) :
    csTrace (conjugate g h P) (conjugate g h Q) (conjugate g h R)
      (conjugate g h X) (conjugate g h Y) (conjugate g h Z) =
      csTrace P Q R X Y Z := by
  simp only [csTrace, triple, conjugateProduct g h hhg, ← map_add, ← map_sub, ← map_smul,
    traceConjugate g h hhg]

private def shiftedDerivative (D P Q U V : KMat) : KMat :=
  D + bracket U V + bracket U (Q - V) - bracket V (P - U)

private theorem shiftedCurvature (D P Q U V : KMat) :
    shiftedDerivative D P Q U V + bracket (P - U) (Q - V) = D + bracket P Q := by
  simp only [shiftedDerivative, bracket, sub_mul, mul_sub]
  abel

private def exactTerm (P Q R U V W X Y Z : KMat) : KMat :=
  (-bracket U V) * R + (-bracket V W) * P + (-bracket W U) * Q - U * X - V * Y - W * Z

private theorem transitionPolynomial (P Q R U V W X Y Z : KMat) :
    csTrace (P - U) (Q - V) (R - W) (shiftedDerivative X Q R V W)
      (shiftedDerivative Y R P W U) (shiftedDerivative Z P Q U V) - csTrace P Q R X Y Z =
      (1 / 3 : ℂ) * Matrix.trace (triple U V W) + Matrix.trace (exactTerm P Q R U V W X Y Z) := by
  rw [tripleNormalized U V W]
  simp only [csTraceNormalized, shiftedDerivative, exactTerm, bracket, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Fin.sum_univ_two]
  ring

run_cmd recordBoundary "FINITE_TRACE_TRANSITION_POLYNOMIAL_AND_CONJUGATION"


private def matrixTraceCLM : KMat →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap

private theorem traceDirectional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → KMat} {x v : X} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => Matrix.trace (f y)) x v = Matrix.trace (fderiv ℝ f x v) :=
  congrArg (fun L : X →L[ℝ] ℂ => L v)
    (matrixTraceCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_chern_simons_transition_is_maurer_cartan_cubic_plus_exact :
let E4 := EuclideanSpace ℝ (Fin 4);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
∀ (O : Set E4) (A : Fin 4 → E4 → K) (g h : E4 → K),
  IsOpen O →
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O) →
  ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
  (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
  let θ := fun (i : Fin 4) (x : E4) => h x * d i g x;
  let B := fun (i : Fin 4) (x : E4) => g x * A i x * h x - d i g x * h x;
  let da := fun (C : Fin 4 → E4 → K) (i j : Fin 4) (x : E4) => d i (C j) x - d j (C i) x;
  let F := fun (C : Fin 4 → E4 → K) (i j : Fin 4) (x : E4) =>
    da C i j x + C i x * C j x - C j x * C i x;
  let cubic := fun (C : Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
    C i x * C j x * C k x + C j x * C k x * C i x + C k x * C i x * C j x -
      C i x * C k x * C j x - C k x * C j x * C i x - C j x * C i x * C k x;
  let CS := fun (C : Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) => Matrix.trace
    (C i x * da C j k x + C j x * da C k i x + C k x * da C i j x + (2 / 3 : ℂ) • cubic C i j k x);
  let trans := fun (i j : Fin 4) (x : E4) => Matrix.trace
    (θ i x * A j x - θ j x * A i x);
  let dTrans := fun (i j k : Fin 4) (x : E4) =>
    dc i (trans j k) x - dc j (trans i k) x + dc k (trans i j) x;
  (∀ i, ContDiffOn ℝ ∞ (B i) O) ∧
  (∀ i j, ContDiffOn ℝ ∞ (trans i j) O) ∧
  (∀ x ∈ O, ∀ i j : Fin 4,
    da θ i j x = -(θ i x * θ j x - θ j x * θ i x) ∧
    F B i j x = g x * F A i j x * h x) ∧
  ∀ x ∈ O, ∀ i j k : Fin 4,
    CS B i j k x - CS A i j k x =
      (1 / 3 : ℂ) * Matrix.trace (cubic θ i j k x) + dTrans i j k x := by
  intro E4 K b d dc O A g h hOpen hA hg hh hInverse θ B da F cubic CS trans dTrans
  let C (i : Fin 4) (x : E4) : K := A i x - θ i x
  have hDirG (i : Fin 4) : ContDiffOn ℝ ∞ (d i g) O := smoothDirectional hOpen hg (b i)
  have hθ (i : Fin 4) : ContDiffOn ℝ ∞ (θ i) O := smoothMatrixProduct hh (hDirG i)
  have hC (i : Fin 4) : ContDiffOn ℝ ∞ (C i) O := (hA i).sub (hθ i)
  have hSmoothB (i : Fin 4) : ContDiffOn ℝ ∞ (B i) O :=
    (smoothMatrixProduct (smoothMatrixProduct hg (hA i)) hh).sub (smoothMatrixProduct (hDirG i) hh)
  have hSmoothTransCore (i j : Fin 4) :
      ContDiffOn ℝ ∞ (fun y => θ i y * A j y - θ j y * A i y) O :=
    (smoothMatrixProduct (hθ i) (hA j)).sub (smoothMatrixProduct (hθ j) (hA i))
  have hSmoothTrans (i j : Fin 4) : ContDiffOn ℝ ∞ (trans i j) O :=
    matrixTraceCLM.contDiff.comp_contDiffOn (hSmoothTransCore i j)
  have hBValue (x : E4) (hx : x ∈ O) (i : Fin 4) :
      B i x = conjugate (g x) (h x) (C i x) := by
    have hGValue : d i g x = g x * θ i x := by
      change d i g x = g x * (h x * d i g x)
      rw [← mul_assoc, (hInverse x hx).1, one_mul]
    change g x * A i x * h x - d i g x * h x = g x * (A i x - θ i x) * h x
    rw [hGValue, mul_sub, sub_mul]
  run_tac do liftM (recordBoundary "ACTUAL_GAUGE_COEFFICIENTS_AND_TRANSITION_SMOOTH")
  have hLocal (x : E4) (hx : x ∈ O) :
      (∀ i j : Fin 4, da θ i j x = -(θ i x * θ j x - θ j x * θ i x) ∧
        F B i j x = g x * F A i j x * h x) ∧
      (∀ i j k : Fin 4, CS B i j k x - CS A i j k x =
        (1 / 3 : ℂ) * Matrix.trace (cubic θ i j k x) + dTrans i j k x) := by
    let J := conjugate (g x) (h x)
    have hgh : g x * h x = 1 := (hInverse x hx).1
    have hhg : h x * g x = 1 := (hInverse x hx).2
    have hMul (i : Fin 4) {f q : E4 → K}
        (hf : ContDiffOn ℝ ∞ f O) (hq : ContDiffOn ℝ ∞ q O) :
        d i (fun y => f y * q y) x = f x * d i q x + d i f x * q x :=
      mulDirectional (diffAtOn hOpen hf hx) (diffAtOn hOpen hq hx)
    have hSub (i : Fin 4) {f q : E4 → K}
        (hf : ContDiffOn ℝ ∞ f O) (hq : ContDiffOn ℝ ∞ q O) :
        d i (fun y => f y - q y) x = d i f x - d i q x :=
      congrArg (fun L : E4 →L[ℝ] K => L (b i))
        (fderiv_sub (diffAtOn hOpen hf hx) (diffAtOn hOpen hq hx))
    have hInvGerm : (fun y => h y * g y) =ᶠ[𝓝 x] fun _ : E4 => (1 : K) := by
      filter_upwards [hOpen.mem_nhds hx] with y hy
      exact (hInverse y hy).2
    have hInvDerivative (i : Fin 4) : d i h x = -(h x * d i g x * h x) := by
      have hConst : fderiv ℝ (fun _ : E4 => (1 : K)) x = 0 := fderiv_const_apply 1
      have hZero : d i (fun y => h y * g y) x = 0 :=
        (congrArg (fun L : E4 →L[ℝ] K => L (b i)) (hInvGerm.fderiv_eq.trans hConst)).trans
          (zero_apply _)
      have hDifferentiated : h x * d i g x + d i h x * g x = 0 :=
        (hMul i hh hg).symm.trans hZero
      have hRight := congrArg (fun L : K => L * h x) hDifferentiated
      change (h x * d i g x + d i h x * g x) * h x = (0 : K) * h x at hRight
      rw [add_mul, mul_assoc (d i h x), hgh, mul_one, zero_mul] at hRight
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hRight)
    have hDG (i : Fin 4) : d i g x = g x * θ i x := by
      change d i g x = g x * (h x * d i g x)
      rw [← mul_assoc, hgh, one_mul]
    have hDH (i : Fin 4) : d i h x = -(θ i x * h x) := hInvDerivative i
    have hThetaDer (i j : Fin 4) :
        d i (θ j) x = h x * d i (d j g) x - θ i x * θ j x := by
      calc
        _ = h x * d i (d j g) x + d i h x * d j g x := hMul i hh (hDirG j)
        _ = _ := by
          rw [hDH i]
          change h x * d i (d j g) x + -(θ i x * h x) * d j g x =
            h x * d i (d j g) x - θ i x * (h x * d j g x)
          rw [neg_mul, mul_assoc, sub_eq_add_neg]
    have hMC (i j : Fin 4) : da θ i j x = -bracket (θ i x) (θ j x) := by
      have hMix : d i (d j g) x = d j (d i g) x := directionalCommute hOpen hg hx (b i) (b j)
      change d i (θ j) x - d j (θ i) x = _
      rw [hThetaDer i j, hThetaDer j i, hMix]
      dsimp only [bracket]
      abel
    run_tac do liftM (recordBoundary "ACTUAL_INVERSE_DERIVATIVE_AND_LEFT_MAURER_CARTAN")
    have hBDir (i j : Fin 4) :
        d i (B j) x = J (d i (C j) x + bracket (θ i x) (C j x)) := by
      have hGerm : B j =ᶠ[𝓝 x] fun y => g y * C j y * h y := by
        filter_upwards [hOpen.mem_nhds hx] with y hy
        exact hBValue y hy j
      have hGermD : d i (B j) x = d i (fun y => g y * C j y * h y) x :=
        congrArg (fun L : E4 →L[ℝ] K => L (b i)) hGerm.fderiv_eq
      calc
        _ = (g x * C j x) * d i h x + d i (fun y => g y * C j y) x * h x :=
          hGermD.trans (hMul i (smoothMatrixProduct hg (hC j)) hh)
        _ = _ := by
          rw [hMul i hg (hC j), hDG i, hDH i]
          change g x * C j x * -(θ i x * h x) +
            (g x * d i (C j) x + (g x * θ i x) * C j x) * h x =
            g x * (d i (C j) x + (θ i x * C j x - C j x * θ i x)) * h x
          simp only [mul_neg, add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
          abel
    have hDaB (i j : Fin 4) : da B i j x =
        J (shiftedDerivative (da A i j x) (A i x) (A j x) (θ i x) (θ j x)) := by
      have hP (i j : Fin 4) : d i (C j) x = d i (A j) x - d i (θ j) x := hSub i (hA j) (hθ j)
      calc
        _ = J (d i (C j) x + bracket (θ i x) (C j x) -
            (d j (C i) x + bracket (θ j x) (C i x))) := by
          change d i (B j) x - d j (B i) x = _
          rw [hBDir i j, hBDir j i, map_sub]
        _ = J (da A i j x - da θ i j x + bracket (θ i x) (C j x) - bracket (θ j x) (C i x)) := by
          apply congrArg J
          rw [hP i j, hP j i]
          dsimp only [da]
          abel
        _ = _ := by rw [hMC i j, sub_neg_eq_add]; rfl
    have hBrB (i j : Fin 4) : bracket (B i x) (B j x) = J (bracket (C i x) (C j x)) := by
      have hmm (L R : K) : J L * J R = J (L * R) := conjugateProduct (g x) (h x) hhg L R
      rw [hBValue x hx i, hBValue x hx j]
      change J (C i x) * J (C j x) - J (C j x) * J (C i x) = _
      rw [hmm, hmm]
      exact (map_sub J _ _).symm
    have hCurv (i j : Fin 4) : F B i j x = g x * F A i j x * h x := by
      calc
        _ = da B i j x + bracket (B i x) (B j x) := by dsimp only [F, bracket]; abel
        _ = J (shiftedDerivative (da A i j x) (A i x) (A j x) (θ i x) (θ j x) +
            bracket (C i x) (C j x)) := by rw [hDaB, hBrB, map_add]
        _ = J (da A i j x + bracket (A i x) (A j x)) :=
          congrArg J (shiftedCurvature (da A i j x) (A i x) (A j x) (θ i x) (θ j x))
        _ = _ := by
          apply congrArg J
          dsimp only [F, bracket]
          abel
    refine ⟨fun i j => ⟨hMC i j, hCurv i j⟩, ?_⟩
    run_tac do liftM (recordBoundary "ACTUAL_CONJUGATE_CURVATURE_AND_SHIFTED_DERIVATIVES")
    have hTransD (l i j : Fin 4) : dc l (trans i j) x =
        Matrix.trace (θ i x * d l (A j) x + d l (θ i) x * A j x -
          (θ j x * d l (A i) x + d l (θ j) x * A i x)) := by
      have hd : dc l (trans i j) x = Matrix.trace (d l (fun y => θ i y * A j y - θ j y * A i y) x) :=
        traceDirectional (v := b l) (diffAtOn hOpen (hSmoothTransCore i j) hx)
      rw [hd, hSub l (smoothMatrixProduct (hθ i) (hA j)) (smoothMatrixProduct (hθ j) (hA i)),
        hMul l (hθ i) (hA j), hMul l (hθ j) (hA i)]
    have hTransExact (i j k : Fin 4) : dTrans i j k x = Matrix.trace
        (exactTerm (A i x) (A j x) (A k x) (θ i x) (θ j x) (θ k x)
          (da A j k x) (da A k i x) (da A i j x)) := by
      calc
        _ = Matrix.trace (da θ i j x * A k x + da θ j k x * A i x + da θ k i x * A j x -
            θ i x * da A j k x - θ j x * da A k i x - θ k x * da A i j x) := by
          dsimp only [dTrans]
          rw [hTransD i j k, hTransD j i k, hTransD k i j]
          have trSub (L R : K) : Matrix.trace (L - R) = Matrix.trace L - Matrix.trace R :=
            Matrix.trace_sub L R
          have trAdd (L R : K) : Matrix.trace (L + R) = Matrix.trace L + Matrix.trace R :=
            Matrix.trace_add L R
          rw [← trSub, ← trAdd]
          congr 1
          dsimp only [da]
          simp only [mul_sub, sub_mul]
          abel
        _ = _ := by rw [hMC i j, hMC j k, hMC k i]; rfl
    have hCsB (i j k : Fin 4) : CS B i j k x = csTrace (C i x) (C j x) (C k x)
        (shiftedDerivative (da A j k x) (A j x) (A k x) (θ j x) (θ k x))
        (shiftedDerivative (da A k i x) (A k x) (A i x) (θ k x) (θ i x))
        (shiftedDerivative (da A i j x) (A i x) (A j x) (θ i x) (θ j x)) := by
      change csTrace (B i x) (B j x) (B k x) (da B j k x) (da B k i x) (da B i j x) = _
      rw [hBValue x hx i, hBValue x hx j, hBValue x hx k, hDaB j k, hDaB k i, hDaB i j]
      exact csTraceConjugate (g x) (h x) hhg _ _ _ _ _ _
    intro i j k
    change CS B i j k x - csTrace (A i x) (A j x) (A k x) (da A j k x) (da A k i x) (da A i j x) = _
    rw [hCsB i j k, hTransExact i j k]
    exact transitionPolynomial (A i x) (A j x) (A k x) (θ i x) (θ j x) (θ k x)
      (da A j k x) (da A k i x) (da A i j x)
  refine ⟨hSmoothB, hSmoothTrans, fun x hx => (hLocal x hx).1, fun x hx => (hLocal x hx).2⟩



run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalChernSimonsGaugeTransitionTransgression
