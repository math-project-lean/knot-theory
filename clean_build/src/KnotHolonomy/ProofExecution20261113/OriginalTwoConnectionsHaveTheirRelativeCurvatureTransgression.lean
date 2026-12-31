import KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential
import KnotHolonomy.ProofExecution20261113.OriginalChernSimonsGaugeTransitionTransgression

noncomputable section
open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B831:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_914e86e1e1e2_B831_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B831" then
    IO.FS.withFile "B831_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private theorem directionalCommute {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) (v w : X) :
    fderiv ℝ (fun t => fderiv ℝ f t w) x v =
      fderiv ℝ (fun t => fderiv ℝ f t v) x w := by
  have h (z : X) :
      fderiv ℝ (fun t => fderiv ℝ f t z) x =
        (ContinuousLinearMap.apply ℝ Y z).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ Y z).hasFDerivAt.comp x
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

private theorem smoothDirectional {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    (v : X) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y v) O :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

private def matrixTraceCLM : KMat →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap

private theorem traceDirectional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → KMat} {x v : X} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => Matrix.trace (f y)) x v = Matrix.trace (fderiv ℝ f x v) :=
  congrArg (fun L : X →L[ℝ] ℂ => L v)
    (matrixTraceCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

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

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev OneForm := Fin 4 → E4 → KMat

private def basisVec (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 4) (f : E4 → Y) (x : E4) : Y := fderiv ℝ f x (basisVec i)

private def skewDerivative (A : OneForm) (i j : Fin 4) (x : E4) : KMat :=
  dir i (A j) x - dir j (A i) x

private def curvature (A : OneForm) (i j : Fin 4) (x : E4) : KMat :=
  skewDerivative A i j x + A i x * A j x - A j x * A i x

private def cyclic (A : OneForm) (V : Fin 4 → Fin 4 → E4 → KMat)
    (i j k : Fin 4) (x : E4) : KMat :=
  A i x * V j k x + A j x * V k i x + A k x * V i j x

private def square (A : OneForm) (i j : Fin 4) (x : E4) : KMat :=
  A i x * A j x - A j x * A i x

private def chernSimons (A : OneForm) (i j k : Fin 4) (x : E4) : ℂ :=
  Matrix.trace (cyclic A (skewDerivative A) i j k x + (2 / 3 : ℂ) • cyclic A (square A) i j k x)

private def difference (A B : OneForm) (i : Fin 4) (x : E4) : KMat := A i x - B i x

private def covariantDifference (A B : OneForm) (i j : Fin 4) (x : E4) : KMat :=
  skewDerivative (difference A B) i j x + B i x * difference A B j x -
    difference A B j x * B i x - B j x * difference A B i x + difference A B i x * B j x

private def relative (A B : OneForm) (i j k : Fin 4) (x : E4) : ℂ :=
  Matrix.trace (2 • cyclic (difference A B) (curvature B) i j k x +
    cyclic (difference A B) (covariantDifference A B) i j k x +
    (2 / 3 : ℂ) • cyclic (difference A B) (square (difference A B)) i j k x)

private def traceTwoForm (A B : OneForm) (i j : Fin 4) (x : E4) : ℂ :=
  Matrix.trace (B i x * difference A B j x - B j x * difference A B i x)

private def twoFormDerivative (Q : Fin 4 → Fin 4 → E4 → ℂ) (i j k : Fin 4) (x : E4) : ℂ :=
  dir i (Q j k) x - dir j (Q i k) x + dir k (Q i j) x

private def threeFormDerivative (T : Fin 4 → Fin 4 → Fin 4 → E4 → ℂ) (x : E4) : ℂ :=
  dir 0 (T 1 2 3) x - dir 1 (T 0 2 3) x + dir 2 (T 0 1 3) x - dir 3 (T 0 1 2) x

private def curvatureSquare (A : OneForm) (x : E4) : ℂ := (2 : ℂ) * Matrix.trace
  (curvature A 0 1 x * curvature A 2 3 x - curvature A 0 2 x * curvature A 1 3 x +
    curvature A 0 3 x * curvature A 1 2 x)

private def transform (g h : E4 → KMat) (A : OneForm) (i : Fin 4) (x : E4) : KMat :=
  g x * A i x * h x - dir i g x * h x

private theorem cyclic_cubic (P Q R : KMat) :
    P * bracket Q R + Q * bracket R P + R * bracket P Q = triple P Q R := by
  simp only [bracket, triple, mul_sub, ← mul_assoc]
  abel

private def parentChernSimons (A : OneForm) (i j k : Fin 4) (x : E4) : ℂ :=
  csTrace (A i x) (A j x) (A k x) (skewDerivative A j k x)
    (skewDerivative A k i x) (skewDerivative A i j x)

private theorem chernSimons_same (A : OneForm) (i j k : Fin 4) :
    chernSimons A i j k = parentChernSimons A i j k := by
  funext x
  change Matrix.trace (cyclic A (skewDerivative A) i j k x +
    (2 / 3 : ℂ) • (A i x * bracket (A j x) (A k x) + A j x * bracket (A k x) (A i x) +
      A k x * bracket (A i x) (A j x))) = _
  rw [cyclic_cubic]
  rfl

private def relTrace (P Q R p q r U V W u v w : KMat) : ℂ :=
  Matrix.trace
    (2 • (p * (U + bracket Q R) + q * (V + bracket R P) + r * (W + bracket P Q)) +
      (p * (u + bracket Q r - bracket R q) + q * (v + bracket R p - bracket P r) +
        r * (w + bracket P q - bracket Q p)) + (2 / 3 : ℂ) • triple p q r)

private theorem relative_trace_polynomial (P Q R p q r U V W u v w : KMat) :
    csTrace (P + p) (Q + q) (R + r) (U + u) (V + v) (W + w) - csTrace P Q R U V W =
      relTrace P Q R p q r U V W u v w -
        Matrix.trace (U * p + V * q + W * r - (P * u + Q * v + R * w)) := by
  rw [csTraceNormalized, csTraceNormalized]
  have hThird : Matrix.trace ((2 / 3 : ℂ) • triple p q r) =
      2 * Matrix.trace (p * bracket q r) := by
    rw [Matrix.trace_smul, smul_eq_mul, tripleNormalized]
    ring
  simp only [relTrace, Matrix.trace_add, Matrix.trace_sub, hThird]
  simp only [two_nsmul, bracket, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_two]
  ring

run_cmd recordBoundary "EXACT_RELATIVE_TRACE_POLYNOMIAL"
private theorem direction_add {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : E4 → Y} {x : E4} (i : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir i (fun y => f y + g y) x = dir i f x + dir i g x :=
  congrArg (fun L : E4 →L[ℝ] Y => L (basisVec i)) (fderiv_add hf hg)

private theorem direction_sub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : E4 → Y} {x : E4} (i : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir i (fun y => f y - g y) x = dir i f x - dir i g x :=
  congrArg (fun L : E4 →L[ℝ] Y => L (basisVec i)) (fderiv_sub hf hg)

private theorem smoothSkew {O : Set E4} {A : OneForm} (hO : IsOpen O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (skewDerivative A i j) O :=
  (smoothDirectional hO (hA j) (basisVec i)).sub (smoothDirectional hO (hA i) (basisVec j))

private theorem smoothSquare {O : Set E4} {A : OneForm}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (square A i j) O :=
  (smoothMatrixProduct (hA i) (hA j)).sub (smoothMatrixProduct (hA j) (hA i))

private theorem smoothCyclic {O : Set E4}
    {A : OneForm} {V : Fin 4 → Fin 4 → E4 → KMat}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hV : ∀ i j, ContDiffOn ℝ ∞ (V i j) O)
    (i j k : Fin 4) : ContDiffOn ℝ ∞ (cyclic A V i j k) O :=
  ((smoothMatrixProduct (hA i) (hV j k)).add (smoothMatrixProduct (hA j) (hV k i))).add
    (smoothMatrixProduct (hA k) (hV i j))

private theorem smoothDifference {O : Set E4} {A B : OneForm}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O) (i : Fin 4) :
    ContDiffOn ℝ ∞ (difference A B i) O := (hA i).sub (hB i)

private theorem smoothRelative {O : Set E4} {A B : OneForm} (hO : IsOpen O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (i j k : Fin 4) : ContDiffOn ℝ ∞ (relative A B i j k) O := by
  have ha := smoothDifference hA hB
  have hF (l m : Fin 4) : ContDiffOn ℝ ∞ (curvature B l m) O :=
    ((smoothSkew hO hB l m).add (smoothMatrixProduct (hB l) (hB m))).sub
      (smoothMatrixProduct (hB m) (hB l))
  have hDa (l m : Fin 4) : ContDiffOn ℝ ∞ (covariantDifference A B l m) O :=
    ((((smoothSkew hO ha l m).add (smoothMatrixProduct (hB l) (ha m))).sub
      (smoothMatrixProduct (ha m) (hB l))).sub (smoothMatrixProduct (hB m) (ha l))).add
      (smoothMatrixProduct (ha l) (hB m))
  have hFirst : ContDiffOn ℝ ∞ (fun x => 2 • cyclic (difference A B) (curvature B) i j k x) O := by
    simp only [two_nsmul]
    exact (smoothCyclic ha hF i j k).add (smoothCyclic ha hF i j k)
  exact matrixTraceCLM.contDiff.comp_contDiffOn
    ((hFirst.add (smoothCyclic ha hDa i j k)).add ((smoothCyclic ha (smoothSquare ha) i j k).const_smul (2 / 3 : ℂ)))

private theorem relative_skew {O : Set E4} {A B : OneForm} (hO : IsOpen O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (x : E4) (hx : x ∈ O) (i j : Fin 4) :
    skewDerivative A i j x = skewDerivative B i j x + skewDerivative (difference A B) i j x := by
  have hDir (l m : Fin 4) : dir l (difference A B m) x = dir l (A m) x - dir l (B m) x :=
    direction_sub l (diffAtOn hO (hA m) hx) (diffAtOn hO (hB m) hx)
  simp only [skewDerivative, hDir]
  abel

private theorem curvature_difference {O : Set E4} {A B : OneForm} (hO : IsOpen O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (x : E4) (hx : x ∈ O) (i j : Fin 4) :
    curvature A i j x - curvature B i j x =
      covariantDifference A B i j x + square (difference A B) i j x := by
  dsimp only [curvature, covariantDifference, square]
  rw [relative_skew hO hA hB x hx i j]
  simp only [difference, sub_mul, mul_sub]
  abel

private theorem smoothTraceTwo {O : Set E4} {A B : OneForm}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (i j : Fin 4) : ContDiffOn ℝ ∞ (traceTwoForm A B i j) O :=
  matrixTraceCLM.contDiff.comp_contDiffOn
    ((smoothMatrixProduct (hB i) (smoothDifference hA hB j)).sub
      (smoothMatrixProduct (hB j) (smoothDifference hA hB i)))

private theorem traceTwo_direction {O : Set E4} {A B : OneForm} (hO : IsOpen O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (x : E4) (hx : x ∈ O) (l i j : Fin 4) :
    dir l (traceTwoForm A B i j) x =
      Matrix.trace ((B i x * dir l (difference A B j) x + dir l (B i) x * difference A B j x) -
        (B j x * dir l (difference A B i) x + dir l (B j) x * difference A B i x)) := by
  let f := fun y => B i y * difference A B j y
  let g := fun y => B j y * difference A B i y
  have hf := diffAtOn hO (smoothMatrixProduct (hB i) (smoothDifference hA hB j)) hx
  have hg := diffAtOn hO (smoothMatrixProduct (hB j) (smoothDifference hA hB i)) hx
  have hTrace : dir l (traceTwoForm A B i j) x = Matrix.trace (dir l (fun y => f y - g y) x) :=
    traceDirectional (v := basisVec l) (hf.sub hg)
  rw [hTrace, direction_sub l hf hg]
  have h01 : dir l f x = B i x * dir l (difference A B j) x + dir l (B i) x * difference A B j x :=
    mulDirectional (diffAtOn hO (hB i) hx) (diffAtOn hO (smoothDifference hA hB j) hx)
  have h10 : dir l g x = B j x * dir l (difference A B i) x + dir l (B j) x * difference A B i x :=
    mulDirectional (diffAtOn hO (hB j) hx) (diffAtOn hO (smoothDifference hA hB i) hx)
  rw [h01, h10]

private theorem traceTwo_derivative {O : Set E4} {A B : OneForm} (hO : IsOpen O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (x : E4) (hx : x ∈ O) (i j k : Fin 4) :
    twoFormDerivative (traceTwoForm A B) i j k x =
      Matrix.trace (skewDerivative B j k x * difference A B i x +
        skewDerivative B k i x * difference A B j x +
        skewDerivative B i j x * difference A B k x -
        cyclic B (skewDerivative (difference A B)) i j k x) := by
  simp only [twoFormDerivative, traceTwo_direction hO hA hB x hx,
    skewDerivative, cyclic, sub_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub]
  abel

private theorem chernSimons_difference {O : Set E4} {A B : OneForm} (hO : IsOpen O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (x : E4) (hx : x ∈ O) (i j k : Fin 4) :
    chernSimons A i j k x - chernSimons B i j k x =
      relative A B i j k x - twoFormDerivative (traceTwoForm A B) i j k x := by
  let a := difference A B
  let dB := skewDerivative B
  let da := skewDerivative a
  have hAVal (l : Fin 4) : A l x = B l x + a l x := by
    dsimp only [a, difference]
    abel
  have hC (l m : Fin 4) : curvature B l m x = dB l m x + bracket (B l x) (B m x) := by
    dsimp only [dB, curvature, bracket]
    abel
  have hD (l m : Fin 4) :
      covariantDifference A B l m x = da l m x + bracket (B l x) (a m x) - bracket (B m x) (a l x) := by
    dsimp only [da, a, covariantDifference, bracket]
    abel
  have hCS : parentChernSimons A i j k x =
      csTrace (B i x + a i x) (B j x + a j x) (B k x + a k x)
        (dB j k x + da j k x) (dB k i x + da k i x) (dB i j x + da i j x) := by
    unfold parentChernSimons
    rw [hAVal i, hAVal j, hAVal k, relative_skew hO hA hB x hx j k,
      relative_skew hO hA hB x hx k i, relative_skew hO hA hB x hx i j]
  have hRel : relative A B i j k x =
      relTrace (B i x) (B j x) (B k x) (a i x) (a j x) (a k x)
        (dB j k x) (dB k i x) (dB i j x) (da j k x) (da k i x) (da i j x) := by
    simp only [relative, cyclic, hC, hD]
    change Matrix.trace (_ + _ + (2 / 3 : ℂ) •
      (a i x * bracket (a j x) (a k x) + a j x * bracket (a k x) (a i x) +
        a k x * bracket (a i x) (a j x))) = _
    rw [cyclic_cubic]
    rfl
  rw [chernSimons_same, chernSimons_same, hCS, hRel, traceTwo_derivative hO hA hB x hx]
  exact relative_trace_polynomial _ _ _ _ _ _ _ _ _ _ _ _

run_cmd recordBoundary "ACTUAL_CURVATURE_DIFFERENCE_AND_CHERN_SIMONS_EXACT_TERM"
private theorem twoForm_closed {O : Set E4} {Q : Fin 4 → Fin 4 → E4 → ℂ}
    (hO : IsOpen O) (hQ : ∀ i j, ContDiffOn ℝ ∞ (Q i j) O) (x : E4) (hx : x ∈ O) :
    threeFormDerivative (twoFormDerivative Q) x = 0 := by
  have hDir (i j k : Fin 4) : DifferentiableAt ℝ (dir i (Q j k)) x :=
    diffAtOn hO (smoothDirectional hO (hQ j k) (basisVec i)) hx
  have hExpand (l i j k : Fin 4) :
      dir l (twoFormDerivative Q i j k) x =
        dir l (dir i (Q j k)) x - dir l (dir j (Q i k)) x + dir l (dir k (Q i j)) x := by
    unfold twoFormDerivative
    rw [direction_add (f := fun y => dir i (Q j k) y - dir j (Q i k) y)
      (g := dir k (Q i j)) l ((hDir i j k).sub (hDir j i k)) (hDir k i j),
      direction_sub l (hDir i j k) (hDir j i k)]
  have hMixed (l i j k : Fin 4) :
      dir l (dir i (Q j k)) x = dir i (dir l (Q j k)) x :=
    directionalCommute hO (hQ j k) hx (basisVec l) (basisVec i)
  simp only [threeFormDerivative, hExpand, hMixed 1 0, hMixed 2 0, hMixed 3 0,
    hMixed 2 1, hMixed 3 1, hMixed 3 2]
  ring

private theorem fixed_chernSimons {O : Set E4} (A : OneForm)
    (hO : IsOpen O) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) :
    (∀ i j k, ContDiffOn ℝ ∞ (chernSimons A i j k) O) ∧
    ∀ x ∈ O, threeFormDerivative (chernSimons A) x = curvatureSquare A x := by
  have h := OriginalFourDimensionalChernSimonsDifferential.the_original_chern_simons_differential_is_the_curvature_square
    O A hO hA
  refine ⟨fun i j k => ?_, fun x hx => ?_⟩
  · rw [chernSimons_same]
    exact h.1 i j k
  · simp only [threeFormDerivative, chernSimons_same]
    exact h.2 x hx

private theorem relative_derivative {O : Set E4} {A B : OneForm} (hO : IsOpen O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (x : E4) (hx : x ∈ O) :
    threeFormDerivative (relative A B) x = curvatureSquare A x - curvatureSquare B x := by
  have cA := fixed_chernSimons A hO hA
  have cB := fixed_chernSimons B hO hB
  have hQ := smoothTraceTwo hA hB
  have hdQ (i j k : Fin 4) : ContDiffOn ℝ ∞ (twoFormDerivative (traceTwoForm A B) i j k) O :=
    ((smoothDirectional hO (hQ j k) (basisVec i)).sub
      (smoothDirectional hO (hQ i k) (basisVec j))).add (smoothDirectional hO (hQ i j) (basisVec k))
  have hDer (l i j k : Fin 4) :
      dir l (relative A B i j k) x =
        dir l (chernSimons A i j k) x - dir l (chernSimons B i j k) x +
          dir l (twoFormDerivative (traceTwoForm A B) i j k) x := by
    have hEq : (fun y => chernSimons A i j k y - chernSimons B i j k y) =ᶠ[𝓝 x]
        (fun y => relative A B i j k y - twoFormDerivative (traceTwoForm A B) i j k y) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact chernSimons_difference hO hA hB y hy i j k
    have h := congrArg (fun L : E4 →L[ℝ] ℂ => L (basisVec l)) (hEq.fderiv_eq (𝕜 := ℝ))
    change dir l (fun y => chernSimons A i j k y - chernSimons B i j k y) x =
      dir l (fun y => relative A B i j k y - twoFormDerivative (traceTwoForm A B) i j k y) x at h
    rw [direction_sub l (diffAtOn hO (cA.1 i j k) hx) (diffAtOn hO (cB.1 i j k) hx),
      direction_sub l (diffAtOn hO (smoothRelative hO hA hB i j k) hx) (diffAtOn hO (hdQ i j k) hx)] at h
    linear_combination -h
  have hDCA := cA.2 x hx
  have hDCB := cB.2 x hx
  have hDDQ := twoForm_closed hO hQ x hx
  simp only [threeFormDerivative] at hDCA hDCB hDDQ ⊢
  rw [hDer 0, hDer 1, hDer 2, hDer 3]
  linear_combination hDCA - hDCB + hDDQ

run_cmd recordBoundary "ACTUAL_CLOSED_EXACT_TERM_AND_SIX_PAIR_CURVATURE_DIFFERENCE"

private theorem relative_gauge {O : Set E4} {A B : OneForm} {g h : E4 → KMat}
    (hO : IsOpen O) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (hg : ContDiffOn ℝ ∞ g O) (hh : ContDiffOn ℝ ∞ h O)
    (hInv : ∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) (x : E4) (hx : x ∈ O) (i j k : Fin 4) :
    relative (transform g h A) (transform g h B) i j k x = relative A B i j k x := by
  have gA := OriginalChernSimonsGaugeTransitionTransgression.the_original_chern_simons_transition_is_maurer_cartan_cubic_plus_exact
    O A g h hO hA hg hh hInv
  have gB := OriginalChernSimonsGaugeTransitionTransgression.the_original_chern_simons_transition_is_maurer_cartan_cubic_plus_exact
    O B g h hO hB hg hh hInv
  have ha : ∀ i, ContDiffOn ℝ ∞ (transform g h A i) O := gA.1
  have hb : ∀ i, ContDiffOn ℝ ∞ (transform g h B i) O := gB.1
  let J := conjugate (g x) (h x)
  have hMul (P R : KMat) : J P * J R = J (P * R) := conjugateProduct _ _ (hInv x hx).2 P R
  have hTrace (P : KMat) : Matrix.trace (J P) = Matrix.trace P := traceConjugate _ _ (hInv x hx).2 P
  have hAcurv (l m : Fin 4) : curvature (transform g h A) l m x = J (curvature A l m x) :=
    (gA.2.2.1 x hx l m).2
  have hBcurv (l m : Fin 4) : curvature (transform g h B) l m x = J (curvature B l m x) :=
    (gB.2.2.1 x hx l m).2
  have hDiff (l : Fin 4) :
      difference (transform g h A) (transform g h B) l x = J (difference A B l x) := by
    change (g x * A l x * h x - dir l g x * h x) -
      (g x * B l x * h x - dir l g x * h x) = g x * (A l x - B l x) * h x
    simp only [sub_mul, mul_sub]
    abel
  have hSq (l m : Fin 4) :
      square (difference (transform g h A) (transform g h B)) l m x = J (square (difference A B) l m x) := by
    simp only [square, hDiff, hMul, ← map_sub]
  have hCov (l m : Fin 4) :
      covariantDifference (transform g h A) (transform g h B) l m x = J (covariantDifference A B l m x) := by
    calc
      _ = curvature (transform g h A) l m x - curvature (transform g h B) l m x -
          square (difference (transform g h A) (transform g h B)) l m x := by
        rw [curvature_difference hO ha hb x hx l m]
        abel
      _ = J (curvature A l m x - curvature B l m x - square (difference A B) l m x) := by
        rw [hAcurv, hBcurv, hSq, map_sub, map_sub]
      _ = _ := by
        rw [curvature_difference hO hA hB x hx l m]
        congr 1
        abel
  simp only [relative, cyclic, hDiff, hBcurv, hSq, hCov, hMul, ← map_add, ← map_nsmul, ← map_smul, hTrace]

run_cmd recordBoundary "SAME_COMMON_GAUGE_INVARIANCE"

private theorem relative_calculus (O : Set E4) (A B : OneForm) (hO : IsOpen O)
    (h : ∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) :
    (∀ i j k, ContDiffOn ℝ ∞ (relative A B i j k) O) ∧
    (∀ x ∈ O, ∀ i j, curvature A i j x - curvature B i j x =
      covariantDifference A B i j x + square (difference A B) i j x) ∧
    (∀ x ∈ O, ∀ i j k, chernSimons A i j k x - chernSimons B i j k x =
      relative A B i j k x - twoFormDerivative (traceTwoForm A B) i j k x) ∧
    (∀ x ∈ O, threeFormDerivative (relative A B) x = curvatureSquare A x - curvatureSquare B x) ∧
    ∀ (g h : E4 → KMat), ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
      (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
      ∀ x ∈ O, ∀ i j k, relative (transform g h A) (transform g h B) i j k x = relative A B i j k x := by
  have hA (i) := (h i).1
  have hB (i) := (h i).2
  exact ⟨smoothRelative hO hA hB, curvature_difference hO hA hB,
    chernSimons_difference hO hA hB, relative_derivative hO hA hB,
    fun _ _ => relative_gauge hO hA hB⟩

theorem the_original_relative_transgression_differentiates_to_the_curvature_square_difference :
let E4 := EuclideanSpace ℝ (Fin 4);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  da A i j x + A i x * A j x - A j x * A i x;
let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
  C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  A i x * A j x - A j x * A i x;
let CS := fun (A : OneForm) (i j k : Fin 4) (x : E4) =>
  Matrix.trace (cyc A (da A) i j k x + (2 / 3 : ℂ) • cyc A (sq A) i j k x);
let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
  da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
    - B j x * a A B i x + a A B i x * B j x;
let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
  Matrix.trace (2 • cyc (a A B) (F B) i j k x +
    cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
let Q := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
  Matrix.trace (B i x * a A B j x - B j x * a A B i x);
let dQ := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
  dc i (Q A B j k) x - dc j (Q A B i k) x + dc k (Q A B i j) x;
let dT := fun (A B : OneForm) (x : E4) =>
  dc 0 (T A B 1 2 3) x - dc 1 (T A B 0 2 3) x + dc 2 (T A B 0 1 3) x - dc 3 (T A B 0 1 2) x;
let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
  (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
∀ (O : Set E4) (A B : OneForm),
  IsOpen O → (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) →
  (∀ i j k : Fin 4, ContDiffOn ℝ ∞ (T A B i j k) O) ∧
  (∀ x ∈ O, ∀ i j : Fin 4,
    F A i j x - F B i j x = Da A B i j x + sq (a A B) i j x) ∧
  (∀ x ∈ O, ∀ i j k : Fin 4, CS A i j k x - CS B i j k x = T A B i j k x - dQ A B i j k x) ∧
  (∀ x ∈ O, dT A B x = wedge A x - wedge B x) ∧
  ∀ (g h : E4 → K), ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
    (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
    let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
      g x * C i x * h x - d i g x * h x;
    ∀ x ∈ O, ∀ i j k : Fin 4, T (transform A) (transform B) i j k x = T A B i j k x := by
  intro E4 K OneForm b d dc da F cyc sq CS a Da T Q dQ dT wedge O A B hO hAB
  exact relative_calculus O A B hO hAB

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression
