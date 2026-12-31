import KnotHolonomy.ProofExecution20261113.S4ActualAxisGaugeCurvatureCommutesWithItsLift
import KnotHolonomy.ProofExecution20261113.OriginalPhaseLiftLogarithmicBoundaryIntegral

noncomputable section
open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFirstLineCurvatureIsTheCurlOfItsDiskConnection

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B779:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dfbbe9c8aecb_B779_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B779" then
    IO.FS.withFile "B779_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private abbrev firstProjection : KMat := Matrix.diagonal ![(1 : ℂ), 0]

private theorem firstProjectionIdempotent : firstProjection * firstProjection = firstProjection := by
  simp only [firstProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem firstProjectionSandwich (A : KMat) :
    firstProjection * A * firstProjection = A 0 0 • firstProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply]

private theorem firstProjectionTrace : Matrix.trace firstProjection = 1 := by
  simp [firstProjection, Matrix.trace_diagonal, Fin.sum_univ_two]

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

run_cmd recordBoundary "MATRIX_PRODUCT_HESSIAN_AND_FIRST_PROJECTION"



set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_first_line_curvature_is_the_curl_of_its_disk_connection :
let E2 := EuclideanSpace ℝ (Fin 2);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let b := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2);
let d := fun (i : Fin 2) (f : E2 → K) (x : E2) => fderiv ℝ f x (b i);
let dc := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (b i);
let Q : K := Matrix.diagonal ![(1 : ℂ), 0];
∀ (O : Set E2) (Γ : Fin 2 → E2 → K) (P W V : E2 → K),
  IsOpen O →
  (∀ i : Fin 2, ContDiffOn ℝ ∞ (Γ i) O) →
  ContDiffOn ℝ ∞ P O →
  ContDiffOn ℝ ∞ W O →
  ContDiffOn ℝ ∞ V O →
  (∀ x ∈ O, V x * W x = 1 ∧ W x * V x = 1 ∧ P x = W x * Q * V x) →
  (∀ x ∈ O, ∀ i : Fin 2, d i P x = P x * Γ i x - Γ i x * P x) →
  let e := fun x : E2 => W x * Q;
  let r := fun x : E2 => Q * V x;
  let cov := fun (i : Fin 2) (f : E2 → K) (x : E2) => d i f x + Γ i x * f x;
  let β := fun (i : Fin 2) (x : E2) => (r x * cov i e x) 0 0;
  let Ω := fun x : E2 => d 0 (Γ 1) x - d 1 (Γ 0) x + Γ 0 x * Γ 1 x - Γ 1 x * Γ 0 x;
  (∀ i : Fin 2, ContDiffOn ℝ ∞ (β i) O) ∧
  (∀ x ∈ O, (∀ i : Fin 2, cov i e x = β i x • e x) ∧
    dc 0 (β 1) x - dc 1 (β 0) x = Matrix.trace (P x * Ω x)) ∧
  ∀ (z : E2 → ℂ), ContDiffOn ℝ ∞ z O → (∀ x ∈ O, z x ≠ 0) →
    let eOut := fun x : E2 => (z x)⁻¹ • e x;
    ∀ x ∈ O, ∀ i : Fin 2,
      cov i eOut x = (β i x - dc i z x / z x) • eOut x := by
  intro E2 K b d dc Q O Γ P W V hOpen hΓ hP hW hV hFrame hGauge e r cov β Ω
  have hQQ : Q * Q = Q := firstProjectionIdempotent
  have hTraceQ : Matrix.trace Q = 1 := firstProjectionTrace
  have hEQ (x : E2) : e x * Q = e x := by
    change W x * Q * Q = W x * Q
    rw [Matrix.mul_assoc, hQQ]
  have hrQ (x : E2) : Q * r x = r x := by
    change Q * (Q * V x) = Q * V x
    rw [← Matrix.mul_assoc, hQQ]
  have hre (x : E2) (hx : x ∈ O) : r x * e x = Q := by
    change (Q * V x) * (W x * Q) = Q
    rw [Matrix.mul_assoc Q, ← Matrix.mul_assoc (V x), (hFrame x hx).1, Matrix.one_mul, hQQ]
  have her (x : E2) (hx : x ∈ O) : e x * r x = P x := by
    change (W x * Q) * (Q * V x) = P x
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (W x), hQQ, (hFrame x hx).2.2]
  have hPe (x : E2) (hx : x ∈ O) : P x * e x = e x := by
    rw [← her x hx, Matrix.mul_assoc, hre x hx, hEQ]
  have heSmooth : ContDiffOn ℝ ∞ e O := smoothMatrixProduct hW contDiffOn_const
  have hrSmooth : ContDiffOn ℝ ∞ r O := smoothMatrixProduct contDiffOn_const hV
  have hCovSmooth (i : Fin 2) : ContDiffOn ℝ ∞ (cov i e) O :=
    (smoothDirectional hOpen heSmooth (b i)).add (smoothMatrixProduct (hΓ i) heSmooth)
  have hβ (i : Fin 2) : ContDiffOn ℝ ∞ (β i) O :=
    (contDiff_apply ℝ ℂ (0 : Fin 2)).comp_contDiffOn
      ((contDiff_apply ℝ (Fin 2 → ℂ) (0 : Fin 2)).comp_contDiffOn
        (smoothMatrixProduct hrSmooth (hCovSmooth i)))
  have hEigen (x : E2) (hx : x ∈ O) (i : Fin 2) : cov i e x = β i x • e x := by
    have heDiff := diffAtOn hOpen heSmooth hx
    have hPeGerm : (fun y => P y * e y) =ᶠ[𝓝 x] e := by
      filter_upwards [hOpen.mem_nhds hx] with y hy
      exact hPe y hy
    have hDP : d i e x = P x * d i e x + d i P x * e x :=
      (congrArg (fun L : E2 →L[ℝ] K => L (b i)) hPeGerm.fderiv_eq).symm.trans
        (mulDirectional (diffAtOn hOpen hP hx) heDiff)
    have hSplit : (P x * Γ i x - Γ i x * P x) * e x =
        P x * (Γ i x * e x) - Γ i x * e x := by
      rw [sub_mul, Matrix.mul_assoc (P x), Matrix.mul_assoc (Γ i x), hPe x hx]
    have hProjected : d i e x = P x * d i e x + (P x * (Γ i x * e x) - Γ i x * e x) :=
      hDP.trans (congrArg (fun T : K => P x * d i e x + T)
        ((congrArg (fun T : K => T * e x) (hGauge x hx i)).trans hSplit))
    have hPCov : P x * cov i e x = cov i e x := by
      change P x * (d i e x + Γ i x * e x) = d i e x + Γ i x * e x
      rw [mul_add]
      conv_rhs => rw [hProjected]
      abel
    have heQFun : (fun y => e y * Q) = e := funext hEQ
    have heDQ : d i e x * Q = d i e x := by
      have hz := mulDirectional (v := b i) (g := fun _ : E2 => Q) heDiff (differentiableAt_const Q)
      rw [heQFun] at hz
      have hConst : fderiv ℝ (fun _ : E2 => Q) x = 0 := fderiv_const_apply Q
      simpa only [hConst, zero_apply, mul_zero, zero_add] using hz.symm
    have hCovQ : cov i e x * Q = cov i e x := by
      change (d i e x + Γ i x * e x) * Q = d i e x + Γ i x * e x
      rw [Matrix.add_mul, heDQ, Matrix.mul_assoc, hEQ]
    have hCompress : Q * (r x * cov i e x) * Q = r x * cov i e x := by
      rw [← Matrix.mul_assoc Q, hrQ, Matrix.mul_assoc, hCovQ]
    have hScalar : r x * cov i e x = β i x • Q :=
      hCompress.symm.trans (firstProjectionSandwich (r x * cov i e x))
    calc
      cov i e x = P x * cov i e x := hPCov.symm
      _ = e x * (r x * cov i e x) := by rw [← her x hx, Matrix.mul_assoc]
      _ = β i x • e x := by rw [hScalar, Matrix.mul_smul, hEQ]
  run_tac do liftM (recordBoundary "ACTUAL_PROJECTED_LINE_COVARIANT_DERIVATIVE")
  have hScalarCov (x : E2) (hx : x ∈ O) (i : Fin 2)
      (f : E2 → ℂ) (hf : DifferentiableAt ℝ f x) :
      cov i (fun y => f y • e y) x = f x • cov i e x + dc i f x • e x := by
    have hd := congrArg (fun D : E2 →L[ℝ] K => D (b i))
      (fderiv_fun_smul hf (diffAtOn hOpen heSmooth hx))
    change d i (fun y => f y • e y) x + Γ i x * (f x • e x) =
      f x • (d i e x + Γ i x * e x) + dc i f x • e x
    rw [show d i (fun y => f y • e y) x = f x • d i e x + dc i f x • e x from hd]
    rw [Matrix.mul_smul, smul_add]
    abel
  have hCurl (x : E2) (hx : x ∈ O) :
      dc 0 (β 1) x - dc 1 (β 0) x = Matrix.trace (P x * Ω x) := by
    have heDiff := diffAtOn hOpen heSmooth hx
    have hExpanded (i j : Fin 2) : cov i (cov j e) x =
        d i (d j e) x + (Γ j x * d i e x + d i (Γ j) x * e x) +
          Γ i x * (d j e x + Γ j x * e x) := by
      have hd (j : Fin 2) := diffAtOn hOpen (smoothDirectional hOpen heSmooth (b j)) hx
      have hp (j : Fin 2) := diffAtOn hOpen (smoothMatrixProduct (hΓ j) heSmooth) hx
      have hadd : d i (cov j e) x = d i (d j e) x + d i (fun y => Γ j y * e y) x :=
        congrArg (fun D : E2 →L[ℝ] K => D (b i)) (fderiv_add (hd j) (hp j))
      have hmul : d i (fun y => Γ j y * e y) x = Γ j x * d i e x + d i (Γ j) x * e x :=
        mulDirectional (diffAtOn hOpen (hΓ j) hx) heDiff
      change d i (cov j e) x + Γ i x * (d j e x + Γ j x * e x) = _
      rw [hadd, hmul]
    have hMixed : d 0 (d 1 e) x = d 1 (d 0 e) x :=
      directionalCommute hOpen heSmooth hx (b 0) (b 1)
    have hFromMatrix : cov 0 (cov 1 e) x - cov 1 (cov 0 e) x = Ω x * e x := by
      rw [hExpanded 0 1, hExpanded 1 0, hMixed]
      dsimp only [Ω]
      simp only [mul_add, sub_mul, add_mul, mul_assoc]
      abel
    have hExpandedScalar (i j : Fin 2) : cov i (cov j e) x =
        (β j x * β i x + dc i (β j) x) • e x := by
      have hGerm : cov j e =ᶠ[𝓝 x] (fun y => β j y • e y) := by
        filter_upwards [hOpen.mem_nhds hx] with y hy
        exact hEigen y hy j
      have hd : d i (cov j e) x = d i (fun y => β j y • e y) x :=
        congrArg (fun D : E2 →L[ℝ] K => D (b i)) hGerm.fderiv_eq
      have hAt : cov i (cov j e) x = cov i (fun y => β j y • e y) x :=
        congrArg₂ (· + ·) hd (congrArg (fun L : K => Γ i x * L) (hEigen x hx j))
      rw [hAt, hScalarCov x hx i (β j) (diffAtOn hOpen (hβ j) hx),
        hEigen x hx i, smul_smul, ← add_smul]
    let c := dc 0 (β 1) x - dc 1 (β 0) x
    have hFromScalar : cov 0 (cov 1 e) x - cov 1 (cov 0 e) x = c • e x := by
      rw [hExpandedScalar 0 1, hExpandedScalar 1 0, ← sub_smul]
      dsimp only [c]
      rw [mul_comm (β 1 x) (β 0 x)]
      congr 1
      ring
    have hTr := congrArg (fun L : K => Matrix.trace (r x * L)) (hFromMatrix.symm.trans hFromScalar)
    change Matrix.trace (r x * (Ω x * e x)) = Matrix.trace (r x * (c • e x)) at hTr
    rw [Matrix.mul_smul, hre x hx, Matrix.trace_smul, hTraceQ, smul_eq_mul, mul_one] at hTr
    calc
      c = Matrix.trace (r x * (Ω x * e x)) := hTr.symm
      _ = Matrix.trace ((e x * r x) * Ω x) := by
        rw [← Matrix.mul_assoc (r x), Matrix.trace_mul_comm (r x * Ω x), ← Matrix.mul_assoc (e x)]
      _ = _ := by rw [her x hx]
  run_tac do liftM (recordBoundary "SAME_CURVATURE_COMMUTATOR_AND_LINE_CURL")
  refine ⟨hβ, fun x hx => ⟨hEigen x hx, hCurl x hx⟩, ?_⟩
  intro z hz hzNonzero eOut x hx i
  have hzDiff := diffAtOn hOpen hz hx
  have hNz := hzNonzero x hx
  have hDInv : dc i (fun y => (z y)⁻¹) x = -(dc i z x / (z x)^2) := by
    have h := congrArg (fun D : E2 →L[ℝ] ℂ => D (b i))
      ((hasDerivAt_inv hNz).comp_hasFDerivAt x hzDiff.hasFDerivAt).fderiv
    refine h.trans ?_
    change -((z x)^2)⁻¹ * dc i z x = -(dc i z x / (z x)^2)
    rw [neg_mul, div_eq_mul_inv, mul_comm ((z x)^2)⁻¹]
  have hProd : cov i eOut x = (z x)⁻¹ • cov i e x + dc i (fun y => (z y)⁻¹) x • e x :=
    hScalarCov x hx i (fun y => (z y)⁻¹) (hzDiff.inv hNz)
  have hCoeff : (z x)⁻¹ * β i x + -(dc i z x / (z x)^2) =
      (β i x - dc i z x / z x) * (z x)⁻¹ := by
    field_simp [hNz]
    ring
  rw [hProd, hEigen x hx i, hDInv, smul_smul, ← add_smul, hCoeff]
  exact (smul_smul _ _ _).symm




run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFirstLineCurvatureIsTheCurlOfItsDiskConnection
