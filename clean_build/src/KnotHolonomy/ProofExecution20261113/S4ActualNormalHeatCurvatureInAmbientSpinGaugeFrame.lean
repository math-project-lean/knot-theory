import KnotHolonomy.ProofExecution20261113.S4ActualGreatCircleSpinAndTangentTransport
import KnotHolonomy.ProofExecution20261113.S4SameNormalProjectedConnectionTrace
import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators ContDiff InnerProductSpace Manifold Pointwise Matrix ComplexConjugate Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualNormalHeatCurvatureInAmbientSpinGaugeFrame

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B724:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bd7ec0c78943_B724_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B724" then
    IO.FS.withFile "B724_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem diffAtOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) : DifferentiableAt ℝ f x :=
  ((hf x hx).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

private theorem directionalSmooth {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O) (v : X) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) O :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

private theorem directionalCommute {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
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
  exact ((hf x hx).contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp) v w

private theorem deriv_postcompose {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Y →L[ℝ] Z) {f : X → Y} {x v : X} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun t => A (f t)) x v = A (fderiv ℝ f x v) :=
  congrArg (fun L : X →L[ℝ] Z => L v) (A.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem deriv_bilinear {X Y Z V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Y →L[ℝ] Z →L[ℝ] V) {f : X → Y} {g : X → Z} {x v : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun t => B (f t) (g t)) x v =
      B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x) :=
  congrArg (fun L : X →L[ℝ] V => L v)
    (B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv

private theorem deriv_comp_apply {X U V W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    {f : X → V →L[ℂ] W} {g : X → U →L[ℂ] V} {x v : X} (z : U)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    (fderiv ℝ (fun t => (f t).comp (g t)) x v) z =
      f x (fderiv ℝ g x v z) + (fderiv ℝ f x v) (g x z) :=
  congrArg (fun L : U →L[ℂ] W => L z)
    (deriv_bilinear ((ContinuousLinearMap.compL ℂ U V W).bilinearRestrictScalars ℝ)
      (v := v) hf hg)

private theorem transport_curvature {X U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {O : Set X} (ho : IsOpen O) {n : Type*} (b : n → X)
    (Γ : n → X → U →L[ℂ] U) (L : n → X → V →L[ℂ] V) (J : X → U →L[ℂ] V)
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (Γ i) O) (hL : ∀ i, ContDiffOn ℝ ∞ (L i) O)
    (hJ : ContDiffOn ℝ ∞ J O)
    (hEq : ∀ i x, x ∈ O → ∀ z, fderiv ℝ J x (b i) z + L i x (J x z) = J x (Γ i x z))
    {x : X} (hx : x ∈ O) (i j : n) (z : U) :
    J x ((fderiv ℝ (Γ j) x (b i) - fderiv ℝ (Γ i) x (b j) + Γ i x * Γ j x -
      Γ j x * Γ i x) z) =
    (fderiv ℝ (L j) x (b i) - fderiv ℝ (L i) x (b j) + L i x * L j x -
      L j x * L i x) (J x z) := by
  set D := fun (i : n) (y : X) => fderiv ℝ J y (b i)
  have hMove (k : n) (w : U) : D k x w = J x (Γ k x w) - L k x (J x w) :=
    eq_sub_of_add_eq (hEq k x hx w)
  have hDiff (k l : n) :
      fderiv ℝ (D l) x (b k) z + (L l x (D k x z) + fderiv ℝ (L l) x (b k) (J x z)) =
        J x (fderiv ℝ (Γ l) x (b k) z) + D k x (Γ l x z) := by
    have he : (fun y => D l y + (L l y).comp (J y)) =ᶠ[𝓝 x]
        (fun y => (J y).comp (Γ l y)) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact ContinuousLinearMap.ext (hEq l y hy)
    have hProdL : DifferentiableAt ℝ (fun y => (L l y).comp (J y)) x :=
      (((ContinuousLinearMap.compL ℂ U V V).bilinearRestrictScalars ℝ).hasFDerivAt_of_bilinear
        (diffAtOn ho (hL l) hx).hasFDerivAt (diffAtOn ho hJ hx).hasFDerivAt).differentiableAt
    have hD : DifferentiableAt ℝ (D l) x :=
      diffAtOn ho (directionalSmooth ho hJ (b l)) hx
    have hSum :
        fderiv ℝ (fun y => D l y + (L l y).comp (J y)) x =
          fderiv ℝ (D l) x + fderiv ℝ (fun y => (L l y).comp (J y)) x :=
      fderiv_add hD hProdL
    have hd := congrArg (fun T : X →L[ℝ] (U →L[ℂ] V) => T (b k) z) (he.fderiv_eq (𝕜 := ℝ))
    rw [hSum] at hd
    simp only [add_apply] at hd
    rw [deriv_comp_apply z (diffAtOn ho (hL l) hx) (diffAtOn ho hJ hx),
      deriv_comp_apply z (diffAtOn ho hJ hx) (diffAtOn ho (hΓ l) hx)] at hd
    exact hd
  have hMix : fderiv ℝ (D j) x (b i) z = fderiv ℝ (D i) x (b j) z :=
    DFunLike.congr_fun (directionalCommute ho hJ hx (b i) (b j)) z
  have h1 := hDiff i j
  have h2 := hDiff j i
  rw [hMix, hMove i z, hMove i (Γ j x z), map_sub] at h1
  rw [hMove j z, hMove j (Γ i x z), map_sub] at h2
  rw [← sub_eq_zero] at h1 h2
  apply sub_eq_zero.mp
  simp only [add_apply, sub_apply,
    mul_apply_eq_comp, map_add, map_sub]
  calc
    _ =
      (fderiv ℝ (D i) x (b j) z +
          (L i x (J x (Γ j x z)) - L i x (L j x (J x z)) +
            fderiv ℝ (L i) x (b j) (J x z)) -
        (J x (fderiv ℝ (Γ i) x (b j) z) +
          (J x (Γ j x (Γ i x z)) - L j x (J x (Γ i x z))))) -
      (fderiv ℝ (D i) x (b j) z +
          (L j x (J x (Γ i x z)) - L j x (L i x (J x z)) +
            fderiv ℝ (L j) x (b i) (J x z)) -
        (J x (fderiv ℝ (Γ j) x (b i) z) +
          (J x (Γ i x (Γ j x z)) - L i x (J x (Γ j x z))))) := by abel
    _ = 0 := by rw [h1, h2]; simp

run_cmd recordBoundary "ACTUAL_MIXED_DERIVATIVE_AND_FRAME_PRODUCT_RULE"

private abbrev CMat (ι : Type*) := Matrix ι ι ℂ

private def matrixMul {ι : Type*} [Fintype ι] : CMat ι →L[ℝ] CMat ι →L[ℝ] CMat ι :=
  (LinearMap.mk₂ ℝ (fun A B : CMat ι => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private theorem clifford_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q U V : CMat ι) (hQ : Q * Q = 1) (hU : U * Q = -(Q * U)) :
    (Q * U) * (Q * V) = -(U * V) := by
  calc
    (Q * U) * (Q * V) = Q * (U * Q) * V := by simp only [mul_assoc]
    _ = _ := by rw [hU]; simp only [mul_neg, neg_mul, ← mul_assoc, hQ, one_mul]

private theorem half_clifford_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q U V : CMat ι) (hQ : Q * Q = 1) (hU : U * Q = -(Q * U)) :
    ((1 / 2 : ℂ) • (Q * U)) * ((1 / 2 : ℂ) • (Q * V)) =
      (-1 / 4 : ℂ) • (U * V) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, clifford_cross Q U V hQ hU,
    smul_neg, ← neg_smul]
  congr 1
  norm_num

private theorem spin_form_curvature {X n ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [DecidableEq ι]
    {O : Set X} (ho : IsOpen O) (b : n → X)
    (Q : X → CMat ι) (hQ : ContDiffOn ℝ ∞ Q O) (lS : n → X → CMat ι)
    (hForm : ∀ i x, x ∈ O → lS i x = (1 / 2 : ℂ) • (Q x * fderiv ℝ Q x (b i)))
    (hUnit : ∀ x ∈ O, Q x * Q x = 1)
    (hAC : ∀ i x, x ∈ O → fderiv ℝ Q x (b i) * Q x = -(Q x * fderiv ℝ Q x (b i))) :
    (∀ i, ContDiffOn ℝ ∞ (lS i) O) ∧
    ∀ x ∈ O, ∀ i j,
      fderiv ℝ (lS j) x (b i) - fderiv ℝ (lS i) x (b j) +
        lS i x * lS j x - lS j x * lS i x =
      (-1 / 4 : ℂ) • ((Q x * fderiv ℝ Q x (b i)) * (Q x * fderiv ℝ Q x (b j)) -
        (Q x * fderiv ℝ Q x (b j)) * (Q x * fderiv ℝ Q x (b i))) := by
  let U := fun (i : n) (x : X) => fderiv ℝ Q x (b i)
  have hU (i : n) : ContDiffOn ℝ ∞ (U i) O := directionalSmooth ho hQ (b i)
  have hMulSmooth i : ContDiffOn ℝ ∞ (fun x => Q x * U i x) O :=
    (matrixMul (ι := ι)).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hQ (hU i)
  refine ⟨fun i => (ContDiffOn.const_smul (1 / 2 : ℂ) (hMulSmooth i)).congr
    (fun x hx => hForm i x hx), ?_⟩
  intro x hx i j
  have dForm (k l : n) : fderiv ℝ (lS l) x (b k) =
      (1 / 2 : ℂ) • (Q x * fderiv ℝ (U l) x (b k) + U k x * U l x) := by
    have he : lS l =ᶠ[𝓝 x] (fun y => (1 / 2 : ℂ) • (Q y * U l y)) := by
      filter_upwards [ho.mem_nhds hx] with y hy using hForm l y hy
    have hScale :
        fderiv ℝ (fun y => (1 / 2 : ℂ) • (Q y * U l y)) x =
          (1 / 2 : ℂ) • fderiv ℝ (fun y => Q y * U l y) x :=
      fderiv_const_smul (diffAtOn ho (hMulSmooth l) hx) (1 / 2 : ℂ)
    rw [he.fderiv_eq (𝕜 := ℝ), hScale]
    change (1 / 2 : ℂ) • fderiv ℝ (fun y => matrixMul (Q y) (U l y)) x (b k) = _
    exact congrArg (fun C : CMat ι => (1 / 2 : ℂ) • C)
      (deriv_bilinear (matrixMul (ι := ι)) (f := Q) (g := U l) (v := b k)
        (diffAtOn ho hQ hx) (diffAtOn ho (hU l) hx))
  have hMix : fderiv ℝ (U j) x (b i) = fderiv ℝ (U i) x (b j) :=
    directionalCommute ho hQ hx (b i) (b j)
  change _ = (-1 / 4 : ℂ) • ((Q x * U i x) * (Q x * U j x) - (Q x * U j x) * (Q x * U i x))
  rw [dForm i j, dForm j i, hMix, hForm i x hx, hForm j x hx]
  change (1 / 2 : ℂ) • (Q x * fderiv ℝ (U i) x (b j) + U i x * U j x) -
      (1 / 2 : ℂ) • (Q x * fderiv ℝ (U i) x (b j) + U j x * U i x) +
      (1 / 2 : ℂ) • (Q x * U i x) * ((1 / 2 : ℂ) • (Q x * U j x)) -
      (1 / 2 : ℂ) • (Q x * U j x) * ((1 / 2 : ℂ) • (Q x * U i x)) = _
  rw [half_clifford_cross (Q x) (U i x) (U j x) (hUnit x hx) (hAC i x hx),
    half_clifford_cross (Q x) (U j x) (U i x) (hUnit x hx) (hAC j x hx),
    clifford_cross (Q x) (U i x) (U j x) (hUnit x hx) (hAC i x hx),
    clifford_cross (Q x) (U j x) (U i x) (hUnit x hx) (hAC j x hx)]
  (module)

private def leftSlot {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] :
    CMat ι →L[ℝ] CMat (ι × κ) :=
  ((Matrix.kroneckerBilinear (R := ℝ)).flip (1 : CMat κ)).toContinuousLinearMap

private def rightSlot {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] :
    CMat κ →L[ℝ] CMat (ι × κ) :=
  ((Matrix.kroneckerBilinear (R := ℝ)) (1 : CMat ι)).toContinuousLinearMap

private theorem slot_commutator {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A B : CMat ι) (P Q : CMat κ) :
    (leftSlot A + rightSlot P) * (leftSlot B + rightSlot Q) -
      (leftSlot B + rightSlot Q) * (leftSlot A + rightSlot P) =
        (leftSlot (A * B) - leftSlot (B * A) : CMat (ι × κ)) +
          (rightSlot (P * Q) - rightSlot (Q * P)) := by
  change (Matrix.kronecker A (1 : CMat κ) + Matrix.kronecker (1 : CMat ι) P) *
        (Matrix.kronecker B (1 : CMat κ) + Matrix.kronecker (1 : CMat ι) Q) -
      (Matrix.kronecker B (1 : CMat κ) + Matrix.kronecker (1 : CMat ι) Q) *
        (Matrix.kronecker A (1 : CMat κ) + Matrix.kronecker (1 : CMat ι) P) =
      (Matrix.kronecker (A * B) (1 : CMat κ) - Matrix.kronecker (B * A) (1 : CMat κ)) +
        (Matrix.kronecker (1 : CMat ι) (P * Q) - Matrix.kronecker (1 : CMat ι) (Q * P))
  simp only [mul_add, add_mul, Matrix.kronecker, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  abel

private theorem split_matrix_curvature {X n ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {O : Set X} (ho : IsOpen O) (b : n → X) (s : n → X → CMat ι) (g : n → X → CMat κ)
    (hs : ∀ i, ContDiffOn ℝ ∞ (s i) O) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) O) :
    let L := fun i x => (leftSlot (s i x) + rightSlot (g i x) : CMat (ι × κ))
    (∀ i, ContDiffOn ℝ ∞ (L i) O) ∧
    ∀ x ∈ O, ∀ i j,
      fderiv ℝ (L j) x (b i) - fderiv ℝ (L i) x (b j) +
          L i x * L j x - L j x * L i x =
        leftSlot (fderiv ℝ (s j) x (b i) - fderiv ℝ (s i) x (b j) +
          s i x * s j x - s j x * s i x) +
        rightSlot (fderiv ℝ (g j) x (b i) - fderiv ℝ (g i) x (b j) +
          g i x * g j x - g j x * g i x) := by
  intro L
  let B := (leftSlot : CMat ι →L[ℝ] CMat (ι × κ))
  let C := (rightSlot : CMat κ →L[ℝ] CMat (ι × κ))
  have hS j : ContDiffOn ℝ ∞ (fun y => B (s j y)) O := B.contDiff.comp_contDiffOn (hs j)
  have hG j : ContDiffOn ℝ ∞ (fun y => C (g j y)) O := C.contDiff.comp_contDiffOn (hg j)
  refine ⟨fun i => (hS i).add (hG i), ?_⟩
  intro x hx i j
  have hDiff k l : fderiv ℝ (L l) x (b k) =
      B (fderiv ℝ (s l) x (b k)) + C (fderiv ℝ (g l) x (b k)) := by
    change fderiv ℝ (fun y => B (s l y) + C (g l y)) x (b k) = _
    have hAdd :
        fderiv ℝ (fun y => B (s l y) + C (g l y)) x =
          fderiv ℝ (fun y => B (s l y)) x + fderiv ℝ (fun y => C (g l y)) x :=
      fderiv_add (diffAtOn ho (hS l) hx) (diffAtOn ho (hG l) hx)
    rw [hAdd, add_apply]
    exact congrArg₂ (· + ·)
      (deriv_postcompose B (f := s l) (v := b k) (diffAtOn ho (hs l) hx))
      (deriv_postcompose C (f := g l) (v := b k) (diffAtOn ho (hg l) hx))
  have hc : L i x * L j x - L j x * L i x =
      (B (s i x * s j x) - B (s j x * s i x)) +
        (C (g i x * g j x) - C (g j x * g i x)) :=
    slot_commutator (s i x) (s j x) (g i x) (g j x)
  rw [hDiff i j, hDiff j i, add_sub_assoc, hc]
  change _ = B _ + C _
  simp only [map_add, map_sub]
  abel

private def matrixAction {ι : Type*} [Fintype ι] [DecidableEq ι] :
    CMat ι →L[ℝ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
  let T : CMat ι →ₗ[ℝ] _ := ((LinearMap.toContinuousLinearMap :
      (EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) ≃ₗ[ℂ]
        (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)).toLinearMap.comp
      (Matrix.toEuclideanLin :
        CMat ι ≃ₗ[ℂ] EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toLinearMap).restrictScalars ℝ
  T.toContinuousLinearMap

private theorem matrixAction_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : CMat ι) :
    matrixAction (A * B) = matrixAction A * matrixAction B := by
  apply ContinuousLinearMap.ext
  intro z
  change Matrix.toEuclideanLin (A * B) z = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B z)
  exact DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 A B) z

private theorem matrix_transport_curvature {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
    {O : Set X} (ho : IsOpen O) {n ι : Type*} [Fintype ι] [DecidableEq ι] (b : n → X)
    (Γ : n → X → U →L[ℂ] U) (M : n → X → CMat ι) (J : X → U →L[ℂ] EuclideanSpace ℂ ι)
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (Γ i) O) (hM : ∀ i, ContDiffOn ℝ ∞ (M i) O)
    (hJ : ContDiffOn ℝ ∞ J O)
    (hEq : ∀ i x, x ∈ O → ∀ z, fderiv ℝ J x (b i) z +
      Matrix.toEuclideanLin (M i x) (J x z) = J x (Γ i x z))
    {x : X} (hx : x ∈ O) (i j : n) (z : U) :
    J x ((fderiv ℝ (Γ j) x (b i) - fderiv ℝ (Γ i) x (b j) + Γ i x * Γ j x -
      Γ j x * Γ i x) z) =
      Matrix.toEuclideanLin
        (fderiv ℝ (M j) x (b i) - fderiv ℝ (M i) x (b j) + M i x * M j x - M j x * M i x)
        (J x z) := by
  let L := fun i y => matrixAction (M i y)
  have hL k : ContDiffOn ℝ ∞ (L k) O :=
    (matrixAction (ι := ι)).contDiff.comp_contDiffOn (hM k)
  have hProto := transport_curvature ho b Γ L J hΓ hL hJ hEq hx i j z
  have hd k l : fderiv ℝ (L l) x (b k) = matrixAction (fderiv ℝ (M l) x (b k)) :=
    deriv_postcompose matrixAction (diffAtOn ho (hM l) hx)
  have hAction :
      matrixAction (fderiv ℝ (M j) x (b i) - fderiv ℝ (M i) x (b j) + M i x * M j x -
        M j x * M i x) =
      fderiv ℝ (L j) x (b i) - fderiv ℝ (L i) x (b j) + L i x * L j x - L j x * L i x := by
    rw [hd i j, hd j i]
    simp only [map_sub, map_add, matrixAction_mul]
    rfl
  exact hProto.trans (DFunLike.congr_fun hAction (J x z)).symm

private theorem tangent_to_unit_sphere {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : X → Y) (hunit : ∀ x, ‖f x‖ = 1) {x : X} (hf : DifferentiableAt ℝ f x) (v : X) :
    inner ℝ (f x) (fderiv ℝ f x v) = 0 := by
  have hd := (hasStrictFDerivAt_norm_sq (f x)).hasFDerivAt.comp x hf.hasFDerivAt
  have he : (fun y => ‖f y‖ ^ 2) = fun _ => (1 : ℝ) := by funext y; rw [hunit y, one_pow]
  have h := hd.fderiv
  change fderiv ℝ (fun y => ‖f y‖ ^ 2) x = _ at h
  rw [he, fderiv_const_apply] at h
  have hv := DFunLike.congr_fun h v
  have hsum : (0 : ℝ) = inner ℝ (f x) (fderiv ℝ f x v) +
      inner ℝ (f x) (fderiv ℝ f x v) := by
    simpa only [zero_apply, ContinuousLinearMap.comp_apply, two_smul, add_apply, innerSL_apply_apply] using hv
  linarith

run_cmd recordBoundary "KRONECKER_SLOTS_AND_COMPLEX_CLM_REAL_DIFFERENTIATION"

private def gammaLinear : E5 →ₗ[ℝ] S4AmbientClifford.M where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

private def gammaCLM : E5 →L[ℝ] S4AmbientClifford.M := gammaLinear.toContinuousLinearMap

private theorem polar_clifford (x y : E5) :
    S4AmbientClifford.G x * S4AmbientClifford.G y +
        S4AmbientClifford.G y * S4AmbientClifford.G x =
      ((2 : ℂ) * (inner ℝ x y : ℂ)) • (1 : S4AmbientClifford.M) := by
  have h := S4AmbientClifford.ambient_clifford.1 x y
  simpa [PiLp.inner_apply, Real.inner_apply, map_sum, mul_comm] using h

run_cmd recordBoundary "ORIGINAL_AMBIENT_CLIFFORD_LINEAR_VALUES"

theorem the_same_actual_normal_curvature_has_its_spin_and_fundamental_blocks :
  let F₈ := EuclideanSpace ℂ (Fin 8);
  let I := (Fin 2 ⊕ Fin 2) × Fin 2;
  let H := EuclideanSpace ℂ I;
  let M := S4AmbientClifford.M;
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let W := Matrix I I ℂ;
  let G := S4AmbientClifford.G;
  let b := S4StereographicMetric.basis;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a : S4) (O : Set E4) (q : E4 → S4),
    IsOpen O → ContDiffOn ℝ ∞ (fun x : E4 => (q x : E5)) O →
  let u := fun (i : Fin 4) (x : E4) => fderiv ℝ (fun y : E4 => (q y : E5)) x (b i);
  let v := fun (i : Fin 4) (x : E4) => S4NativeProjectedConnection.tangentProjection (q x) (u i x);
  let c := fun (i : Fin 4) (x : E4) => S4NativeClifford.nativeClifford (q x) (v i x);
  let lambdaS := fun (i : Fin 4) (x : E4) => S4GrassmannConnection.connectionForm (q x) (v i x);
  let lambdaG := fun (i : Fin 4) (x : E4) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q x) (v i x);
  let Lambda := fun (i : Fin 4) (x : E4) =>
    Matrix.kronecker (lambdaS i x) (1 : K) + Matrix.kronecker (1 : M) (lambdaG i x);
  let dS := fun (i : Fin 4) (f : E4 → M) (x : E4) => fderiv ℝ f x (b i);
  let dG := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
  let dW := fun (i : Fin 4) (f : E4 → W) (x : E4) => fderiv ℝ f x (b i);
  let Ωs := fun (i j : Fin 4) (x : E4) =>
    dS i (lambdaS j) x - dS j (lambdaS i) x + lambdaS i x * lambdaS j x - lambdaS j x * lambdaS i x;
  let F := fun (i j : Fin 4) (x : E4) =>
    dG i (lambdaG j) x - dG j (lambdaG i) x + lambdaG i x * lambdaG j x - lambdaG j x * lambdaG i x;
  let OmegaLambda := fun (i j : Fin 4) (x : E4) =>
    dW i (Lambda j) x - dW j (Lambda i) x + Lambda i x * Lambda j x - Lambda j x * Lambda i x;
    (∀ i, ContDiffOn ℝ ∞ (lambdaG i) O) →
  ∀ (Γ : Fin 4 → E4 → F₈ →L[ℂ] F₈) (J : E4 → F₈ →L[ℂ] H),
    (∀ i, ContDiffOn ℝ ∞ (Γ i) O) → ContDiffOn ℝ ∞ J O →
    (∀ i x, x ∈ O → ∀ z : F₈,
      (fderiv ℝ J x (b i)) z + Matrix.toEuclideanLin (Lambda i x) (J x z) =
        J x (Γ i x z)) →
  let dΓ := fun (i : Fin 4) (f : E4 → F₈ →L[ℂ] F₈) (x : E4) => fderiv ℝ f x (b i);
  let ΩΓ := fun (i j : Fin 4) (x : E4) =>
    dΓ i (Γ j) x - dΓ j (Γ i) x + Γ i x * Γ j x - Γ j x * Γ i x;
    (∀ x ∈ O, ∀ i j : Fin 4,
      S4OutwardNativeOrientation.ambientColumn (q x) (v i x) = u i x ∧
      Ωs i j x = (-1 / 4 : ℂ) • (c i x * c j x - c j x * c i x) ∧
      F i j x = -F j i x ∧
      OmegaLambda i j x = Matrix.kronecker (Ωs i j x) (1 : K) +
        Matrix.kronecker (1 : M) (F i j x) ∧
      ∀ z : F₈, J x (ΩΓ i j x z) = Matrix.toEuclideanLin (OmegaLambda i j x) (J x z)) ∧
    ∀ x ∈ O,
      (∀ i j, S4StereographicMetric.roundInner (q x) (v i x) (v j x) = if i = j then 1 else 0) →
      ∀ i j : Fin 4,
        OmegaLambda i j x = (if i = j then (0 : W) else
          (-1 / 2 : ℂ) • Matrix.kronecker (c i x * c j x) (1 : K)) +
          Matrix.kronecker (1 : M) (F i j x) := by
  intro F₈ I H M K W G b E A a O q hOpen hq u v c lambdaS lambdaG Lambda dS dG dW Ωs F
    OmegaLambda hGauge Γ J hΓ hJ hEq dΓ ΩΓ
  have hUnit (x : E4) : ‖(q x : E5)‖ = 1 := mem_sphere_zero_iff_norm.mp (q x).property
  have hOrth (i : Fin 4) (x : E4) (hx : x ∈ O) : inner ℝ (q x : E5) (u i x) = 0 :=
    tangent_to_unit_sphere (fun y => (q y : E5)) hUnit (diffAtOn hOpen hq hx) (b i)
  have hColumn (i : Fin 4) (x : E4) (hx : x ∈ O) :
      S4OutwardNativeOrientation.ambientColumn (q x) (v i x) = u i x := by
    change S4OutwardNativeOrientation.ambientColumn (q x)
      (S4NativeProjectedConnection.tangentProjection (q x) (u i x)) = u i x
    rw [S4NativeProjectedConnection.projection_values.1, hOrth i x hx, zero_smul, sub_zero]
  run_tac do liftM (recordBoundary "ACTUAL_TANGENT_PROJECTION_OF_THE_UNIT_SPHERE_JET")
  let Q : E4 → M := fun x => gammaCLM (q x : E5)
  have hQ : ContDiffOn ℝ ∞ Q O := gammaCLM.contDiff.comp_contDiffOn hq
  have hDQ (i : Fin 4) (x : E4) (hx : x ∈ O) :
      fderiv ℝ Q x (b i) = G (u i x) :=
    deriv_postcompose gammaCLM (diffAtOn hOpen hq hx)
  have hC (i : Fin 4) (x : E4) (hx : x ∈ O) : c i x = Q x * fderiv ℝ Q x (b i) := by
    change S4NativeClifford.nativeClifford (q x) (v i x) = _
    rw [S4NativeClifford.nativeClifford_full_value]
    change G (q x : E5) * G (S4OutwardNativeOrientation.ambientColumn (q x) (v i x)) = _
    calc
      _ = G (q x : E5) * G (u i x) :=
        congrArg (fun z : E5 => G (q x : E5) * G z) (hColumn i x hx)
      _ = _ := congrArg (fun z : M => Q x * z) (hDQ i x hx).symm
  have hLambdaS (i : Fin 4) (x : E4) (hx : x ∈ O) :
      lambdaS i x = (1 / 2 : ℂ) • (Q x * fderiv ℝ Q x (b i)) :=
    congrArg (fun T : M => (1 / 2 : ℂ) • T) (hC i x hx)
  have hSquare (x : E4) (_ : x ∈ O) : Q x * Q x = 1 :=
    (S4AmbientClifford.ambient_clifford.2.2 (q x)).1
  have hAC (i : Fin 4) (x : E4) (hx : x ∈ O) :
      fderiv ℝ Q x (b i) * Q x = -(Q x * fderiv ℝ Q x (b i)) := by
    rw [hDQ i x hx]
    change G (u i x) * G (q x : E5) = -(G (q x : E5) * G (u i x))
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm, polar_clifford, hOrth i x hx]
    simp
  have hSC := spin_form_curvature hOpen (fun i : Fin 4 => b i) Q hQ lambdaS hLambdaS hSquare hAC
  have hSpin (x : E4) (hx : x ∈ O) (i j : Fin 4) :
      Ωs i j x = (-1 / 4 : ℂ) • (c i x * c j x - c j x * c i x) := by
    have hs := hSC.2 x hx i j
    change Ωs i j x = (-1 / 4 : ℂ) • ((Q x * fderiv ℝ Q x (b i)) *
      (Q x * fderiv ℝ Q x (b j)) - (Q x * fderiv ℝ Q x (b j)) * (Q x * fderiv ℝ Q x (b i))) at hs
    rw [← hC i x hx, ← hC j x hx] at hs
    exact hs
  run_tac do liftM (recordBoundary "HALF_GRASSMANN_AND_THE_ACTUAL_SPIN_CURVATURE")
  have hGaugeSkew (x : E4) (i j : Fin 4) : F i j x = -F j i x := by
    change dG i (lambdaG j) x - dG j (lambdaG i) x +
        lambdaG i x * lambdaG j x - lambdaG j x * lambdaG i x =
      -(dG j (lambdaG i) x - dG i (lambdaG j) x +
        lambdaG j x * lambdaG i x - lambdaG i x * lambdaG j x)
    abel
  have hSplit := split_matrix_curvature hOpen (fun i : Fin 4 => b i) lambdaS lambdaG hSC.1 hGauge
  have hLambda (i : Fin 4) : ContDiffOn ℝ ∞ (Lambda i) O := hSplit.1 i
  have hSum (x : E4) (hx : x ∈ O) (i j : Fin 4) :
      OmegaLambda i j x = Matrix.kronecker (Ωs i j x) (1 : K) +
        Matrix.kronecker (1 : M) (F i j x) :=
    hSplit.2 x hx i j
  run_tac do liftM (recordBoundary "ACTUAL_CARTAN_BLOCK_AND_KRONECKER_SUM")
  have hTransport (x : E4) (hx : x ∈ O) (i j : Fin 4) (z : F₈) :
      J x (ΩΓ i j x z) = Matrix.toEuclideanLin (OmegaLambda i j x) (J x z) :=
    matrix_transport_curvature hOpen (fun i : Fin 4 => b i) Γ Lambda J hΓ hLambda hJ hEq hx i j z
  run_tac do liftM (recordBoundary "SAME_J_INTERTWINES_THE_TWO_CURVATURES")
  refine ⟨fun x hx i j => ⟨hColumn i x hx, hSpin x hx i j, hGaugeSkew x i j,
    hSum x hx i j, hTransport x hx i j⟩, ?_⟩
  intro x hx hOrtho i j
  rw [hSum x hx i j]
  have hEntry :
      Matrix.kronecker (Ωs i j x) (1 : K) =
        if i = j then (0 : W) else (-1 / 2 : ℂ) • Matrix.kronecker (c i x * c j x) (1 : K) := by
    by_cases hij : i = j
    · subst j
      have hz : Ωs i i x = 0 := by rw [hSpin x hx i i, sub_self, smul_zero]
      rw [ite_eq_left rfl, hz]
      exact Matrix.zero_kronecker (1 : K)
    · have hzero : c i x * c j x + c j x * c i x = 0 := by
        have h := (S4NativeClifford.native_clifford_contract.2.1 (q x) (v i x) (v j x)).1
        rw [hOrtho i j, ite_eq_right hij] at h
        simpa using h
      have hneg : c j x * c i x = -(c i x * c j x) :=
        eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hzero)
      have hhalf : Ωs i j x = (-1 / 2 : ℂ) • (c i x * c j x) := by
        rw [hSpin x hx i j, hneg, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
        norm_num
      rw [ite_eq_right hij, hhalf]
      exact Matrix.smul_kronecker (-1 / 2 : ℂ) (c i x * c j x) (1 : K)
  exact congrArg (fun T : W => T + Matrix.kronecker (1 : M) (F i j x)) hEntry

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualNormalHeatCurvatureInAmbientSpinGaugeFrame
