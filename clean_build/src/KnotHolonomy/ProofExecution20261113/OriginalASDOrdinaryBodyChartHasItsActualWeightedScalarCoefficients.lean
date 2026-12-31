import KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyChartHasItsActualWeightedScalarCoefficients

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1222:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_add719f10f8f_B1222_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open scoped Matrix InnerProductSpace

private abbrev V4 := Model 4
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Ix (r k : ℕ) := TensorHSReadout.Index 4 r k
private abbrev W (r k : ℕ) := EuclideanSpace ℝ (Ix r k)

private def e (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)

private def matrixLift {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] :
    Matrix J I ℝ →ₗ[ℝ] (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J) where
  toFun m := (Matrix.toEuclideanLin m).toContinuousLinearMap
  map_add' m n := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun (f : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J) => f v)
      (Matrix.toEuclideanLin.map_add m n)
  map_smul' a m := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun (f : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J) => f v)
      (Matrix.toEuclideanLin.map_smul a m)

private theorem matrixLift_apply {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (m : Matrix J I ℝ) (v : EuclideanSpace ℝ I) :
    matrixLift m v = WithLp.toLp 2 (m.mulVec v.ofLp) := rfl

private theorem matrixLift_smooth {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {U : Set V4} {m : V4 → Matrix J I ℝ}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun z => m z i j) U) :
    ContDiffOn ℝ ∞ (fun z => matrixLift (m z)) U := by
  have hm : ContDiffOn ℝ ∞ m U :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (h i))
  exact (matrixLift (I := I) (J := J)).toContinuousLinearMap.contDiff.comp_contDiffOn hm

private def negTrace (r : ℕ) : W r 2 →L[ℝ] W r 0 :=
  (show W r 2 →ₗ[ℝ] W r 0 from
    { toFun := fun v => WithLp.toLp 2 (fun j : Ix r 0 => -(∑ l : Fin 4, v (![l,l], j.2)))
      map_add' := by
        intro v w
        apply PiLp.ext
        intro j
        change -(∑ l : Fin 4, (v (![l,l], j.2) + w (![l,l], j.2))) =
          -(∑ l : Fin 4, v (![l,l], j.2)) + -(∑ l : Fin 4, w (![l,l], j.2))
        rw [Finset.sum_add_distrib, neg_add]
      map_smul' := by
        intro a v
        apply PiLp.ext
        intro j
        change -(∑ l : Fin 4, a * v (![l,l], j.2)) = a * -(∑ l : Fin 4, v (![l,l], j.2))
        rw [← Finset.mul_sum, mul_neg] }).toContinuousLinearMap

private theorem negTrace_value (r : ℕ) (v : W r 2) :
    negTrace r v = WithLp.toLp 2 (fun j : Ix r 0 => -(∑ l : Fin 4, v (![l,l], j.2))) := rfl

private def leadingMatrix (r p : ℕ) (C : Fin 4 → ℝ) : Matrix (Ix r (p + 1)) (Ix r p) ℝ :=
  fun γ δ => if δ = (Fin.tail γ.1, γ.2) then C (γ.1 0) else 0

private theorem leadingMatrix_apply (r p : ℕ) (C : Fin 4 → ℝ) (v : W r p)
    (γ : Ix r (p + 1)) :
    matrixLift (leadingMatrix r p C) v γ = C (γ.1 0) * v (Fin.tail γ.1, γ.2) := by
  classical
  rw [matrixLift_apply]
  change (∑ δ : Ix r p, (if δ = (Fin.tail γ.1, γ.2) then C (γ.1 0) else 0) * v δ) = _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem leading_trace (r : ℕ) (C D : Fin 4 → ℝ) (v : W r 0) :
    negTrace r (matrixLift (leadingMatrix r 1 C) (matrixLift (leadingMatrix r 0 D) v)) =
      -(∑ l : Fin 4, C l * D l) • v := by
  apply PiLp.ext
  intro j
  rw [negTrace_value]
  change -(∑ l : Fin 4, matrixLift (leadingMatrix r 1 C)
      (matrixLift (leadingMatrix r 0 D) v) ((![l,l] : Fin 2 → Fin 4), j.2)) =
    (-(∑ l : Fin 4, C l * D l)) * v j
  rw [neg_mul, Finset.sum_mul]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro l _
  rw [leadingMatrix_apply, leadingMatrix_apply]
  have h0 : (Fin.tail (Fin.tail (![l,l] : Fin 2 → Fin 4)), j.2) = j :=
    Prod.ext (Subsingleton.elim _ _) rfl
  rw [h0]
  exact (mul_assoc _ _ _).symm

private theorem orthogonal_rows_gram_positive (F A : Mat4)
    (h : ∀ i j, VaryingMetricGramSchmidt.metricPair A
      (WithLp.toLp 2 (F i)) (WithLp.toLp 2 (F j)) = if i = j then 1 else 0) :
    Matrix.PosDef ((fun i j => ∑ l : Fin 4, F l i * F l j) : Mat4) := by
  have hEq : F * A * F.transpose = 1 := by
    ext i j
    rw [Matrix.one_apply, ← h i j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, VaryingMetricGramSchmidt.metricPair,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hDet : F.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hEq
    rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hK : (fun i j => ∑ l : Fin 4, F l i * F l j : Mat4) = F.transpose * F := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hK, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.conjTranspose_mul_self F (Matrix.mulVec_injective_of_det_ne_zero hDet)

run_cmd recordBoundary "FINITE_MATRIX_LIFT_TRACE_AND_POSITIVE_NATIVE_GRAM"

section LocalCalculus

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private abbrev part {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : V4 → F) (z : V4) : F := fderiv ℝ f z (e i)

private theorem smooth_to_differentiable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} (hU : IsOpen U) {f : V4 → F} (hf : ContDiffOn ℝ ∞ f U)
    {z : V4} (hz : z ∈ U) : DifferentiableAt ℝ f z :=
  ((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

private theorem part_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} (hU : IsOpen U) {f : V4 → F} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (part i f) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  exact hD.clm_apply contDiffOn_const

private def firstOrder (A : Fin 4 → V4 → X →L[ℝ] Y) (B : V4 → X →L[ℝ] Y)
    (f : V4 → X) (z : V4) : Y :=
  (∑ j, A j z (part j f z)) + B z (f z)

private theorem firstOrder_congr (A : Fin 4 → V4 → X →L[ℝ] Y)
    (B : V4 → X →L[ℝ] Y) {f g : V4 → X} {U : Set V4} (hU : IsOpen U)
    (h : EqOn f g U) : EqOn (firstOrder A B f) (firstOrder A B g) U := by
  intro z hz
  have hGerm : f =ᶠ[𝓝 z] g := Filter.mem_of_superset (hU.mem_nhds hz) (fun _ hx => h hx)
  have hDeriv := hGerm.fderiv_eq (𝕜 := ℝ)
  simp only [firstOrder, part, hDeriv, hGerm.eq_of_nhds]

private def weightedPrincipal (w : V4 → ℝ) (A : Fin 4 → V4 → X →L[ℝ] Y)
    (i : Fin 4) (z : V4) : X →L[ℝ] Y := w z • A i z

private def weightedZero (w : V4 → ℝ) (A : Fin 4 → V4 → X →L[ℝ] Y)
    (B : V4 → X →L[ℝ] Y) (z : V4) : X →L[ℝ] Y :=
  (∑ i, part i w z • A i z) + w z • B z

private theorem weighted_firstOrder {w : V4 → ℝ} {f : V4 → X} {z : V4}
    (hw : DifferentiableAt ℝ w z) (hf : DifferentiableAt ℝ f z)
    (A : Fin 4 → V4 → X →L[ℝ] Y) (B : V4 → X →L[ℝ] Y) :
    firstOrder A B (fun x => w x • f x) z =
      firstOrder (weightedPrincipal w A) (weightedZero w A B) f z := by
  have dp (j : Fin 4) : part j (fun y => w y • f y) z =
      w z • part j f z + part j w z • f z := by
    simp only [part, fderiv_fun_smul hw hf, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply]
  simp only [firstOrder, dp, weightedPrincipal, weightedZero, map_add, map_smul,
    add_apply, sum_apply,
    smul_apply, Finset.sum_add_distrib]
  abel

private theorem firstOrder_partial {U : Set V4} (hU : IsOpen U)
    {A : Fin 4 → V4 → X →L[ℝ] Y} {B : V4 → X →L[ℝ] Y}
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    {f : V4 → X} (hf : ContDiffOn ℝ ∞ f U)
    {z : V4} (hz : z ∈ U) (i : Fin 4) :
    part i (firstOrder A B f) z =
      (∑ j, (A j z (part i (part j f) z) + part i (A j) z (part j f z))) +
      (B z (part i f z) + part i B z (f z)) := by
  have ha (j : Fin 4) := smooth_to_differentiable hU (hA j) hz
  have hb := smooth_to_differentiable hU hB hz
  have hDiff := smooth_to_differentiable hU hf hz
  have hd (j : Fin 4) := smooth_to_differentiable hU (part_smooth hU hf j) hz
  have hTerm (j : Fin 4) : DifferentiableAt ℝ (fun x => A j x (part j f x)) z :=
    (ha j).clm_apply (hd j)
  have hSum : DifferentiableAt ℝ (fun x => ∑ j, A j x (part j f x)) z :=
    DifferentiableAt.fun_sum (fun j _ => hTerm j)
  have hDerivSum :
      fderiv ℝ (fun x => ∑ j, A j x (part j f x)) z =
        ∑ j, fderiv ℝ (fun x => A j x (part j f x)) z :=
    fderiv_fun_sum (fun j _ => hTerm j)
  have hTermDeriv (j : Fin 4) :
      fderiv ℝ (fun x => A j x (part j f x)) z =
        (A j z).comp (fderiv ℝ (part j f) z) + (fderiv ℝ (A j) z).flip (part j f z) :=
    fderiv_clm_apply (ha j) (hd j)
  change (fderiv ℝ (fun x => (∑ j, A j x (part j f x)) + B x (f x)) z) (e i) = _
  rw [fderiv_fun_add hSum (hb.clm_apply hDiff), hDerivSum]
  simp only [part, hTermDeriv, fderiv_clm_apply hb hDiff, add_apply,
    sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

private def secondLower (P : Fin 4 → V4 → Y →L[ℝ] Z) (Q : V4 → Y →L[ℝ] Z)
    (A : Fin 4 → V4 → X →L[ℝ] Y) (B : V4 → X →L[ℝ] Y) (j : Fin 4) (z : V4) :
    X →L[ℝ] Z :=
  (∑ i, (P i z).comp (part i (A j) z)) + (P j z).comp (B z) + (Q z).comp (A j z)

private def secondZero (P : Fin 4 → V4 → Y →L[ℝ] Z) (Q : V4 → Y →L[ℝ] Z)
    (B : V4 → X →L[ℝ] Y) (z : V4) : X →L[ℝ] Z :=
  (∑ i, (P i z).comp (part i B z)) + (Q z).comp (B z)

private theorem secondOrder_expansion {U : Set V4} (hU : IsOpen U)
    (P : Fin 4 → V4 → Y →L[ℝ] Z) (Q : V4 → Y →L[ℝ] Z)
    {A : Fin 4 → V4 → X →L[ℝ] Y} {B : V4 → X →L[ℝ] Y}
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    {f : V4 → X} (hf : ContDiffOn ℝ ∞ f U) {z : V4} (hz : z ∈ U) :
    firstOrder P Q (firstOrder A B f) z =
      (∑ i, ∑ j, P i z (A j z (part i (part j f) z))) +
      (∑ j, secondLower P Q A B j z (part j f z)) +
      secondZero P Q B z (f z) := by
  have hD (i : Fin 4) := firstOrder_partial hU hA hB hf hz i
  have hSwap : (∑ i, ∑ j, P i z (part i (A j) z (part j f z))) =
      ∑ j, ∑ i, P i z (part i (A j) z (part j f z)) := Finset.sum_comm
  change (∑ i, P i z (part i (firstOrder A B f) z)) + Q z (firstOrder A B f z) = _
  simp only [hD]
  simp only [map_add, map_sum, secondLower, secondZero, add_apply,
    sum_apply, ContinuousLinearMap.comp_apply, Finset.sum_add_distrib,
    firstOrder]
  rw [hSwap]
  abel

private theorem weighted_second_expansion {U : Set V4} (hU : IsOpen U)
    {w : V4 → ℝ} (hw : ContDiffOn ℝ ∞ w U) (hPos : ∀ z ∈ U, 0 < w z)
    (P0 : Fin 4 → V4 → X →L[ℝ] Y) (Q0 : V4 → X →L[ℝ] Y)
    (P1 : Fin 4 → V4 → Y →L[ℝ] Z) (Q1 : V4 → Y →L[ℝ] Z)
    (hP0 : ∀ i, ContDiffOn ℝ ∞ (P0 i) U) (hQ0 : ContDiffOn ℝ ∞ Q0 U)
    (hP1 : ∀ i, ContDiffOn ℝ ∞ (P1 i) U) (hQ1 : ContDiffOn ℝ ∞ Q1 U)
    (τ : Z →L[ℝ] X) (K : V4 → Mat4)
    (hPrincipal : ∀ i j z (v : X), τ (P1 i z (P0 j z v)) = -(K z i j • v)) :
    ∃ (lower : Fin 4 → V4 → X →L[ℝ] X) (zero : V4 → X →L[ℝ] X),
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      ∀ (f : V4 → X), ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
        (w z)⁻¹ • τ (firstOrder P1 Q1 (firstOrder P0 Q0 (fun x => w x • f x)) z) =
          -(∑ i, ∑ j, K z i j • part i (part j f) z) +
          (∑ i, lower i z (part i f z)) + zero z (f z) := by
  let A := weightedPrincipal w P0
  let B := weightedZero w P0 Q0
  have hA (j : Fin 4) : ContDiffOn ℝ ∞ (A j) U := hw.smul (hP0 j)
  have hB : ContDiffOn ℝ ∞ B U := by
    apply ContDiffOn.add _ (hw.smul hQ0)
    exact ContDiffOn.sum (fun i _ => (part_smooth hU hw i).smul (hP0 i))
  let lower := fun j z => (w z)⁻¹ • τ.comp (secondLower P1 Q1 A B j z)
  let zero := fun z => (w z)⁻¹ • τ.comp (secondZero P1 Q1 B z)
  have hWInv : ContDiffOn ℝ ∞ (fun z => (w z)⁻¹) U := hw.inv fun z hz => (hPos z hz).ne'
  have hL (j : Fin 4) : ContDiffOn ℝ ∞ (secondLower P1 Q1 A B j) U := by
    apply ContDiffOn.add _ (hQ1.clm_comp (hA j))
    apply ContDiffOn.add _ ((hP1 j).clm_comp hB)
    exact ContDiffOn.sum (fun i _ => (hP1 i).clm_comp (part_smooth hU (hA j) i))
  have hZ : ContDiffOn ℝ ∞ (secondZero P1 Q1 B) U := by
    apply ContDiffOn.add _ (hQ1.clm_comp hB)
    exact ContDiffOn.sum (fun i _ => (hP1 i).clm_comp (part_smooth hU hB i))
  refine ⟨lower, zero, (fun j => hWInv.smul (contDiffOn_const.clm_comp (hL j))),
    hWInv.smul (contDiffOn_const.clm_comp hZ), ?_⟩
  intro f hf z hz
  have hInner : EqOn (firstOrder P0 Q0 (fun x => w x • f x)) (firstOrder A B f) U := by
    intro x hx
    exact weighted_firstOrder (smooth_to_differentiable hU hw hx)
      (smooth_to_differentiable hU hf hx) P0 Q0
  rw [firstOrder_congr P1 Q1 hU hInner hz, secondOrder_expansion hU P1 Q1 hA hB hf hz]
  have hTop (i j : Fin 4) (v : X) :
      (w z)⁻¹ • τ (P1 i z (A j z v)) = -(K z i j • v) := by
    change (w z)⁻¹ • τ (P1 i z (w z • P0 j z v)) = _
    rw [map_smul, map_smul, smul_smul, inv_mul_cancel₀ (hPos z hz).ne', one_smul, hPrincipal]
  simp only [map_add, map_sum, smul_add, Finset.smul_sum, hTop, Finset.sum_neg_distrib,
    lower, zero, smul_apply, ContinuousLinearMap.comp_apply]

end LocalCalculus

run_cmd recordBoundary "WEIGHTED_SECOND_ORDER_AND_ALL_SMOOTH_LOWER_COEFFICIENTS"

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
private theorem actual_core_trace_read
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
    letI : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
    letI : ∀ q : ASDGeometry.Complement G, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
    letI : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q;
    letI : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q;
    letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)));
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    letI : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      {r : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (w : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w →
      ∀ (T : ASDAdjoint.CovariantTensor E 0),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ z ∈ AdjointTensorChartReadout.chartDomain E J a,
        negTrace r (AdjointTensorLocalOperator.tensorOperator E J g A D a bF 1
          (AdjointTensorLocalOperator.tensorOperator E J g A D a bF 0
            (fun x => w ((extChartAt (𝓡 4) a).symm x) • AdjointTensorChartReadout.localReadout E J g a bF T x)) z) =
        AdjointTensorChartReadout.localReadout E J g a bF
          (scalarNativeDeltaCore E J g A D (fun q => w q • T q)) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : ASDGeometry.Complement G, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro g A D a r bF w hw T hT z hz
  classical
  let U := AdjointTensorChartReadout.chartDomain E J a
  let c := extChartAt (𝓡 4) a
  let ad := ASDAdjoint.AdjointModel
  let read (k : ℕ) := AdjointTensorChartReadout.localReadout E J (p := k) g a bF
  let op (k : ℕ) := AdjointTensorLocalOperator.tensorOperator E J g A D a bF k
  let Tw : ASDAdjoint.CovariantTensor E 0 := fun q => w q • T q
  have hTw : CovariantSobolev.SmoothTensor ad Tw := by
    intro q index
    have hScalar : ContDiffOn ℝ ∞ (w ∘ (extChartAt (𝓡 4) q).symm) (extChartAt (𝓡 4) q).target :=
      (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
    apply ((hScalar.mono inter_subset_left).smul (hT q index)).congr
    intro y hy
    exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).linear ℝ hy.2).2 _ _
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hOpCongr (p : ℕ) {f f' : V4 → W r p} (he : EqOn f f' U) :
      EqOn (op p f) (op p f') U := by
    intro x hx
    have hGerm : f =ᶠ[𝓝 x] f' := Filter.mem_of_superset (hU.mem_nhds hx) (fun _ hy => he hy)
    have hd := hGerm.fderiv_eq (𝕜 := ℝ)
    change AdjointTensorLocalOperator.tensorOperator E J g A D a bF p f x =
      AdjointTensorLocalOperator.tensorOperator E J g A D a bF p f' x
    simp only [AdjointTensorLocalOperator.tensorOperator_full_value, hd, hGerm.eq_of_nhds]
  have hWeightRead : EqOn (fun x => w (c.symm x) • read 0 T x) (read 0 Tw) U := by
    intro x hx
    apply PiLp.ext
    intro j
    let q := c.symm x
    let L := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q
    change w q * ⟪L (T q (fun i => ChartSmoothMetricFrame.nativeFrame g a x (j.1 i))), bF j.2⟫_ℝ =
      ⟪L (Tw q (fun i => ChartSmoothMetricFrame.nativeFrame g a x (j.1 i))), bF j.2⟫_ℝ
    change _ = ⟪L (w q • T q (fun i => ChartSmoothMetricFrame.nativeFrame g a x (j.1 i))), bF j.2⟫_ℝ
    rw [map_smul, real_inner_smul_left]
  let T1 : ASDAdjoint.CovariantTensor E 1 := AdjointHigherCovariantJets.smoothJetTensor E J g A D Tw hTw 1
  let T2 : ASDAdjoint.CovariantTensor E 2 := AdjointHigherCovariantJets.smoothJetTensor E J g A D Tw hTw 2
  have hT1 : CovariantSobolev.SmoothTensor ad T1 :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D Tw hTw 1
  have hOuter1 : EqOn (op 0 (fun x => w (c.symm x) • read 0 T x)) (read 1 T1) U := by
    intro x hx
    refine (hOpCongr 0 hWeightRead hx).trans ?_
    exact AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout E J g A D a bF 0 Tw hTw x hx
  have hOuter2 : op 1 (op 0 (fun x => w (c.symm x) • read 0 T x)) z = read 2 T2 z := by
    refine (hOpCongr 1 hOuter1 hz).trans ?_
    exact AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout E J g A D a bF 1 T1 hT1 z hz
  run_tac liftM (recordBoundary "SAME_WEIGHT_AND_TWO_COVARIANT_TENSOR_CHART_READS")
  change negTrace r (op 1 (op 0 (fun x => w (c.symm x) • read 0 T x)) z) =
    read 0 (scalarNativeDeltaCore E J g A D Tw) z
  rw [hOuter2, original_scalar_native_delta_core_eq_metric_trace E J g A D Tw hTw]
  apply PiLp.ext
  intro j
  let q := c.symm z
  let fr := ChartSmoothMetricFrame.nativeFrame g a z
  let L := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q
  have hFr (i k : Fin 4) : g.tensor q (fr i) (fr k) = if i = k then 1 else 0 :=
    ChartSmoothMetricFrame.nativeFrame_pair g a z hz.1 i k
  have hTr := original_metric_trace_equals_actual_orthonormal_frame g q (T2 q) fr hFr
  change -(∑ l : Fin 4, ⟪L (T2 q (fun i => fr ((![l,l] : Fin 2 → Fin 4) i))), bF j.2⟫_ℝ) =
    ⟪L (-(∑ l : Fin 4, T2 q ![CovariantSobolev.metricFrame g q l, CovariantSobolev.metricFrame g q l])),
      bF j.2⟫_ℝ
  calc
    _ = -(∑ l : Fin 4, ⟪L (T2 q ![fr l,fr l]), bF j.2⟫_ℝ) := by
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _
      have hVec : (fun j : Fin 2 => fr ((![i,i] : Fin 2 → Fin 4) j)) = ![fr i,fr i] := by
        funext j
        fin_cases j <;> rfl
      rw [hVec]
    _ = ⟪L (-(∑ l : Fin 4, T2 q ![fr l,fr l])), bF j.2⟫_ℝ := by
      rw [map_neg, inner_neg_left, map_sum, sum_inner]
    _ = _ := congrArg (fun v : ASDAdjoint.Fiber E q => ⟪L (-v), bF j.2⟫_ℝ) hTr.symm

run_cmd recordBoundary "EXACT_NATIVE_METRIC_TRACE_IN_SAME_CHART"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_actual_ordinary_chart_reads_its_weighted_scalar_core_and_elliptic_coefficients :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ p : P, 0 < S.weight p) →
  ∀ a : P,
    let V := Model 4;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let locWeight := S.weight ∘ c.symm;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let op := fun k => AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k;
    let tr := fun (v : W 2) => (WithLp.toLp 2 (fun j : I 0 =>
      -(∑ l : Fin 4, v (![l,l], j.2))) : W 0);
    let N := fun (f : V → W 0) (z : V) =>
      (locWeight z)⁻¹ • tr (op 1 (op 0 (fun x => locWeight x • f x)) z);
    let C := fun (i j : Fin 4) (x : V) => (ChartSmoothMetricFrame.frameCoeff g a x i).ofLp j;
    let K := fun x : V => ((fun i j : Fin 4 =>
      ∑ l : Fin 4, C l i x * C l j x) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen U ∧ c a ∈ U ∧ ContDiffOn ℝ ∞ locWeight U ∧ (∀ x ∈ U, 0 < locWeight x) ∧
    ContDiffOn ℝ ∞ (fun x => (K x : Matrix (Fin 4) (Fin 4) ℝ)) U ∧
    (∀ z ∈ U, Matrix.PosDef (K z : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    (∀ T : ASDAdjoint.CovariantTensor E 0,
      CovariantSobolev.SmoothTensor ad T →
      ∀ z ∈ U,
        N (read0 T) z =
          (locWeight z)⁻¹ • read0 (scalarNativeDeltaCore E J g Aref Dref
            (fun q => S.weight q • T q)) z) ∧
    ∃ (lower : Fin 4 → V → W 0 →L[ℝ] W 0) (zero : V → W 0 →L[ℝ] W 0),
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      ∀ (f : V → W 0), ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
        N f z = -(∑ i : Fin 4, ∑ j : Fin 4, K z i j •
          fderiv ℝ (fun x => fderiv ℝ f x (d j)) z (d i)) +
          (∑ i : Fin 4, lower i z (fderiv ℝ f z (d i))) + zero z (f z)


:= by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro _hGeom hw hwPos a V I Wd c U locWeight d bF read0 op tr N C Kmat
  run_tac liftM (recordBoundary "ACTUAL_ORDINARY_CHART_AND_NATIVE_INPUTS_TYPED")
  let r := ASDDomains.coefficientDimension
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have ha : a ∈ c.source := mem_extChartAt_source a
  have hCenter : c a ∈ U := by
    refine ⟨c.map_source ha, ?_⟩
    change c.symm (c a) ∈ (trivializationAt ad (ASDAdjoint.Fiber E) a).baseSet
    rw [c.left_inv ha]
    exact FiberBundle.mem_baseSet_trivializationAt ad (ASDAdjoint.Fiber E) a
  have hWeight : ContDiffOn ℝ ∞ locWeight U :=
    (hw.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (I := 𝓡 4) a).mono (fun _ hx => hx.1))).contDiffOn
  have hPos : ∀ z ∈ U, 0 < locWeight z := fun z _ => hwPos (c.symm z)
  have hC (i j : Fin 4) : ContDiffOn ℝ ∞ (C i j) U :=
    (ChartSmoothMetricFrame.frameCoeff_entry_smooth g a i j).mono (fun _ hx => hx.1)
  have hKs : ContDiffOn ℝ ∞ Kmat U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    change ContDiffOn ℝ ∞ (fun z => ∑ l : Fin 4, C l i z * C l j z) U
    exact ContDiffOn.sum (fun l _ => (hC l i).mul (hC l j))
  have hKP (z : V) (hz : z ∈ U) : Matrix.PosDef (Kmat z) := by
    let F : Mat4 := fun i j => C i j z
    apply orthogonal_rows_gram_positive F (CovariantSobolev.chartMetric g a z)
    intro i j
    exact VaryingMetricGramSchmidt.normalizedFrame_pair c.target
      (CovariantSobolev.chartMetric g a) (ChartSmoothMetricFrame.actual_sym g a)
      (ChartSmoothMetricFrame.actual_pos g a) z hz.1 i j
  run_tac liftM (recordBoundary "SAME_OPEN_CHART_WEIGHT_AND_POSITIVE_GRAM")
  refine ⟨hU, hCenter, hWeight, hPos, hKs, hKP, ?_, ?_⟩
  · intro T hT z hz
    change (locWeight z)⁻¹ • negTrace r (op 1 (op 0 (fun x => locWeight x • read0 T x)) z) = _
    exact congrArg (fun v : Wd 0 => (locWeight z)⁻¹ • v)
      (actual_core_trace_read E J g Aref Dref a bF S.weight hw T hT z hz)
  run_tac liftM (recordBoundary "ORIGINAL_WEIGHTED_CORE_AND_ORDINARY_READ_IDENTIFIED")
  let X := Wd 0
  let Y := Wd 1
  let Z := Wd 2
  let Pcoef (p : ℕ) (i : Fin 4) (z : V) : Wd p →L[ℝ] Wd (p + 1) :=
    matrixLift (AdjointTensorLocalOperator.principalMatrix G g a r p i z)
  let Bcoef (p : ℕ) (z : V) : Wd p →L[ℝ] Wd (p + 1) :=
    matrixLift (AdjointTensorLocalOperator.zeroOrderMatrix E J g Aref Dref a bF p z)
  have hPcoef (p : ℕ) (i : Fin 4) : ContDiffOn ℝ ∞ (Pcoef p i) U :=
    matrixLift_smooth (fun γ δ => AdjointTensorLocalOperator.principalMatrix_contDiffOn
      E J g a r p i γ δ)
  have hBcoef (p : ℕ) : ContDiffOn ℝ ∞ (Bcoef p) U :=
    matrixLift_smooth (fun γ δ => AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn
      E J g Aref Dref a bF p γ δ)
  have hOp (p : ℕ) : op p = firstOrder (Pcoef p) (Bcoef p) := by
    funext f z
    change AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF p f z = _
    rw [AdjointTensorLocalOperator.tensorOperator_full_value]
    simp only [firstOrder, Pcoef, Bcoef, part, e, EuclideanSpace.basisFun_apply]
    rfl
  have hPrincipal (i j : Fin 4) (z : V) (v : X) :
      negTrace r (Pcoef 1 i z (Pcoef 0 j z v)) = -(Kmat z i j • v) := by
    change negTrace r
      (matrixLift (AdjointTensorLocalOperator.principalMatrix G g a r 1 i z)
        (matrixLift (AdjointTensorLocalOperator.principalMatrix G g a r 0 j z) v)) = _
    rw [AdjointTensorLocalOperator.principalMatrix_full_value]
    have h := leading_trace r (fun l => C l i z) (fun l => C l j z) v
    exact h.trans (neg_smul _ _)
  run_tac liftM (recordBoundary "ACTUAL_CHART_COEFFICIENTS_AND_HIGHEST_TRACE_TYPED")
  have hExp := weighted_second_expansion (X := X) (Y := Y) (Z := Z) hU hWeight hPos
    (Pcoef 0) (Bcoef 0) (Pcoef 1) (Bcoef 1)
    (hPcoef 0) (hBcoef 0) (hPcoef 1) (hBcoef 1) (negTrace r) Kmat hPrincipal
  obtain ⟨lower, zero, hLower, hZero, hEval⟩ := hExp
  refine ⟨lower, zero, hLower, hZero, ?_⟩
  intro f hf z hz
  change (locWeight z)⁻¹ • negTrace r (op 1 (op 0 (fun x => locWeight x • f x)) z) = _
  rw [hOp 1, hOp 0]
  exact hEval f hf z hz

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyChartHasItsActualWeightedScalarCoefficients
