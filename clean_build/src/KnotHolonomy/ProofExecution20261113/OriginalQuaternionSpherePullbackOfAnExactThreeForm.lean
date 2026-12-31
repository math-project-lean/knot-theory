import KnotHolonomy.ProofExecution20261113.ExactThreeFormHasZeroIntegralOnTheOriginalClosedEquator

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators ContDiff InnerProductSpace _root_.Topology Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionSpherePullbackOfAnExactThreeForm

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B817:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7818580e5f55_B817_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B817" then
    IO.FS.withFile "B817_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev X := S4StereographicMetric.E4
private abbrev sphere := Metric.sphere (0 : X) 1
private abbrev b := S4StereographicMetric.basis
private abbrev TwoForm := Fin 4 → Fin 4 → X → ℂ
private abbrev Coeff3 := Fin 4 → Fin 4 → Fin 4 → ℂ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev coord (i : Fin 4) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private abbrev dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 4) (g : X → Y) (x : X) : Y :=
  fderiv ℝ g x (b i)

private abbrev exterior (T : TwoForm) (i j k : Fin 4) (x : X) : ℂ :=
  dir i (T j k) x - dir j (T i k) x + dir k (T i j) x

private abbrev a (f : X → X) (i j : Fin 4) (x : X) := dir i f x j

private abbrev pull (f : X → X) (T : TwoForm) (i j : Fin 4) (x : X) :=
  ∑ l : Fin 4, ∑ m : Fin 4, (a f i l x * a f j m x) • T l m (f x)

private abbrev lin₂ (u v : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℂ) :=
  ∑ l : Fin 4, ∑ m : Fin 4, (u l * v m) • T l m

private abbrev lin₃ (u v w : Fin 4 → ℝ) (C : Coeff3) :=
  ∑ l : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, (u l * v m * w n) • C l m n

private theorem basis_sum (v : X) : (∑ j : Fin 4, v j • b j) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem smooth_here {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} {g : X → Y} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {x : X} (hx : x ∈ O) :
    ContDiffAt ℝ ∞ g x := (hg x hx).contDiffAt (hO.mem_nhds hx)

private theorem diff_here {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} {g : X → Y} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {x : X} (hx : x ∈ O) :
    DifferentiableAt ℝ g x := (smooth_here hO hg hx).differentiableAt (by simp)

private theorem smooth_dir_on {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} {g : X → Y} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (i : Fin 4) :
    ContDiffOn ℝ ∞ (dir i g) O :=
  (hg.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

private theorem smooth_a {O : Set X} (hO : IsOpen O) {f : X → X} (hf : ContDiffOn ℝ ∞ f O)
    (i j : Fin 4) : ContDiffOn ℝ ∞ (a f i j) O :=
  (coord j).contDiff.comp_contDiffOn (smooth_dir_on hO hf i)

private theorem mixed_dir_on {O : Set X} (hO : IsOpen O) {f : X → X} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) (i j : Fin 4) : dir i (dir j f) x = dir j (dir i f) x := by
  have hEval (v : X) : fderiv ℝ (fun y => fderiv ℝ f y v) x =
      (ContinuousLinearMap.apply ℝ X v).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ X v).hasFDerivAt.comp x
      (diff_here hO (hf.fderiv_of_isOpen hO (by simp)) hx).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ f y (b j)) x (b i) =
    fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b j)
  rw [hEval (b j), hEval (b i)]
  exact (smooth_here hO hf hx).isSymmSndFDerivAt (by simp) _ _

private theorem hessian_symm {O : Set X} (hO : IsOpen O) {f : X → X} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) (i j l : Fin 4) :
    dir i (a f j l) x = dir j (a f i l) x := by
  have hRead (i j : Fin 4) : dir i (a f j l) x = (dir i (dir j f) x) l :=
    congrArg (fun D : X →L[ℝ] ℝ => D (b i))
      ((coord l).hasFDerivAt.comp x (diff_here hO (smooth_dir_on hO hf j) hx).hasFDerivAt).fderiv
  rw [hRead i j, hRead j i, mixed_dir_on hO hf hx i j]

private theorem pull_smooth {O P : Set X} (hO : IsOpen O)
    {f : X → X} (hf : ContDiffOn ℝ ∞ f O) (hMap : MapsTo f O P)
    (T : TwoForm) (hT : ∀ l m, ContDiffOn ℝ ∞ (T l m) P) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (pull f T i j) O := by
  apply ContDiffOn.sum
  intro l _
  apply ContDiffOn.sum
  intro m _
  exact ((smooth_a hO hf i l).mul (smooth_a hO hf j m)).smul ((hT l m).comp hf hMap)

private theorem lin₂_swap (T : Fin 4 → Fin 4 → ℂ)
    (hT : ∀ l m, T l m = -T m l) (u v : Fin 4 → ℝ) :
    lin₂ u v T = -lin₂ v u T := by
  calc
    _ = ∑ l : Fin 4, ∑ m : Fin 4, -((v m * u l) • T m l) := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [hT l m, smul_neg, mul_comm]
    _ = _ := by
      simp only [Finset.sum_neg_distrib]
      rw [Finset.sum_comm (f := fun l m : Fin 4 => (v m * u l) • T m l)]

private abbrev third (f : X → X) (T : TwoForm) (i j k : Fin 4) (x : X) :=
  ∑ l : Fin 4, ∑ m : Fin 4, (a f j l x * a f k m x) •
    ∑ n : Fin 4, a f i n x • dir n (T l m) (f x)

private theorem direction_pull {O P : Set X} (hO : IsOpen O) (hP : IsOpen P)
    {f : X → X} (hf : ContDiffOn ℝ ∞ f O) (hMap : MapsTo f O P)
    (T : TwoForm) (hT : ∀ l m, ContDiffOn ℝ ∞ (T l m) P) {x : X} (hx : x ∈ O)
    (i j k : Fin 4) :
    dir i (pull f T j k) x =
      lin₂ (fun l => dir i (a f j l) x) (fun m => a f k m x) (fun l m => T l m (f x)) +
      lin₂ (fun l => a f j l x) (fun m => dir i (a f k m) x) (fun l m => T l m (f x)) +
      third f T i j k x := by
  have hF := (diff_here hO hf hx).hasFDerivAt
  have hChain (l m : Fin 4) :
      fderiv ℝ (T l m) (f x) (fderiv ℝ f x (b i)) =
        ∑ n : Fin 4, a f i n x • dir n (T l m) (f x) := by
    rw [← basis_sum (fderiv ℝ f x (b i)), map_sum]
    exact Finset.sum_congr rfl fun n _ => map_smul (fderiv ℝ (T l m) (f x)) _ _
  have hTerm (l m : Fin 4) :=
    (((diff_here hO (smooth_a hO hf j l) hx).hasFDerivAt.mul
      (diff_here hO (smooth_a hO hf k m) hx).hasFDerivAt).smul
      ((diff_here hP (hT l m) (hMap hx)).hasFDerivAt.comp x hF))
  have hsum := (HasFDerivAt.fun_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin 4))) =>
    HasFDerivAt.fun_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin 4))) => hTerm l m).fderiv
  have hv := congrArg (fun D : X →L[ℝ] ℂ => D (b i)) hsum
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, hChain, smul_eq_mul] at hv
  refine hv.trans ?_
  have hComm (l m : Fin 4) : a f k m x * dir i (a f j l) x = dir i (a f j l) x * a f k m x :=
    mul_comm _ _
  simp only [Pi.mul_apply, Function.comp_apply, lin₂, third, add_smul, Finset.sum_add_distrib]
  simp_rw [hComm]
  abel

private theorem first_triple (f : X → X) (T : TwoForm) (i j k : Fin 4) (x : X) :
    third f T i j k x = lin₃ (fun l => a f i l x) (fun m => a f j m x) (fun n => a f k n x)
      (fun l m n => dir l (T m n) (f x)) := by
  let H (l m n : Fin 4) := (a f i l x * a f j m x * a f k n x) • dir l (T m n) (f x)
  calc
    _ = ∑ m : Fin 4, ∑ n : Fin 4, ∑ l : Fin 4, H l m n := by
      simp only [third, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun l _ => ?_
      unfold H
      congr 1
      ring
    _ = ∑ m : Fin 4, ∑ l : Fin 4, ∑ n : Fin 4, H l m n := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem middle_triple (f : X → X) (T : TwoForm) (i j k : Fin 4) (x : X) :
    third f T j i k x = lin₃ (fun l => a f i l x) (fun m => a f j m x) (fun n => a f k n x)
      (fun l m n => dir m (T l n) (f x)) := by
  let H (l m n : Fin 4) := (a f i l x * a f j m x * a f k n x) • dir m (T l n) (f x)
  calc
    _ = ∑ l : Fin 4, ∑ n : Fin 4, ∑ m : Fin 4, H l m n := by
      simp only [third, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun m _ => ?_
      unfold H
      congr 1
      ring
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem last_triple (f : X → X) (T : TwoForm) (i j k : Fin 4) (x : X) :
    third f T k i j x = lin₃ (fun l => a f i l x) (fun m => a f j m x) (fun n => a f k n x)
      (fun l m n => dir n (T l m) (f x)) := by
  simp only [third, lin₃, Finset.smul_sum, smul_smul]

private theorem exterior_pull {O P : Set X} (hO : IsOpen O) (hP : IsOpen P)
    {f : X → X} (hf : ContDiffOn ℝ ∞ f O) (hMap : MapsTo f O P)
    (T : TwoForm) (hT : ∀ l m, ContDiffOn ℝ ∞ (T l m) P)
    (hSkew : ∀ l m, ∀ y ∈ P, T l m y = -T m l y) {x : X} (hx : x ∈ O) (i j k : Fin 4) :
    exterior (pull f T) i j k x =
      lin₃ (fun l => a f i l x) (fun m => a f j m x) (fun n => a f k n x)
        (fun l m n => exterior T l m n (f x)) := by
  let coeff (l m : Fin 4) := T l m (f x)
  let S (v w : Fin 4 → ℝ) := lin₂ v w coeff
  let L (r : Fin 4) := fun l => a f r l x
  let H (r s : Fin 4) := fun l => dir r (a f s l) x
  have hH (r s : Fin 4) : H r s = H s r :=
    funext fun l => hessian_symm hO hf hx r s l
  have hS (v w : Fin 4 → ℝ) : S v w = -S w v :=
    lin₂_swap coeff (fun l m => hSkew l m (f x) (hMap hx)) v w
  have hDir (r s t : Fin 4) :
      dir r (pull f T s t) x = S (H r s) (L t) + S (L s) (H r t) + third f T r s t x :=
    direction_pull hO hP hf hMap T hT hx r s t
  unfold exterior
  change (dir i (pull f T j k) x - dir j (pull f T i k) x + dir k (pull f T i j) x) = _
  rw [hDir i j k, hDir j i k, hDir k i j, ← hH i j, ← hH i k, ← hH j k,
    hS (L j) (H i k)]
  have hcancel :
      S (H i j) (L k) + -S (H i k) (L j) + third f T i j k x -
        (S (H i j) (L k) + S (L i) (H j k) + third f T j i k x) +
        (S (H i k) (L j) + S (L i) (H j k) + third f T k i j x) =
      third f T i j k x - third f T j i k x + third f T k i j x := by abel
  rw [hcancel, first_triple, middle_triple, last_triple]
  simp only [lin₃, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

run_cmd recordBoundary "COMPONENTWISE_EXTERIOR_DERIVATIVE_AND_HESSIAN_CANCELLATION"

private theorem exterior_skew {P : Set X} (hP : IsOpen P) (T : TwoForm)
    (hs : ∀ i j, ∀ y ∈ P, T i j y = -T j i y) {y : X} (hy : y ∈ P) :
    (∀ i j k, exterior T i j k y = -exterior T j i k y) ∧
    (∀ i j k, exterior T i j k y = -exterior T i k j y) := by
  have h (i j k : Fin 4) : dir i (T j k) y = -dir i (T k j) y := by
    have hEq : T j k =ᶠ[𝓝 y] fun z => -T k j z := by
      filter_upwards [hP.mem_nhds hy] with z hz
      exact hs j k z hz
    change fderiv ℝ (T j k) y (b i) = -fderiv ℝ (T k j) y (b i)
    rw [hEq.fderiv_eq, fderiv_fun_neg]
    rfl
  constructor
  · intro i j k
    change dir i (T j k) y - dir j (T i k) y + dir k (T i j) y =
      -(dir j (T i k) y - dir i (T j k) y + dir k (T j i) y)
    rw [h k i j]
    abel
  · intro i j k
    change dir i (T j k) y - dir j (T i k) y + dir k (T i j) y =
      -(dir i (T k j) y - dir k (T i j) y + dir j (T i k) y)
    rw [h i j k]
    abel

private theorem complex_smul (r : ℝ) (z : ℂ) : r • z = (r : ℂ) * z := rfl

private abbrev complement (C : Coeff3) (i : Fin 4) : ℂ :=
  C (i.succAbove 0) (i.succAbove 1) (i.succAbove 2)

private abbrev sign (i : Fin 4) : ℝ := (-1) ^ (i : ℕ)

private abbrev signedSum (x : Fin 4 → ℝ) (C : Coeff3) : ℂ :=
  ∑ i : Fin 4, (sign i * x i) • complement C i

private theorem omit_zero : (0 : Fin 4).succAbove = ![1, 2, 3] := by
  funext j
  fin_cases j <;> decide

private theorem omit_one : (1 : Fin 4).succAbove = ![0, 2, 3] := by
  funext j
  fin_cases j <;> decide

private theorem omit_two : (2 : Fin 4).succAbove = ![0, 1, 3] := by
  funext j
  fin_cases j <;> decide

private theorem omit_three : (3 : Fin 4).succAbove = ![0, 1, 2] := by
  funext j
  fin_cases j <;> decide

private theorem signedSum_explicit (x : Fin 4 → ℝ) (C : Coeff3) :
    signedSum x C = (x 0 : ℂ) * C 1 2 3 - (x 1 : ℂ) * C 0 2 3 +
      (x 2 : ℂ) * C 0 1 3 - (x 3 : ℂ) * C 0 1 2 := by
  simp [signedSum, sign, complement, Fin.sum_univ_four, omit_one, omit_two, omit_three]
  ring

private abbrev selectedColumns (u v w : Fin 4 → ℝ) (l : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun r c => ![u (l.succAbove r), v (l.succAbove r), w (l.succAbove r)] c)

private theorem three_minor_expansion (C : Coeff3)
    (hfirst : ∀ i j k, C i j k = -C j i k)
    (hlast : ∀ i j k, C i j k = -C i k j)
    (u v w : Fin 4 → ℝ) :
    lin₃ u v w C = ∑ l : Fin 4, (selectedColumns u v w l).det • complement C l := by
  have h0 (i k : Fin 4) : C i i k = 0 := by linear_combination (1 / 2 : ℂ) * hfirst i i k
  have h1 (i j : Fin 4) : C i j j = 0 := by linear_combination (1 / 2 : ℂ) * hlast i j j
  have h2 (i j : Fin 4) : C i j i = 0 := by rw [hfirst i j i, h1 j i, neg_zero]
  have hf (i j k : Fin 4) (h : j < i) : C i j k = -C j i k := hfirst i j k
  have hl (i j k : Fin 4) (h : k < j) : C i j k = -C i k j := hlast i j k
  simp (disch := decide) only [lin₃, Fin.sum_univ_four, h0, h1, h2, hf, hl, selectedColumns, Matrix.det_fin_three, Matrix.of_apply, complement,
    omit_zero, omit_one, omit_two, omit_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    complex_smul]
  push_cast
  ring

private theorem det_deleted_row (B : Mat) (x : Fin 4 → ℝ) (i j : Fin 4) :
    (B.updateRow i x).submatrix i.succAbove j.succAbove =
      B.submatrix i.succAbove j.succAbove := by
  ext k l
  change B.updateRow i x (i.succAbove k) (j.succAbove l) = _
  rw [Matrix.updateRow_ne (i.succAbove_ne k)]
  rfl

private theorem sign_square (i : Fin 4) : sign i * sign i = 1 := by
  change (-1 : ℝ) ^ (i : ℕ) * (-1) ^ (i : ℕ) = 1
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

private theorem flux_minors (B : Mat) (x : Fin 4 → ℝ) (i : Fin 4) :
    (∑ j : Fin 4, (sign j * x j) * (B.submatrix i.succAbove j.succAbove).det) =
      sign i * (B.updateRow i x).det := by
  rw [Matrix.det_succ_row _ i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [det_deleted_row, Matrix.updateRow_self, pow_add]
  change (sign j * x j) * _ = sign i * (sign i * sign j * x j * _)
  rw [← mul_assoc (sign i) (sign i * sign j * x j), ← mul_assoc (sign i) (sign i * sign j),
    ← mul_assoc (sign i) (sign i), sign_square, one_mul]

private theorem pull_flux (B : Mat) (x : Fin 4 → ℝ) (C : Coeff3)
    (hf : ∀ i j k, C i j k = -C j i k)
    (hl : ∀ i j k, C i j k = -C i k j) :
    signedSum x (fun i j k => lin₃ (B.col i) (B.col j) (B.col k) C) =
      ∑ i : Fin 4, (sign i * (B.updateRow i x).det) • complement C i := by
  have hE (j i : Fin 4) :
      selectedColumns (B.col (j.succAbove 0)) (B.col (j.succAbove 1)) (B.col (j.succAbove 2)) i =
        B.submatrix i.succAbove j.succAbove := by
    ext k l
    fin_cases l <;> rfl
  calc
    _ = ∑ j : Fin 4, ∑ i : Fin 4,
        ((sign j * x j) * (B.submatrix i.succAbove j.succAbove).det) • complement C i := by
      apply Finset.sum_congr rfl
      intro j _
      change (sign j * x j) • lin₃ (B.col (j.succAbove 0)) (B.col (j.succAbove 1))
        (B.col (j.succAbove 2)) C = _
      rw [three_minor_expansion C hf hl]
      simp only [hE j, Finset.smul_sum, smul_smul]
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        ((sign j * x j) * (B.submatrix i.succAbove j.succAbove).det) • complement C i := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, flux_minors]

private abbrev corrected (B : Mat) (x y : Fin 4 → ℝ) : Mat :=
  Matrix.of fun i j => B i j + y i * x j

private theorem row_replacement (B : Mat) (x y : Fin 4 → ℝ)
    (h : ∀ j : Fin 4, (∑ i : Fin 4, y i * corrected B x y i j) = x j) (i : Fin 4) :
    (B.updateRow i x).det = y i * (corrected B x y).det := by
  let M := corrected B x y
  have hRows : (∑ j : Fin 4, y j • M j) = x := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h j
  have hdet : (M.updateRow i x).det = (B.updateRow i x).det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Function.update y i 0) i
    · exact Function.update_self i 0 y
    · intro r j
      by_cases hr : r = i
      · subst r
        simp
      · simp [M, corrected, Matrix.updateRow_ne hr, Function.update_of_ne hr]
  calc
    _ = (M.updateRow i x).det := hdet.symm
    _ = (M.updateRow i (∑ j : Fin 4, y j • M j)).det :=
      congrArg (fun r => (M.updateRow i r).det) hRows.symm
    _ = _ := by
      change (M.updateRow i (∑ j : Fin 4, y j • M j)).det = y i * M.det
      rw [Matrix.det_updateRow_sum, smul_eq_mul]

private theorem norm_square_tangent {O : Set X} (hO : IsOpen O)
    {f : X → X} (hf : ContDiffOn ℝ ∞ f O) (hSphere : MapsTo f O sphere)
    {x : X} (hx : x ∈ O) (j : Fin 4) : (∑ i : Fin 4, f x i * a f j i x) = 0 := by
  have hGerm : (fun z => ‖f z‖ ^ 2) =ᶠ[𝓝 x] (fun _ : X => (1 : ℝ)) := by
    filter_upwards [hO.mem_nhds hx] with z hz
    simp [mem_sphere_zero_iff_norm.mp (hSphere hz)]
  have hD := ((hasStrictFDerivAt_norm_sq (f x)).hasFDerivAt.comp x
    (diff_here hO hf hx).hasFDerivAt).fderiv
  change fderiv ℝ (fun z => ‖f z‖ ^ 2) x = _ at hD
  rw [hGerm.fderiv_eq] at hD
  have hZero : fderiv ℝ (fun _ : X => (1 : ℝ)) x = 0 := by simp
  rw [hZero] at hD
  have hApply := congrArg (fun L : X →L[ℝ] ℝ => L (b j)) hD
  have hInner : inner ℝ (f x) (dir j f x) = 0 := by
    simp only [zero_apply, ContinuousLinearMap.comp_apply, two_smul, add_apply] at hApply
    change 0 = inner ℝ (f x) (dir j f x) + inner ℝ (f x) (dir j f x) at hApply
    linarith [hApply]
  calc
    _ = inner ℝ (f x) (∑ i : Fin 4, (dir j f x) i • b i) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a, real_inner_smul_right, S4StereographicMetric.basis, EuclideanSpace.inner_single_right, mul_comm]
    _ = 0 := by rw [basis_sum, hInner]

private theorem corrected_rows_id {O : Set X} (hO : IsOpen O) {f : X → X}
    (hf : ContDiffOn ℝ ∞ f O) (hSphere : MapsTo f O sphere) {x : X} (hx : x ∈ O) :
    let B : Mat := Matrix.of fun i j => a f j i x
    ∀ j : Fin 4, (∑ i : Fin 4, f x i * corrected B (fun k => x k) (fun k => f x k) i j) = x j := by
  intro B j
  have hn := mem_sphere_zero_iff_norm.mp (hSphere hx)
  have hN := EuclideanSpace.real_norm_sq_eq (f x)
  rw [hn] at hN
  have hy : (∑ i : Fin 4, f x i * f x i) = 1 := by
    simpa only [one_pow, pow_two, one_mul] using hN.symm
  calc
    _ = (∑ i : Fin 4, f x i * a f j i x) + (∑ i : Fin 4, f x i * f x i) * x j := by
      simp only [corrected, B, Matrix.of_apply, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [norm_square_tangent hO hf hSphere hx j, hy, one_mul, zero_add]

private theorem signed_pullback (B : Mat) (x y : Fin 4 → ℝ) (C : Coeff3)
    (hf : ∀ i j k, C i j k = -C j i k) (hl : ∀ i j k, C i j k = -C i k j)
    (h : ∀ j : Fin 4, (∑ i : Fin 4, y i * corrected B x y i j) = x j) :
    signedSum x (fun i j k => lin₃ (B.col i) (B.col j) (B.col k) C) =
      ((corrected B x y).det : ℂ) * signedSum y C := by
  rw [pull_flux B x C hf hl]
  simp_rw [row_replacement B x y h]
  change (∑ i : Fin 4, (sign i * (y i * (corrected B x y).det)) • complement C i) = _
  rw [signedSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [complex_smul]
  push_cast
  ring

run_cmd recordBoundary "SIGNED_JACOBIAN_INCLUDING_SINGULAR_MATRICES"


theorem the_original_quaternion_sphere_signed_pullback_of_an_exact_three_form :
let E4 := S4StereographicMetric.E4;
let eq := Metric.sphere (0 : E4) 1;
let S := ↥eq;
let σ := (volume : Measure E4).toSphere;
let b := S4StereographicMetric.basis;
let CForm := Fin 4 → Fin 4 → Fin 4 → E4 → ℂ;
let TForm := Fin 4 → Fin 4 → E4 → ℂ;
let dc := fun (i : Fin 4) (g : E4 → ℂ) (x : E4) => fderiv ℝ g x (b i);
let d := fun (T : TForm) (i j k : Fin 4) (x : E4) =>
  dc i (T j k) x - dc j (T i k) x + dc k (T i j) x;
let flux := fun (C : CForm) (x : E4) =>
  (x 0 : ℂ) * C 1 2 3 x - (x 1 : ℂ) * C 0 2 3 x +
    (x 2 : ℂ) * C 0 1 3 x - (x 3 : ℂ) * C 0 1 2 x;
∀ (O P : Set E4) (f : E4 → E4) (T : TForm),
  IsOpen O → IsOpen P → eq ⊆ O →
  MapsTo f O P → MapsTo f O eq →
  ContDiffOn ℝ ∞ f O →
  (∀ i j : Fin 4, ContDiffOn ℝ ∞ (T i j) P) →
  (∀ i j : Fin 4, ∀ y ∈ P, T i j y = -T j i y) →
  let a := fun (i j : Fin 4) (x : E4) => (fderiv ℝ f x (b i)) j;
  let pull := fun (i j : Fin 4) (x : E4) =>
    ∑ l : Fin 4, ∑ m : Fin 4, ((a i l x * a j m x : ℝ) : ℂ) * T l m (f x);
  let D := fun (x : E4) =>
    Matrix.det (Matrix.of fun (i j : Fin 4) => a j i x + f x i * x j);
  (∀ i j : Fin 4, ContDiffOn ℝ ∞ (pull i j) O) ∧
  (∀ x ∈ O, ∀ i j k : Fin 4,
    d pull i j k x = ∑ l : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
      ((a i l x * a j m x * a k n x : ℝ) : ℂ) * d T l m n (f x)) ∧
  (∀ u : S, flux (d pull) u = (D u : ℂ) * flux (d T) (f u)) ∧
  Integrable (fun u : S => (D u : ℂ) * flux (d T) (f u)) σ ∧
  (∫ u : S, (D u : ℂ) * flux (d T) (f u) ∂σ) = 0 := by
  intro E4 eq S σ basis CForm TForm dc d flux O P f T hO hP hEq hMap hSphere hf hT hSkew A p D
  have hp : p = pull f T := by
    funext i j x
    simp only [p, A, pull, a, dir, basis, b, complex_smul]
  rw [hp]
  have hSmooth : ∀ i j, ContDiffOn ℝ ∞ (pull f T i j) O := pull_smooth hO hf hMap T hT
  have hDiff (x : X) (hx : x ∈ O) (i j k : Fin 4) :
      d (pull f T) i j k x = lin₃ (fun l => a f i l x) (fun m => a f j m x) (fun n => a f k n x)
        (fun l m n => d T l m n (f x)) :=
    exterior_pull hO hP hf hMap T hT hSkew hx i j k
  have hFlux (u : S) : flux (d (pull f T)) u = (D u : ℂ) * flux (d T) (f u) := by
    let x : X := u
    have hx : x ∈ O := hEq u.property
    let B : Mat := Matrix.of fun i j => a f j i x
    let C : Coeff3 := fun i j k => d T i j k (f x)
    have hSkew₃ := exterior_skew hP T hSkew (hMap hx)
    have hProduct (i j k : Fin 4) :
        d (pull f T) i j k x = lin₃ (B.col i) (B.col j) (B.col k) C := hDiff x hx i j k
    calc
      _ = signedSum (fun j => x j) (fun i j k => d (pull f T) i j k x) :=
        (signedSum_explicit _ _).symm
      _ = signedSum (fun j => x j) (fun i j k => lin₃ (B.col i) (B.col j) (B.col k) C) := by
        simp only [signedSum, complement, hProduct]
      _ = ((corrected B (fun j => x j) (fun j => f x j)).det : ℂ) * signedSum (fun j => f x j) C :=
        signed_pullback B _ _ C hSkew₃.1 hSkew₃.2 (corrected_rows_id hO hf hSphere hx)
      _ = _ := by rw [signedSum_explicit]; rfl
  refine ⟨hSmooth, ?_, hFlux, ?_⟩
  · intro x hx i j k
    simpa only [lin₃, complex_smul] using hDiff x hx i j k
  · have hOriginal :=
      ExactThreeFormHasZeroIntegralOnTheOriginalClosedEquator.the_exact_three_form_integrates_to_zero_on_the_original_closed_equator
        O (pull f T) hO hEq hSmooth
    have hh : (fun u : S => (D u : ℂ) * flux (d T) (f u)) =
        fun u : S => flux (d (pull f T)) u := funext fun u => (hFlux u).symm
    rw [hh]
    exact hOriginal

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionSpherePullbackOfAnExactThreeForm
