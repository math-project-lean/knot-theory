import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
import KnotHolonomy.ProofExecution20261113.OriginalKillingLogDerivativeIsThePrescribedAngularResidue

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalKillingReferenceDifferenceHasVanishingRelativeCoefficients

private abbrev X := S4StereographicMetric.E4
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → X → KMat
private abbrev b (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private abbrev coord (i : Fin 4) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B853:{label}:NOT_PASS {← IO.monoMsNow}"
  let e ← IO.getStderr
  e.putStrLn message
  e.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f6fd58b0d21d_B853_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"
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

private def matrixMul : KMat →L[ℝ] KMat →L[ℝ] KMat :=
  (LinearMap.mk₂ ℝ (fun A B : KMat => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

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

private abbrev normal (x : X) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private abbrev radius (x : X) : ℝ := ‖normal x‖
private abbrev unitNormal (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
private abbrev cover (n : ℕ) (x : X) : X :=
  let z := (‖normal x‖ : ℂ) * unitNormal (normal x) ^ n
  !₂[x 0, x 1, z.re, z.im]
private abbrev regular : Set X := {x | normal x ≠ 0}
private abbrev angular (x v : X) : ℝ := ((star (normal x)) * normal v).im / (radius x)^2
private abbrev H : KMat := Matrix.diagonal ![Complex.I, -Complex.I]
private abbrev killing (ell : ℕ) (x : X) : KMat :=
  if normal x = 0 then 1 else Matrix.diagonal ![unitNormal (normal x) ^ (-(ell : ℤ)), unitNormal (normal x)^ell]

private abbrev dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 4) (f : X → Y) (x : X) : Y := fderiv ℝ f x (b i)

private abbrev comm (P Q : KMat) : KMat := P * Q - Q * P

private abbrev curvature (A : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (A j) x - dir j (A i) x + comm (A i x) (A j x)

private abbrev covariant (a M : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (a j) x - dir j (a i) x + comm (M i x) (a j x) - comm (M j x) (a i x)

private abbrev model (wgt : ℝ) (B : OneForm) (i : Fin 4) (x : X) : KMat :=
  B i x - (wgt * angular x (b i)) • H

private abbrev difference (A M : OneForm) (i : Fin 4) (x : X) : KMat := A i x - M i x

private abbrev pullback (q : X → X) (A : OneForm) (i : Fin 4) (x : X) : KMat :=
  ∑ j : Fin 4, (dir i q x) j • A j (q x)

private abbrev squareRadius (x : X) : ℝ := x 2 ^ 2 + x 3 ^ 2
private abbrev AngularCoordinates : Prop :=
  ∀ x v : X, angular x v = ((-x 3) * v 2 + x 2 * v 3) / squareRadius x

private theorem coordinate_basis (i j : Fin 4) : (b i) j = if j = i then 1 else 0 := by
  simp [b, PiLp.single_apply]

private theorem basis_expansion (v : X) : (∑ i : Fin 4, v i • b i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, b]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem radius_square (x : X) : (radius x)^2 = squareRadius x := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [normal, squareRadius, Complex.mul_re, Complex.mul_im, pow_two]

private theorem norm_unit {z : ℂ} (hz : z ≠ 0) : ‖unitNormal z‖ = 1 := by
  rw [unitNormal, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

private theorem radius_cover (n : ℕ) {x : X} (hx : x ∈ regular) :
    radius (cover n x) = radius x := by
  let z := (‖normal x‖ : ℂ) * unitNormal (normal x) ^ n
  have h : normal (cover n x) = z := Complex.re_add_im z
  change ‖normal (cover n x)‖ = ‖normal x‖
  rw [h]
  dsimp [z]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_pow, norm_unit hx, one_pow, mul_one]

private abbrev squareRadiusD (x v : X) : ℝ := 2 * x 2 * v 2 + 2 * x 3 * v 3

private theorem squareRadius_deriv (x : X) :
    HasFDerivAt squareRadius ((2 * x 2) • coord 2 + (2 * x 3) • coord 3) x := by
  have hc (i : Fin 4) : HasFDerivAt (fun y : X => y i) (coord i) x := (coord i).hasFDerivAt
  convert ((hc 2).mul (hc 2)).add ((hc 3).mul (hc 3)) using 1
  · funext y
    simp [squareRadius, pow_two]
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

private abbrev numerator (v : X) : X →L[ℝ] ℝ := (-v 2) • coord 3 + v 3 • coord 2

private theorem numerator_apply (v x : X) : numerator v x = (-x 3) * v 2 + x 2 * v 3 := by
  change -v 2 * x 3 + v 3 * x 2 = _
  ring

private theorem angular_smooth {V : Set X} (hc : AngularCoordinates) (hV : V ⊆ regular) (v : X) :
    ContDiffOn ℝ ∞ (fun x => angular x v) V := by
  have hEq : (fun x => angular x v) = fun x => numerator v x / squareRadius x := by
    funext x
    rw [hc, numerator_apply]
  rw [hEq]
  have hs : ContDiff ℝ ∞ squareRadius := by
    have h (i : Fin 4) : ContDiff ℝ ∞ (fun x : X => x i) := (coord i).contDiff
    unfold squareRadius
    fun_prop
  exact (numerator v).contDiff.contDiffOn.div hs.contDiffOn fun x hx => by
    rw [← radius_square]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hV hx))

private theorem angular_direction (hc : AngularCoordinates) {x : X} (hx : x ∈ regular) (u v : X) :
    fderiv ℝ (fun y => angular y v) x u =
      numerator v u * (squareRadius x)⁻¹ +
        numerator v x * (-((squareRadius x)^2)⁻¹ * squareRadiusD x u) := by
  have hs : squareRadius x ≠ 0 := by
    rw [← radius_square]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hEq : (fun y => angular y v) = fun y => numerator v y * (squareRadius y)⁻¹ := by
    funext y
    rw [hc, div_eq_mul_inv, numerator_apply]
  rw [hEq]
  let L := (2 * x 2) • coord 2 + (2 * x 3) • coord 3
  have hi := (hasDerivAt_inv hs).comp_hasFDerivAt x (squareRadius_deriv x)
  have hProd : HasFDerivAt (fun y => numerator v y * (squareRadius y)⁻¹)
      (numerator v x • ((-((squareRadius x)^2)⁻¹) • L) + (squareRadius x)⁻¹ • numerator v) x :=
    ((numerator v).hasFDerivAt (x := x)).mul hi
  calc
    _ = (numerator v x • ((-((squareRadius x)^2)⁻¹) • L) + (squareRadius x)⁻¹ • numerator v) u :=
      congrArg (fun A : X →L[ℝ] ℝ => A u) hProd.fderiv
    _ = _ := by
      simp only [L, add_apply, smul_apply, smul_eq_mul, squareRadiusD]
      exact (add_comm _ _).trans (congrArg
        (fun t : ℝ => t + numerator v x * (-((squareRadius x)^2)⁻¹ * squareRadiusD x u))
        (mul_comm (squareRadius x)⁻¹ (numerator v u)))
private theorem angular_closed (hc : AngularCoordinates) {x : X} (hx : x ∈ regular) (u v : X) :
    fderiv ℝ (fun y => angular y v) x u = fderiv ℝ (fun y => angular y u) x v := by
  have hs : squareRadius x ≠ 0 := by
    rw [← radius_square]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  rw [angular_direction hc hx, angular_direction hc hx]
  simp only [numerator_apply, squareRadiusD]
  field_simp [hs]
  ring

private theorem angular_basis_sum (hc : AngularCoordinates) (x v : X) :
    (∑ j : Fin 4, v j * angular x (b j)) = angular x v := by
  let L : X →ₗ[ℝ] ℝ :=
    (squareRadius x)⁻¹ • ((-x 3) • (coord 2).toLinearMap + x 2 • (coord 3).toLinearMap)
  have hL (w : X) : L w = angular x w := by
    rw [hc x w]
    change (squareRadius x)⁻¹ * ((-x 3) * w 2 + x 2 * w 3) = _
    rw [div_eq_mul_inv, mul_comm]
  simp_rw [← hL, ← smul_eq_mul, ← LinearMap.map_smul, ← map_sum, basis_expansion]

run_cmd recordBoundary "SAME_RADIUS_AND_CLOSED_ANGULAR_ONE_FORM"

private theorem diagonal_commute (u v : Fin 2 → ℂ) :
    (Matrix.diagonal u) * Matrix.diagonal v = (Matrix.diagonal v) * Matrix.diagonal u := by
  simp only [Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm (u i) (v i))

private theorem diagonal_isometry (u v : Fin 2 → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hv : ∀ j, ‖v j‖ = 1) (S : KMat) :
    ‖Matrix.diagonal u * S * Matrix.diagonal v‖ = ‖S‖ := by
  have he (i j : Fin 2) : ‖(Matrix.diagonal u * S * Matrix.diagonal v) i j‖ = ‖S i j‖ := by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, hu, hv, one_mul, mul_one]
  apply le_antisymm
  · apply (Matrix.norm_le_iff (norm_nonneg _)).2
    intro i j
    rw [he]
    exact Matrix.norm_entry_le_entrywise_sup_norm _
  · apply (Matrix.norm_le_iff (norm_nonneg _)).2
    intro i j
    rw [← he]
    exact Matrix.norm_entry_le_entrywise_sup_norm _

private theorem killing_diag (ell : ℕ) {x : X} (hx : x ∈ regular) :
    ∃ u : Fin 2 → ℂ, killing ell x = Matrix.diagonal u ∧
      (killing ell x).conjTranspose = Matrix.diagonal (fun i => star (u i)) ∧
      ∀ i, ‖u i‖ = 1 := by
  let u : Fin 2 → ℂ := ![unitNormal (normal x) ^ (-(ell : ℤ)), unitNormal (normal x)^ell]
  have h : killing ell x = Matrix.diagonal u := ite_eq_right hx
  refine ⟨u, h, ?_, ?_⟩
  · rw [h]
    exact Matrix.diagonal_conjTranspose u
  · have he : ‖unitNormal (normal x)‖ = 1 := norm_unit hx
    intro i
    fin_cases i
    · change ‖unitNormal (normal x) ^ (-(ell : ℤ))‖ = 1
      rw [norm_zpow, he, one_zpow]
    · change ‖unitNormal (normal x) ^ ell‖ = 1
      rw [norm_pow, he, one_pow]
private theorem diagonal_pull_commute (q : X → X) (B : OneForm) (x : X) (u : Fin 2 → ℂ)
    (hB : ∀ j, ∃ v : Fin 2 → ℂ, B j (q x) = Matrix.diagonal v) (i : Fin 4) :
    pullback q B i x * Matrix.diagonal u = Matrix.diagonal u * pullback q B i x := by
  simp only [pullback, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨v, hv⟩ := hB j
  rw [hv, diagonal_commute v u]

private theorem pull_model (hc : AngularCoordinates) (q : X → X) (B : OneForm) (wgt : ℝ)
    (x : X) (i : Fin 4) :
    pullback q (model wgt B) i x =
      pullback q B i x - (wgt * angular (q x) (dir i q x)) • H := by
  simp only [pullback, model, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  have h : (∑ j : Fin 4, (dir i q x) j * (wgt * angular (q x) (b j))) =
      wgt * angular (q x) (dir i q x) := by
    rw [← angular_basis_sum hc (q x) (dir i q x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]

private theorem killed_reference_cancel (hc : AngularCoordinates) (q : X → X) (Aup A B : OneForm)
    (g h : X → KMat) (wgt : ℝ) (x : X) (i : Fin 4)
    (hInv : h x * g x = 1)
    (hAup : Aup i x = g x * pullback q A i x * h x - dir i g x * h x)
    (hLog : h x * dir i g x = (-wgt * angular (q x) (dir i q x)) • H)
    (hComm : pullback q B i x * g x = g x * pullback q B i x) :
    pullback q (difference A (model wgt B)) i x = h x * (Aup i x - pullback q B i x) * g x := by
  have hDiff : pullback q (difference A (model wgt B)) i x =
      pullback q A i x - pullback q (model wgt B) i x := by
    simp only [pullback, difference, smul_sub, Finset.sum_sub_distrib]
  have hA : h x * (g x * pullback q A i x * h x) * g x = pullback q A i x := by
    calc
      _ = (h x * g x) * pullback q A i x * (h x * g x) := by simp only [mul_assoc]
      _ = _ := by rw [hInv, one_mul, mul_one]
  have hD : h x * (dir i g x * h x) * g x = h x * dir i g x := by
    calc
      _ = (h x * dir i g x) * (h x * g x) := by simp only [mul_assoc]
      _ = _ := by rw [hInv, mul_one]
  have hB : h x * pullback q B i x * g x = pullback q B i x := by
    rw [mul_assoc, hComm, ← mul_assoc, hInv, one_mul]
  rw [hDiff, pull_model hc, hAup]
  simp only [mul_sub, sub_mul, hA, hD, hB, hLog, neg_mul, neg_smul]
  abel

run_cmd recordBoundary "ACTUAL_KILLING_LOG_CANCELED_BY_THE_SAME_MODEL"


private theorem smooth_model {V : Set X} (hc : AngularCoordinates) (hV : V ⊆ regular)
    (wgt : ℝ) (B : OneForm) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) V) (i : Fin 4) :
    ContDiffOn ℝ ∞ (model wgt B i) V :=
  (hB i).sub ((contDiffOn_const.mul (angular_smooth hc hV (b i))).smul contDiffOn_const)

private theorem derivative_difference {V : Set X} (hV : IsOpen V)
    {f g : X → KMat} (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    {x : X} (hx : x ∈ V) (i : Fin 4) :
    dir i (fun y => f y - g y) x = dir i f x - dir i g x :=
  congrArg (fun L : X →L[ℝ] KMat => L (b i)) (fderiv_sub (diffAtOn hV hf hx) (diffAtOn hV hg hx))

private theorem residue_closed {V : Set X} (hc : AngularCoordinates) (hV : IsOpen V) (hr : V ⊆ regular)
    (wgt : ℝ) {x : X} (hx : x ∈ V) (i j : Fin 4) :
    dir i (fun y => (wgt * angular y (b j)) • H) x =
      dir j (fun y => (wgt * angular y (b i)) • H) x := by
  have hEq (k l : Fin 4) :
      dir k (fun y => (wgt * angular y (b l)) • H) x =
        (wgt * dir k (fun y => angular y (b l)) x) • H := by
    exact congrArg (fun L : X →L[ℝ] KMat => L (b k))
      ((((diffAtOn hV (angular_smooth hc hr (b l)) hx).hasFDerivAt.const_smul wgt).smul_const H).fderiv)
  rw [hEq i j, hEq j i]
  exact congrArg (fun t : ℝ => (wgt * t) • H) (angular_closed hc (hr hx) (b i) (b j))

private theorem model_curvature {V : Set X} (hV : IsOpen V) (hr : V ⊆ regular)
    (hc : AngularCoordinates) (wgt : ℝ) (B : OneForm) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) V)
    {x : X} (hx : x ∈ V) (hDiag : ∀ i, ∃ v : Fin 2 → ℂ, B i x = Matrix.diagonal v) (i j : Fin 4) :
    curvature (model wgt B) i j x = curvature B i j x := by
  have hBD : comm (B i x) (B j x) = 0 := by
    obtain ⟨u, hu⟩ := hDiag i
    obtain ⟨v, hv⟩ := hDiag j
    rw [hu, hv, comm, diagonal_commute u v, sub_self]
  have hMD (k : Fin 4) : ∃ u : Fin 2 → ℂ, model wgt B k x = Matrix.diagonal u := by
    obtain ⟨u, hu⟩ := hDiag k
    refine ⟨fun l => u l - (wgt * angular x (b k)) • (![Complex.I, -Complex.I] l), ?_⟩
    unfold model
    rw [hu]
    ext p q
    by_cases h : p = q <;> simp [H, h]
  have hMcomm : comm (model wgt B i x) (model wgt B j x) = 0 := by
    obtain ⟨u, hu⟩ := hMD i
    obtain ⟨v, hv⟩ := hMD j
    rw [hu, hv, comm, diagonal_commute u v, sub_self]
  have hD (k l : Fin 4) :
      dir k (model wgt B l) x = dir k (B l) x - dir k (fun y => (wgt * angular y (b l)) • H) x :=
    derivative_difference hV (hB l)
      ((contDiffOn_const.mul (angular_smooth hc hr (b l))).smul contDiffOn_const) hx k
  unfold curvature
  rw [hBD, hMcomm, hD i j, hD j i, residue_closed hc hV hr wgt hx i j]
  abel

private theorem covariant_difference {V : Set X} (hV : IsOpen V)
    (A M : OneForm) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) V) (hM : ∀ i, ContDiffOn ℝ ∞ (M i) V)
    {x : X} (hx : x ∈ V) (i j : Fin 4) :
    covariant (difference A M) M i j x =
      curvature A i j x - curvature M i j x -
        comm (difference A M i x) (difference A M j x) := by
  have hd (p q : Fin 4) : dir p (difference A M q) x = dir p (A q) x - dir p (M q) x :=
    derivative_difference hV (hA q) (hM q) hx p
  unfold covariant curvature
  rw [hd i j, hd j i]
  simp only [comm, difference, mul_sub, sub_mul]
  abel

private theorem curvature_congr_open {U : Set X} (hU : IsOpen U) (A A' : OneForm)
    (he : ∀ x ∈ U, ∀ i, A i x = A' i x) {x : X} (hx : x ∈ U) (i j : Fin 4) :
    curvature A i j x = curvature A' i j x := by
  have hd (p q : Fin 4) : dir p (A q) x = dir p (A' q) x := by
    have h : A q =ᶠ[𝓝 x] A' q := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact he y hy q
    exact congrArg (fun L : X →L[ℝ] KMat => L (b p)) h.fderiv_eq
  simp only [curvature, hd, he x hx]

run_cmd recordBoundary "MODEL_CURVATURE_AND_COVARIANT_DIFFERENCE_ARE_LITERAL"

private def evaluateLinear {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] (a : Fin 4 → Y) : X →ₗ[ℝ] Y :=
  ∑ i : Fin 4, (coord i).toLinearMap.smulRight (a i)

private theorem eval_linear {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] (a : Fin 4 → Y) (v : X) :
    evaluateLinear a v = ∑ i : Fin 4, v i • a i := by
  simp only [evaluateLinear, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rfl

private theorem eval_basis {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] (a : Fin 4 → Y) (i : Fin 4) :
    evaluateLinear a (b i) = a i := by
  rw [eval_linear]
  have h (j : Fin 4) : (b i) j • a j = if j = i then a j else 0 := by
    rw [coordinate_basis]
    by_cases hj : j = i <;> simp [hj]
  simp_rw [h]
  simp

private abbrev evaluateBilinear (a : Fin 4 → Fin 4 → KMat) : X →ₗ[ℝ] X →ₗ[ℝ] KMat :=
  evaluateLinear (fun i => evaluateLinear (a i))

private theorem eval_bilinear (a : Fin 4 → Fin 4 → KMat) (v w : X) :
    evaluateBilinear a v w = ∑ i : Fin 4, ∑ j : Fin 4, (v i * w j) • a i j := by
  simp only [evaluateBilinear, eval_linear, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]

private theorem component_bound (D L : X →L[ℝ] X)
    (hInv : D.comp L = ContinuousLinearMap.id ℝ X) (hL : ‖L‖ ≤ 1)
    (S : X →ₗ[ℝ] KMat) (c : ℝ) (hS : ∀ j, ‖S (D (b j))‖ ≤ c) (i : Fin 4) :
    ‖S (b i)‖ ≤ 4 * c := by
  have hv : D (L (b i)) = b i := congrArg (fun A : X →L[ℝ] X => A (b i)) hInv
  have hb : ‖b i‖ = 1 := by
    change ‖(PiLp.single 2 i (1 : ℝ) : X)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have hLi : ‖L (b i)‖ ≤ 1 := (L.le_opNorm (b i)).trans (by rw [hb, mul_one]; exact hL)
  have hCo (j : Fin 4) : ‖(L (b i)) j‖ ≤ 1 :=
    (PiLp.norm_apply_le (L (b i)) j).trans hLi
  have hEq : S (b i) = ∑ j : Fin 4, (L (b i)) j • S (D (b j)) := by
    calc
      _ = S (D (L (b i))) := congrArg S hv.symm
      _ = S (D (∑ j : Fin 4, (L (b i)) j • b j)) := by rw [basis_expansion]
      _ = _ := by simp only [map_sum, map_smul]
  rw [hEq]
  calc
    _ ≤ ∑ j : Fin 4, ‖(L (b i)) j • S (D (b j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, c := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul]
      calc
        _ ≤ 1 * c := mul_le_mul (hCo j) (hS j) (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem difference_bound_from_pull (D L : X →L[ℝ] X) (hInv : D.comp L = ContinuousLinearMap.id ℝ X)
    (hL : ‖L‖ ≤ 1) (a : Fin 4 → KMat) (c : ℝ)
    (ha : ∀ i, ‖∑ j : Fin 4, (D (b i)) j • a j‖ ≤ c) (i : Fin 4) :
    ‖a i‖ ≤ 4 * c := by
  have h0 (j : Fin 4) : ‖evaluateLinear a (D (b j))‖ ≤ c := by rw [eval_linear]; exact ha j
  exact (eval_basis a i) ▸ component_bound D L hInv hL (evaluateLinear a) c h0 i

private theorem curvature_bound_from_pull (D L : X →L[ℝ] X) (hInv : D.comp L = ContinuousLinearMap.id ℝ X)
    (hL : ‖L‖ ≤ 1) (a : Fin 4 → Fin 4 → KMat) (c : ℝ)
    (ha : ∀ i j, ‖∑ k : Fin 4, ∑ l : Fin 4, ((D (b i)) k * (D (b j)) l) • a k l‖ ≤ c)
    (i j : Fin 4) : ‖a i j‖ ≤ 16 * c := by
  let W := evaluateBilinear a
  have h0 (u v : Fin 4) : ‖W (D (b u)) (D (b v))‖ ≤ c := by
    dsimp only [W]
    rw [eval_bilinear]
    exact ha u v
  have h1 (u : Fin 4) : ‖W (D (b u)) (b j)‖ ≤ 4 * c :=
    component_bound D L hInv hL (W (D (b u))) c (h0 u) j
  have h2 := component_bound D L hInv hL (W.flip (b j)) (4 * c) h1 i
  change ‖W (b i) (b j)‖ ≤ 4 * (4 * c) at h2
  have hw : W (b i) (b j) = a i j := by dsimp only [W, evaluateBilinear]; rw [eval_basis, eval_basis]
  rwa [hw, show (4 : ℝ) * (4 * c) = 16 * c by ring] at h2

run_cmd recordBoundary "RIGHT_INVERSE_TRANSFERS_ACTUAL_LINEAR_AND_BILINEAR_BOUNDS"
private theorem matrix_mul_bound (U V : KMat) : ‖U * V‖ ≤ 2 * ‖U‖ * ‖V‖ := by
  apply (Matrix.norm_le_iff (by positivity)).2
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  calc
    _ ≤ ‖U i 0 * V 0 j‖ + ‖U i 1 * V 1 j‖ := norm_add_le _ _
    _ = ‖U i 0‖ * ‖V 0 j‖ + ‖U i 1‖ * ‖V 1 j‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖U‖ * ‖V‖ + ‖U‖ * ‖V‖ := by
      gcongr <;> apply Matrix.norm_entry_le_entrywise_sup_norm
    _ = _ := by ring

private theorem trace_bound (A : KMat) : ‖Matrix.trace A‖ ≤ 2 * ‖A‖ := by
  rw [Matrix.trace, Fin.sum_univ_two]
  calc
    _ ≤ ‖A 0 0‖ + ‖A 1 1‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ‖A‖ := add_le_add (Matrix.norm_entry_le_entrywise_sup_norm _)
      (Matrix.norm_entry_le_entrywise_sup_norm _)
    _ = _ := by ring

private def cyclic (u : Fin 4 → KMat) (Q : Fin 4 → Fin 4 → KMat) (i j k : Fin 4) : KMat :=
  u i * Q j k + u j * Q k i + u k * Q i j

private theorem cyclic_bound (u : Fin 4 → KMat) (Q : Fin 4 → Fin 4 → KMat)
    (δ D : ℝ) (hδ : 0 ≤ δ) (hu : ∀ i, ‖u i‖ ≤ δ) (hQ : ∀ i j, ‖Q i j‖ ≤ D)
    (i j k : Fin 4) : ‖cyclic u Q i j k‖ ≤ 6 * δ * D := by
  have hProd (l m n : Fin 4) : ‖u l * Q m n‖ ≤ 2 * δ * D :=
    (matrix_mul_bound _ _).trans (by gcongr; exact hu l; exact hQ m n)
  calc
    _ ≤ ‖u i * Q j k‖ + ‖u j * Q k i‖ + ‖u k * Q i j‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * δ * D + 2 * δ * D) + 2 * δ * D :=
      add_le_add (add_le_add (hProd i j k) (hProd j k i)) (hProd k i j)
    _ = _ := by ring

private theorem transgression_bound (u : Fin 4 → KMat) (F G : Fin 4 → Fin 4 → KMat)
    (δ M : ℝ) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hu : ∀ i, ‖u i‖ ≤ δ) (huM : ∀ i, ‖u i‖ ≤ M)
    (hF : ∀ i j, ‖F i j‖ ≤ M) (hG : ∀ i j, ‖G i j‖ ≤ M) (i j k : Fin 4) :
    ‖Matrix.trace (2 • cyclic u F i j k + cyclic u G i j k +
      (2 / 3 : ℂ) • cyclic u (fun i j => u i * u j - u j * u i) i j k)‖ ≤
      48 * δ * (M + 4 * M * M) := by
  let D := M + 4 * M * M
  have hMD : M ≤ D := by dsimp [D]; nlinarith [sq_nonneg M]
  have hQD (p q : Fin 4) : ‖u p * u q - u q * u p‖ ≤ D := by
    have hProd (l m : Fin 4) : ‖u l * u m‖ ≤ 2 * M * M :=
      (matrix_mul_bound _ _).trans (by gcongr; exact huM l; exact huM m)
    have h := (norm_sub_le _ _).trans (add_le_add (hProd p q) (hProd q p))
    dsimp [D]
    linarith
  let X := cyclic u F i j k
  let Y := cyclic u G i j k
  let Z := cyclic u (fun i j => u i * u j - u j * u i) i j k
  have hx : ‖X‖ ≤ 6 * δ * D := cyclic_bound u F δ D hδ hu (fun i j => (hF i j).trans hMD) i j k
  have hy : ‖Y‖ ≤ 6 * δ * D := cyclic_bound u G δ D hδ hu (fun i j => (hG i j).trans hMD) i j k
  have hz : ‖Z‖ ≤ 6 * δ * D := cyclic_bound u _ δ D hδ hu hQD i j k
  have hc : ‖(2 / 3 : ℂ)‖ ≤ 1 := by rw [norm_div]; norm_num
  have hnz : ‖(2 / 3 : ℂ) • Z‖ ≤ ‖Z‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  change ‖Matrix.trace (2 • X + Y + (2 / 3 : ℂ) • Z)‖ ≤ 48 * δ * D
  have hn : ‖2 • X + Y + (2 / 3 : ℂ) • Z‖ ≤ ‖X‖ + ‖X‖ + ‖Y‖ + ‖Z‖ := by
    rw [two_nsmul]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) hnz)
  apply (trace_bound _).trans
  have hu' : ‖2 • X + Y + (2 / 3 : ℂ) • Z‖ ≤
      (6 * δ * D + 6 * δ * D) + 6 * δ * D + 6 * δ * D :=
    hn.trans (add_le_add (add_le_add (add_le_add hx hx) hy) hz)
  linarith


private abbrev relativeCoefficient (a M : OneForm) (i j k : Fin 4) (x : X) : ℂ :=
  Matrix.trace (2 • cyclic (fun l => a l x) (fun l m => curvature M l m x) i j k +
    cyclic (fun l => a l x) (fun l m => covariant a M l m x) i j k +
      (2 / 3 : ℂ) • cyclic (fun l => a l x) (fun l m => comm (a l x) (a m x)) i j k)

private theorem smooth_comm {V : Set X} {f g : X → KMat} (hf : ContDiffOn ℝ ∞ f V)
    (hg : ContDiffOn ℝ ∞ g V) : ContDiffOn ℝ ∞ (fun x => comm (f x) (g x)) V :=
  (smoothMatrixProduct hf hg).sub (smoothMatrixProduct hg hf)

private theorem smooth_curvature {V : Set X} (hV : IsOpen V) (A : OneForm)
    (h : ∀ i, ContDiffOn ℝ ∞ (A i) V) (i j : Fin 4) : ContDiffOn ℝ ∞ (curvature A i j) V :=
  ((smoothDirectional hV (h j) (b i)).sub (smoothDirectional hV (h i) (b j))).add (smooth_comm (h i) (h j))

private theorem smooth_covariant {V : Set X} (hV : IsOpen V) (a M : OneForm)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) V) (hm : ∀ i, ContDiffOn ℝ ∞ (M i) V) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (covariant a M i j) V :=
  (((smoothDirectional hV (ha j) (b i)).sub (smoothDirectional hV (ha i) (b j))).add
    (smooth_comm (hm i) (ha j))).sub (smooth_comm (hm j) (ha i))

private theorem smooth_relative {V : Set X} (hV : IsOpen V) (a M : OneForm)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) V) (hm : ∀ i, ContDiffOn ℝ ∞ (M i) V) (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (relativeCoefficient a M i j k) V := by
  have hCyc (F : Fin 4 → Fin 4 → X → KMat) (hF : ∀ i j, ContDiffOn ℝ ∞ (F i j) V) :
      ContDiffOn ℝ ∞ (fun x => cyclic (fun l => a l x) (fun l m => F l m x) i j k) V :=
    ((smoothMatrixProduct (ha i) (hF j k)).add (smoothMatrixProduct (ha j) (hF k i))).add
      (smoothMatrixProduct (ha k) (hF i j))
  have hCur := hCyc (curvature M) (smooth_curvature hV M hm)
  have hCov := hCyc (covariant a M) (smooth_covariant hV a M ha hm)
  have hSq := hCyc (fun l m x => comm (a l x) (a m x)) (fun l m => smooth_comm (ha l) (ha m))
  apply matrixTraceCLM.contDiff.comp_contDiffOn
  have hScaled := hSq.const_smul (2 / 3 : ℂ)
  simpa only [two_nsmul] using (((hCur.add hCur).add hCov).add hScaled)

private theorem relative_uniform_bounds (C : ℝ) (hC : 0 ≤ C)
    (V : Set X) (hV : IsOpen V) (A a M : OneForm)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) V) (hM : ∀ i, ContDiffOn ℝ ∞ (M i) V)
    (hr : ∀ x ∈ V, radius x ≤ 1)
    (hd : ∀ x ∈ V, ∀ i j, covariant a M i j x = curvature A i j x - curvature M i j x - comm (a i x) (a j x))
    (haB : ∀ x ∈ V, ∀ i, ‖a i x‖ ≤ 4 * C * radius x)
    (hF : ∀ x ∈ V, ∀ i j, ‖curvature A i j x‖ ≤ 16 * C ∧ ‖curvature M i j x‖ ≤ C) :
    ∃ C' ≥ (0 : ℝ), ∀ x ∈ V,
      (∀ i, ‖a i x‖ ≤ C' * radius x) ∧
      (∀ i j, ‖curvature A i j x‖ ≤ C' ∧ ‖curvature M i j x‖ ≤ C' ∧ ‖covariant a M i j x‖ ≤ C') ∧
      (∀ i j k, ContDiffOn ℝ ∞ (relativeCoefficient a M i j k) V ∧
        ‖relativeCoefficient a M i j k x‖ ≤ C' * radius x) := by
  let P := 21 * C + 4 * (4 * C) * (4 * C)
  let Tbound := 48 * (4 * C) * (P + 4 * P * P)
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have ht : 0 ≤ Tbound := by dsimp [Tbound]; positivity
  refine ⟨P + Tbound, add_nonneg hp ht, fun x hx => ?_⟩
  have h4 : 4 * C ≤ P := by dsimp [P]; nlinarith
  have h16 : 16 * C ≤ P := by dsimp [P]; nlinarith
  have hCP : C ≤ P := by dsimp [P]; nlinarith
  have ha0 (i : Fin 4) : ‖a i x‖ ≤ 4 * C :=
    (haB x hx i).trans (by nlinarith [mul_le_mul_of_nonneg_left (hr x hx) (show 0 ≤ 4 * C by positivity)])
  have hD (i j : Fin 4) : ‖covariant a M i j x‖ ≤ P := by
    have hm (l m : Fin 4) : ‖a l x * a m x‖ ≤ 2 * (4 * C) * (4 * C) :=
      (matrix_mul_bound _ _).trans (by gcongr; exact ha0 l; exact ha0 m)
    have hcc : ‖comm (a i x) (a j x)‖ ≤ 4 * (4 * C) * (4 * C) := by
      have h := (norm_sub_le (a i x * a j x) (a j x * a i x)).trans (add_le_add (hm i j) (hm j i))
      change ‖comm (a i x) (a j x)‖ ≤ _
      nlinarith
    rw [hd x hx i j]
    have h := (norm_sub_le (curvature A i j x - curvature M i j x) (comm (a i x) (a j x))).trans
      (add_le_add (norm_sub_le (curvature A i j x) (curvature M i j x)) le_rfl)
    exact h.trans ((add_le_add (add_le_add (hF x hx i j).1 (hF x hx i j).2) hcc).trans (by dsimp [P]; linarith))
  refine ⟨fun i => (haB x hx i).trans (mul_le_mul_of_nonneg_right (h4.trans (le_add_of_nonneg_right ht)) (norm_nonneg _)),
    fun i j => ⟨(hF x hx i j).1.trans (h16.trans (le_add_of_nonneg_right ht)),
      (hF x hx i j).2.trans (hCP.trans (le_add_of_nonneg_right ht)),
      (hD i j).trans (le_add_of_nonneg_right ht)⟩, ?_⟩
  intro i j k
  refine ⟨smooth_relative hV a M ha hM i j k, ?_⟩
  have h := transgression_bound (fun l => a l x) (fun l m => curvature M l m x)
    (fun l m => covariant a M l m x) (4 * C * radius x) P
    (by positivity) hp (haB x hx) (fun i => (ha0 i).trans h4)
    (fun i j => (hF x hx i j).2.trans hCP) hD i j k
  change ‖relativeCoefficient a M i j k x‖ ≤ _ at h
  refine h.trans ?_
  calc
    _ = Tbound * radius x := by dsimp [Tbound]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp) (norm_nonneg _)

run_cmd recordBoundary "TRACE_TRANSRESSION_SMOOTHNESS_AND_LINEAR_RADIUS_BOUND"

private abbrev flatCurvature (A : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (A j) x - dir j (A i) x + A i x * A j x - A j x * A i x

private theorem flat_curvature (A : OneForm) (i j : Fin 4) (x : X) :
    flatCurvature A i j x = curvature A i j x := by
  unfold flatCurvature curvature comm
  abel

private abbrev gaugePull (q : X → X) (A : OneForm) (g h : X → KMat) (i : Fin 4) (x : X) : KMat :=
  g x * pullback q A i x * h x - dir i g x * h x




run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_original_Killing_reference_difference_has_vanishing_relative_coefficients :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let r := fun x : E4 => ‖z4 x‖;
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
let eta := fun (z v : ℂ) => ((star z) * v).im / ‖z‖^2;
let Q := fun (ν : ℕ) (x : E4) =>
  let z := (‖z4 x‖ : ℂ) * unit (z4 x) ^ ν;
  (!₂[x 0,x 1,z.re,z.im] : E4);
let H : K := Matrix.diagonal ![Complex.I,-Complex.I];
let pull := fun (q : E4 → E4) (A : OneForm) (i : Fin 4) (x : E4) =>
  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • A j (q x);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let comm := fun (X Y : K) => X * Y - Y * X;
let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  d i (A j) x - d j (A i) x + comm (A i x) (A j x);
let Da := fun (a M : OneForm) (i j : Fin 4) (x : E4) =>
  d i (a j) x - d j (a i) x + comm (M i x) (a j x) - comm (M j x) (a i x);
let cyc := fun (a : OneForm) (G : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
  a i x * G j k x + a j x * G k i x + a k x * G i j x;
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let omega := (ell : ℝ) / (ν : ℝ);
  let q := Q ν;
  let G : E4 → K := fun x =>
    if z4 x = 0 then 1 else Matrix.diagonal ![unit (z4 x) ^ (-(ell : ℤ)),unit (z4 x)^ell];
  let Gi : E4 → K := fun x => (G x).conjTranspose;
  ∀ (U : Set E4), IsOpen U →
    (∀ x ∈ U, z4 x ≠ 0 ∧ r x ≤ 1) →
    let V := q '' U;
    IsOpen V →
    (∀ x ∈ U, ∃ L : E4 →L[ℝ] E4,
      (fderiv ℝ q x).comp L = ContinuousLinearMap.id ℝ E4 ∧ ‖L‖ ≤ 1) →
    ∀ (Aup A B : OneForm),
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (Aup i) U ∧
        ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
      (∀ y ∈ V, ∀ i : Fin 4, ∃ v : Fin 2 → ℂ, B i y = Matrix.diagonal v) →
      (∀ x ∈ U, ∀ i : Fin 4,
        Aup i x = G x * pull q A i x * Gi x - d i G x * Gi x) →
      ∀ C : ℝ, 0 ≤ C →
        (∀ x ∈ U,
          (∀ i : Fin 4, ‖Aup i x - pull q B i x‖ ≤ C * r x) ∧
          (∀ i j : Fin 4, ‖F Aup i j x‖ ≤ C ∧ ‖F B i j (q x)‖ ≤ C)) →
        let M : OneForm := fun i y => B i y - (omega * eta (z4 y) (z4 (b i))) • H;
        let a : OneForm := fun i y => A i y - M i y;
        let T := fun i j k y => Matrix.trace
          (2 • cyc a (F M) i j k y + cyc a (Da a M) i j k y +
            (2 / 3 : ℂ) • cyc a (fun i j y => comm (a i y) (a j y)) i j k y);
        (∀ y ∈ V, ∀ i j : Fin 4, F M i j y = F B i j y ∧
          Da a M i j y = F A i j y - F M i j y - comm (a i y) (a j y)) ∧
        (∀ x ∈ U, ∀ i : Fin 4,
          pull q a i x = Gi x * (Aup i x - pull q B i x) * G x) ∧
        ∃ C' ≥ (0 : ℝ), ∀ y ∈ V,
          (∀ i : Fin 4, ‖a i y‖ ≤ C' * r y) ∧
          (∀ i j : Fin 4, ‖F A i j y‖ ≤ C' ∧ ‖F M i j y‖ ≤ C' ∧
            ‖Da a M i j y‖ ≤ C') ∧
          (∀ i j k : Fin 4, ContDiffOn ℝ ∞ (T i j k) V ∧ ‖T i j k y‖ ≤ C' * r y)
:= by
  intro E4 K Form basis z4 r unit eta Q H₀ pull d comm₀ F Da cyc ν ell hEll hLt wgt q G Gi
    U hU hNear V hV hInverse Aup A B hSmooth hDiag hGauge C hC hBounds M a T
  have hUreg : U ⊆ regular := fun x hx => (hNear x hx).1
  have hMap : MapsTo q U V := fun x hx => ⟨x, hx, rfl⟩
  obtain ⟨hGS, hGinv, hCoords, hLogs⟩ :=
    OriginalKillingLogDerivativeIsThePrescribedAngularResidue.the_original_Killing_log_derivative_is_the_prescribed_angular_residue
      ν ell hEll hLt
  have hCoordinate : AngularCoordinates := hCoords
  have hVreg : V ⊆ regular := by
    rintro y ⟨x, hx, rfl⟩
    exact (hLogs x (hUreg hx) 0).1
  have hVG (x : X) (hx : x ∈ U) : G x * Gi x = 1 ∧ Gi x * G x = 1 :=
    ⟨(hGinv x (hUreg hx)).2, (hGinv x (hUreg hx)).1⟩
  have hGeometry :=
    OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian
  have hq : ContDiffOn ℝ ∞ q U := (hGeometry.1 ν).1.mono hUreg
  have hG : ContDiffOn ℝ ∞ G U := hGS.mono hUreg
  have hGi : ContDiffOn ℝ ∞ Gi U := by
    change ContDiffOn ℝ ∞ (fun x => (G x).conjTranspose) U
    let adj : KMat →ₗ[ℝ] KMat :=
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun c M => by simpa only [RingHom.id_apply, star_trivial] using Matrix.conjTranspose_smul c M }
    exact adj.toContinuousLinearMap.contDiff.comp_contDiffOn hG
  have hModel (i : Fin 4) : ContDiffOn ℝ ∞ (M i) V :=
    smooth_model hCoordinate hVreg wgt B (fun j => (hSmooth j).2.2) i
  have hDiff (i : Fin 4) : ContDiffOn ℝ ∞ (a i) V := ((hSmooth i).2.1).sub (hModel i)
  have hFM (y : X) (hy : y ∈ V) (i j : Fin 4) : curvature M i j y = curvature B i j y :=
    model_curvature hV hVreg hCoordinate wgt B (fun k => (hSmooth k).2.2) hy (hDiag y hy) i j
  have hDa (y : X) (hy : y ∈ V) (i j : Fin 4) :
      covariant a M i j y = curvature A i j y - curvature M i j y - comm (a i y) (a j y) :=
    covariant_difference hV A M (fun k => (hSmooth k).2.1) hModel hy i j
  have hRadius (x : X) (hx : x ∈ U) : radius (q x) = radius x := radius_cover ν (hUreg hx)
  have hVRadius (y : X) (hy : y ∈ V) : radius y ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hRadius x hx]
    exact (hNear x hx).2
  have hCancel (x : X) (hx : x ∈ U) (i : Fin 4) :
      pullback q a i x = Gi x * (Aup i x - pullback q B i x) * G x := by
    obtain ⟨u, hGu, _, _⟩ := killing_diag ell (hUreg hx)
    have hGu' : G x = Matrix.diagonal u := hGu
    have hCom : pullback q B i x * G x = G x * pullback q B i x := by
      rw [hGu']
      exact diagonal_pull_commute q B x u (hDiag (q x) (hMap hx)) i
    exact killed_reference_cancel hCoordinate q Aup A B G Gi wgt x i (hVG x hx).2
      (hGauge x hx i) (hLogs x (hUreg hx) (basis i)).2.2.2 hCom
  have h845 :=
    OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
      U V q A G Gi hU hV hMap hq (fun i => (hSmooth i).2.1) hG hGi hVG
  have hPull (x : X) (hx : x ∈ U) (i j : Fin 4) : curvature (pullback q A) i j x =
      ∑ k : Fin 4, ∑ l : Fin 4, ((dir i q x) k * (dir j q x) l) • curvature A k l (q x) := by
    have h := h845.2.1 x hx i j
    change flatCurvature (pullback q A) i j x =
      ∑ k : Fin 4, ∑ l : Fin 4, ((dir i q x) k * (dir j q x) l) • flatCurvature A k l (q x) at h
    simpa only [flat_curvature] using h
  have hGCurv (x : X) (hx : x ∈ U) (i j : Fin 4) :
      curvature Aup i j x = G x * curvature (pullback q A) i j x * Gi x := by
    have h := h845.2.2.1 x hx i j
    change flatCurvature (gaugePull q A G Gi) i j x =
      G x * flatCurvature (pullback q A) i j x * Gi x at h
    exact (curvature_congr_open hU Aup (gaugePull q A G Gi) hGauge hx i j).trans
      (by simpa only [flat_curvature] using h)
  have hEstimate (y : X) (hy : y ∈ V) :
      (∀ i, ‖a i y‖ ≤ 4 * C * radius y) ∧
      (∀ i j, ‖curvature A i j y‖ ≤ 16 * C ∧ ‖curvature M i j y‖ ≤ C) := by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨L, hL, hNormL⟩ := hInverse x hx
    obtain ⟨u, hGd, hGid, hu⟩ := killing_diag ell (hUreg hx)
    have hGd' : G x = Matrix.diagonal u := hGd
    have hGid' : Gi x = Matrix.diagonal (fun i => star (u i)) := hGid
    have hStar (i : Fin 2) : ‖star (u i)‖ = 1 := by simpa only [norm_star] using hu i
    have hIso (P : KMat) : ‖Gi x * P * G x‖ = ‖P‖ := by
      rw [hGid', hGd']
      exact diagonal_isometry _ _ hStar hu P
    have hIso' (P : KMat) : ‖G x * P * Gi x‖ = ‖P‖ := by
      rw [hGid', hGd']
      exact diagonal_isometry _ _ hu hStar P
    have hBda (i : Fin 4) : ‖pullback q a i x‖ ≤ C * radius x := by
      rw [hCancel x hx i, hIso]
      exact (hBounds x hx).1 i
    have hBcurv (i j : Fin 4) :
        ‖∑ k : Fin 4, ∑ l : Fin 4, ((dir i q x) k * (dir j q x) l) • curvature A k l (q x)‖ ≤ C := by
      have h : ‖curvature Aup i j x‖ ≤ C := ((hBounds x hx).2 i j).1
      rwa [hGCurv x hx i j, hIso', hPull x hx i j] at h
    constructor
    · intro i
      have hi := difference_bound_from_pull (fderiv ℝ q x) L hL hNormL (fun j => a j (q x))
        (C * radius x) hBda i
      rwa [mul_assoc, hRadius x hx]
    · intro i j
      refine ⟨curvature_bound_from_pull (fderiv ℝ q x) L hL hNormL
        (fun k l => curvature A k l (q x)) C hBcurv i j, ?_⟩
      rw [hFM _ (hMap hx) i j]
      exact ((hBounds x hx).2 i j).2
  exact ⟨fun y hy i j => ⟨hFM y hy i j, hDa y hy i j⟩, hCancel,
    relative_uniform_bounds C hC V hV A a M hDiff hModel hVRadius hDa
      (fun y hy => (hEstimate y hy).1) (fun y hy => (hEstimate y hy).2)⟩



run_cmd recordBoundary "ORIGINAL_MODEL_CANCELLATION_AND_UNIFORM_RELATIVE_COEFFICIENTS_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalKillingReferenceDifferenceHasVanishingRelativeCoefficients
