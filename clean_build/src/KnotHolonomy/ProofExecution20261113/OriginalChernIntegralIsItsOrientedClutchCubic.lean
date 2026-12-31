import KnotHolonomy.ProofExecution20261113.S4OriginalRoundVolumeInItsTwoOrientedFourBalls
import KnotHolonomy.ProofExecution20261113.OriginalChernSimonsGaugeTransitionTransgression
import KnotHolonomy.ProofExecution20261113.ExactThreeFormHasZeroIntegralOnTheOriginalClosedEquator
import KnotHolonomy.ProofExecution20261113.TwoOriginalFourBallStokesIntegralsHaveTheirCommonOrientedEquator

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators ContDiff InnerProductSpace _root_.Topology Interval Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalChernIntegralIsItsOrientedClutchCubic

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B800:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_03e99fb768cb_B800_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E := S4StereographicMetric.E4
private abbrev D := Metric.closedBall (0 : E) 1
private abbrev Equator := Metric.sphere (0 : E) 1
private abbrev S := ↥Equator
private abbrev σ : Measure S := (volume : Measure E).toSphere
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev AForm := Fin 4 → E → K
private abbrev CForm := Fin 4 → Fin 4 → Fin 4 → E → ℂ
private abbrev basis := S4StereographicMetric.basis
private abbrev euclideanBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
private abbrev R : E ≃ₗᵢ[ℝ] E := RoundS4CyclicGeometry.reflectionIsometry

private def coord (i : Fin 4) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private def dir {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i : Fin 4) (f : E → W) (x : E) : W := fderiv ℝ f x (basis i)

private def kelvin (x : E) : E := (‖x‖ ^ 2 : ℝ)⁻¹ • S4StereographicMetric.reflection x

private def p (i j : Fin 4) (x : E) : ℝ := (fderiv ℝ kelvin x (basis i)) j

private def pull (A : AForm) (i : Fin 4) (x : E) : K :=
  ∑ j : Fin 4, p i j x • A j (kelvin x)

private def pull3 (C : CForm) (i j k : Fin 4) (x : E) : ℂ :=
  ∑ l : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
    ((p i l x * p j m x * p k n x : ℝ) : ℂ) * C l m n (kelvin x)

private def da (A : AForm) (i j : Fin 4) (x : E) : K :=
  dir i (A j) x - dir j (A i) x

private def altProduct (X Y Z : K) : K :=
  X * Y * Z + Y * Z * X + Z * X * Y - X * Z * Y - Z * Y * X - Y * X * Z

private def CS (A : AForm) (i j k : Fin 4) (x : E) : ℂ := Matrix.trace
  (A i x * da A j k x + A j x * da A k i x + A k x * da A i j x +
    (2 / 3 : ℂ) • altProduct (A i x) (A j x) (A k x))

private def flux (C : CForm) (u : S) : ℂ :=
  ((u : E) 0 : ℂ) * C 1 2 3 u - ((u : E) 1 : ℂ) * C 0 2 3 u +
    ((u : E) 2 : ℂ) * C 0 1 3 u - ((u : E) 3 : ℂ) * C 0 1 2 u

private def dCS (A : AForm) (x : E) : ℂ :=
  dir 0 (CS A 1 2 3) x - dir 1 (CS A 0 2 3) x +
    dir 2 (CS A 0 1 3) x - dir 3 (CS A 0 1 2) x

private def reflectSign (i : Fin 4) : ℂ := if i = 0 then -1 else 1

private def reflectPull (C : CForm) (i j k : Fin 4) (x : E) : ℂ :=
  reflectSign i * reflectSign j * reflectSign k * C i j k (S4StereographicMetric.reflection x)

private theorem basis_eq (i : Fin 4) : euclideanBasis i = basis i :=
  EuclideanSpace.basisFun_apply (Fin 4) ℝ i

private theorem basis_rebuild (v : E) : (∑ i : Fin 4, v i • basis i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem reflection_actual (x : E) : R x = S4StereographicMetric.reflection x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [R, RoundS4CyclicGeometry.reflectionIsometry, RoundS4CyclicGeometry.reflectFirst,
    S4StereographicMetric.reflection, PiLp.toLp_apply]

private theorem reflection_twice (x : E) : R (R x) = x := R.symm_apply_apply x

private theorem unit_norm (u : S) : ‖(u : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

private theorem kelvin_eq_on_equator (u : S) : kelvin (u : E) = R (u : E) := by
  simp [kelvin, unit_norm u, reflection_actual]

private theorem kelvin_norm_sq {x : E} (hx : x ≠ 0) :
    ‖kelvin x‖ ^ 2 = (‖x‖ ^ 2 : ℝ)⁻¹ := by
  have hn := norm_pos_iff.mpr hx
  rw [kelvin, ← reflection_actual, norm_smul, R.norm_map, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hn 2))]
  field_simp

private theorem kelvin_overlap (c : Bool) (x : E) (hx : x ≠ 0) :
    S4StereographicMetric.sphereMap (!c) (kelvin x) = S4StereographicMetric.sphereMap c x := by
  have hr : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hp : 0 < 1 + (‖x‖ ^ 2 : ℝ)⁻¹ := by positivity
  have hq : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hX : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := hq.ne'
  have hX' : (1 : ℝ) + (‖x‖ ^ 2)⁻¹ ≠ 0 := hp.ne'
  have hi : S4StereographicMetric.reflection (kelvin x) = (‖x‖^2 : ℝ)⁻¹ • x := by
    rw [kelvin, ← reflection_actual, ← reflection_actual, R.map_smul, reflection_twice]
  have hzero (a : E) : ((S4StereographicMetric.sphereMap false a : S4StereographicMetric.E5) 0) =
      (1 - ‖a‖^2) / (1 + ‖a‖^2) := rfl
  have hone (a : E) : ((S4StereographicMetric.sphereMap true a : S4StereographicMetric.E5) 0) =
      (‖a‖^2 - 1) / (1 + ‖a‖^2) := rfl
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  cases c
  · refine Fin.cases ?_ (fun j => ?_) i
    · change ((S4StereographicMetric.sphereMap true (kelvin x) : S4StereographicMetric.E5) 0) =
        ((S4StereographicMetric.sphereMap false x : S4StereographicMetric.E5) 0)
      rw [hone, hzero, kelvin_norm_sq hx]
      field_simp [hr.ne']
      ring
    · change 2 * S4StereographicMetric.reflection (kelvin x) j / (1 + ‖kelvin x‖^2) =
        2 * x j / (1 + ‖x‖^2)
      rw [hi, kelvin_norm_sq hx]
      change 2 * ((‖x‖^2)⁻¹ * x j) / (1 + (‖x‖^2)⁻¹) = _
      field_simp [hr.ne']
      ring
  · refine Fin.cases ?_ (fun j => ?_) i
    · change ((S4StereographicMetric.sphereMap false (kelvin x) : S4StereographicMetric.E5) 0) =
        ((S4StereographicMetric.sphereMap true x : S4StereographicMetric.E5) 0)
      rw [hzero, hone, kelvin_norm_sq hx]
      field_simp [hr.ne']
      ring
    · change 2 * kelvin x j / (1 + ‖kelvin x‖^2) =
        2 * S4StereographicMetric.reflection x j / (1 + ‖x‖^2)
      rw [kelvin_norm_sq hx]
      change 2 * ((‖x‖^2)⁻¹ * S4StereographicMetric.reflection x j) / (1 + (‖x‖^2)⁻¹) = _
      field_simp [hr.ne']
      ring

private theorem kelvin_smoothAt {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ kelvin x := by
  have hN : ContDiff ℝ ∞ (fun x : E => ‖x‖^2) := contDiff_norm_sq ℝ
  have hR : ContDiff ℝ ∞ (fun x : E => R x) := R.toLinearIsometry.toContinuousLinearMap.contDiff
  have hF : kelvin = (fun y : E => (‖y‖^2 : ℝ)⁻¹ • R y) := by
    funext y
    rw [kelvin, reflection_actual]
  rw [hF]
  exact (hN.contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).smul hR.contDiffAt

private theorem kelvin_derivative {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ kelvin x v =
      (‖x‖ ^ 2 : ℝ)⁻¹ • R v - (2 * inner ℝ x v / (‖x‖^2)^2) • R x := by
  have hN := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hInv := (hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt x hN
  have hR := R.toLinearIsometry.toContinuousLinearMap.hasFDerivAt (x := x)
  have hF := (hInv.smul hR).fderiv
  have hDeriv : fderiv ℝ kelvin x =
      (‖x‖ ^ 2 : ℝ)⁻¹ • R.toLinearIsometry.toContinuousLinearMap +
        ((-((‖x‖^2)^2)⁻¹) • (2 • innerSL ℝ x)).smulRight (R x) := by
    have hFn : kelvin =
        ((fun y : ℝ => y⁻¹) ∘ (fun y : E => ‖y‖^2)) •
          (⇑R.toLinearIsometry.toContinuousLinearMap) := by
      funext y
      change (‖y‖^2 : ℝ)⁻¹ • S4StereographicMetric.reflection y = (‖y‖^2 : ℝ)⁻¹ • R y
      rw [reflection_actual]
    rw [hFn]
    exact hF
  rw [hDeriv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  have hTwo : 2 • inner ℝ x v = 2 * inner ℝ x v := by simp [two_mul]
  rw [hTwo]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

private theorem kelvin_derivative_equator (u : S) (i : Fin 4) :
    fderiv ℝ kelvin (u : E) (basis i) =
      R (basis i) - (2 * (u : E) i) • R (u : E) := by
  have h0 : (u : E) ≠ 0 := by
    intro h
    simpa [h] using unit_norm u
  rw [kelvin_derivative h0, unit_norm u]
  have hb : inner ℝ (u : E) (basis i) = (u : E) i := by
    simp [basis, S4StereographicMetric.basis, EuclideanSpace.inner_single_right]
  simp [hb]

run_cmd recordBoundary "ACTUAL_REFLECTED_KELVIN_CHART_AND_DERIVATIVE_CHECKED"

private def fromCoord {W : Type} [AddCommMonoid W] [Module ℝ W] (A : Fin 4 → W) : E →ₗ[ℝ] W :=
  euclideanBasis.constr ℝ A

private theorem fromCoord_basis {W : Type} [AddCommMonoid W] [Module ℝ W]
    (A : Fin 4 → W) (i : Fin 4) : fromCoord A (basis i) = A i := by
  rw [← basis_eq, fromCoord]
  exact euclideanBasis.constr_basis ℝ A i

private theorem fromCoord_value {W : Type} [AddCommMonoid W] [Module ℝ W]
    (A : Fin 4 → W) (v : E) : fromCoord A v = ∑ i : Fin 4, v i • A i := by
  calc
    _ = fromCoord A (∑ i : Fin 4, v i • basis i) := congrArg (fromCoord A) (basis_rebuild v).symm
    _ = _ := by simp only [map_sum, map_smul, fromCoord_basis]

private def fromCoord2 {W : Type} [AddCommMonoid W] [Module ℝ W]
    (A : Fin 4 → Fin 4 → W) : E →ₗ[ℝ] E →ₗ[ℝ] W :=
  fromCoord (fun i => fromCoord (A i))

private def fromCoord3 {W : Type} [AddCommMonoid W] [Module ℝ W]
    (A : Fin 4 → Fin 4 → Fin 4 → W) : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] W :=
  fromCoord (fun i => fromCoord2 (A i))

private theorem fromCoord2_basis {W : Type} [AddCommMonoid W] [Module ℝ W]
    (A : Fin 4 → Fin 4 → W) (i j : Fin 4) : fromCoord2 A (basis i) (basis j) = A i j := by
  simp only [fromCoord2, fromCoord_basis]

private theorem fromCoord3_basis {W : Type} [AddCommMonoid W] [Module ℝ W]
    (A : Fin 4 → Fin 4 → Fin 4 → W) (i j k : Fin 4) :
    fromCoord3 A (basis i) (basis j) (basis k) = A i j k := by
  simp only [fromCoord3, fromCoord_basis, fromCoord2_basis]

private theorem fromCoord2_value {W : Type} [AddCommMonoid W] [Module ℝ W]
    (A : Fin 4 → Fin 4 → W) (u v : E) :
    fromCoord2 A u v = ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) • A i j := by
  simp only [fromCoord2, fromCoord_value, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]

private theorem fromCoord3_value {W : Type} [AddCommMonoid W] [Module ℝ W]
    (A : Fin 4 → Fin 4 → Fin 4 → W) (u v w : E) :
    fromCoord3 A u v w = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (u i * v j * w k) • A i j k := by
  simp only [fromCoord3, fromCoord_value, LinearMap.sum_apply, LinearMap.smul_apply,
    fromCoord2_value, Finset.smul_sum, smul_smul, mul_assoc]

private theorem smoothAtOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set E} {f : E → W} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {x : E} (hx : x ∈ O) : ContDiffAt ℝ ∞ f x :=
  (hf x hx).contDiffAt (hO.mem_nhds hx)

private theorem diffAtOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set E} {f : E → W} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {x : E} (hx : x ∈ O) : DifferentiableAt ℝ f x :=
  (smoothAtOn hO hf hx).differentiableAt (by simp)

private theorem smooth_dir_on {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set E} {f : E → W} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (i : Fin 4) : ContDiffOn ℝ ∞ (dir i f) O :=
  (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

private theorem mixed_dir_on {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set E} {f : E → W} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {x : E} (hx : x ∈ O) (i j : Fin 4) : dir i (dir j f) x = dir j (dir i f) x := by
  have hEval (v : E) : fderiv ℝ (fun y => fderiv ℝ f y v) x =
      (ContinuousLinearMap.apply ℝ W v).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp x
      (diffAtOn hO (hf.fderiv_of_isOpen hO (by simp)) hx).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ f y (basis j)) x (basis i) =
    fderiv ℝ (fun y => fderiv ℝ f y (basis i)) x (basis j)
  rw [hEval (basis j), hEval (basis i)]
  exact (smoothAtOn hO hf hx).isSymmSndFDerivAt (by simp) _ _

private theorem kelvin_smoothOn {O : Set E} (h0 : (0 : E) ∉ O) : ContDiffOn ℝ ∞ kelvin O :=
  fun _ hx => (kelvin_smoothAt (fun h => h0 (h ▸ hx))).contDiffWithinAt

private theorem pull_value (A : AForm) (i : Fin 4) (x : E) :
    pull A i x = fromCoord (fun l => A l (kelvin x)) (fderiv ℝ kelvin x (basis i)) := by
  rw [fromCoord_value]
  rfl

private theorem algebraMap_complex (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := rfl

private theorem pull3_value (C : CForm) (i j k : Fin 4) (x : E) :
    pull3 C i j k x = fromCoord3 (fun l m n => C l m n (kelvin x))
      (fderiv ℝ kelvin x (basis i)) (fderiv ℝ kelvin x (basis j)) (fderiv ℝ kelvin x (basis k)) := by
  rw [fromCoord3_value, pull3]
  simp only [Algebra.smul_def, algebraMap_complex, p]

private theorem pull_da {O U : Set E} (A : AForm)
    (hO : IsOpen O) (hU : IsOpen U) (h0 : (0 : E) ∉ O)
    (hMap : MapsTo kelvin O U) (hA : ∀ l, ContDiffOn ℝ ∞ (A l) U)
    {x : E} (hx : x ∈ O) (i j : Fin 4) :
    da (pull A) i j x = fromCoord2 (fun l m => da A l m (kelvin x))
      (fderiv ℝ kelvin x (basis i)) (fderiv ℝ kelvin x (basis j)) := by
  have hφ : ContDiffOn ℝ ∞ kelvin O := kelvin_smoothOn h0
  have hp (i n : Fin 4) : ContDiffOn ℝ ∞ (p i n) O :=
    (coord n).contDiff.comp_contDiffOn (smooth_dir_on hO hφ i)
  have hSecond (a l n : Fin 4) : dir a (p l n) x = coord n (dir a (dir l kelvin) x) :=
    congrArg (fun F : E →L[ℝ] ℝ => F (basis a))
      ((coord n).hasFDerivAt.comp x (diffAtOn hO (smooth_dir_on hO hφ l) hx).hasFDerivAt).fderiv
  have hSym (a l n : Fin 4) : dir a (p l n) x = dir l (p a n) x := by
    rw [hSecond, hSecond, mixed_dir_on hO hφ hx a l]
  have hDφ := (diffAtOn hO hφ hx).hasFDerivAt
  have hD (a n : Fin 4) :
      fderiv ℝ (A n) (kelvin x) (fderiv ℝ kelvin x (basis a)) =
        ∑ l : Fin 4, p a l x • dir l (A n) (kelvin x) := by
    calc
      _ = fderiv ℝ (A n) (kelvin x) (∑ l : Fin 4, p a l x • basis l) :=
        congrArg (fderiv ℝ (A n) (kelvin x)) (basis_rebuild _).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro m _
        exact map_smul (fderiv ℝ (A n) (kelvin x)) _ _
  have hPullDerivative (a l : Fin 4) :
      dir a (pull A l) x =
        (∑ n : Fin 4, dir a (p l n) x • A n (kelvin x)) +
          ∑ n : Fin 4, p l n x • ∑ m : Fin 4, p a m x • dir m (A n) (kelvin x) := by
    have hTerm (n : Fin 4) : HasFDerivAt (fun y => p l n y • A n (kelvin y))
        (p l n x • ((fderiv ℝ (A n) (kelvin x)).comp (fderiv ℝ kelvin x)) +
          (fderiv ℝ (p l n) x).smulRight (A n (kelvin x))) x :=
      (diffAtOn hO (hp l n) hx).hasFDerivAt.smul
        ((diffAtOn hU (hA n) (hMap hx)).hasFDerivAt.comp x hDφ)
    have hS : fderiv ℝ (pull A l) x =
        ∑ n : Fin 4, (p l n x • ((fderiv ℝ (A n) (kelvin x)).comp (fderiv ℝ kelvin x)) +
          (fderiv ℝ (p l n) x).smulRight (A n (kelvin x))) :=
      (HasFDerivAt.fun_sum fun n _ => hTerm n).fderiv
    refine (congrArg (fun L : E →L[ℝ] K => L (basis a)) hS).trans ?_
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, Finset.sum_add_distrib]
    change (∑ n : Fin 4, p l n x • fderiv ℝ (A n) (kelvin x) (fderiv ℝ kelvin x (basis a))) +
      (∑ n : Fin 4, dir a (p l n) x • A n (kelvin x)) = _
    simp_rw [hD]
    abel
  have hForward :
      (∑ n : Fin 4, p j n x • ∑ l : Fin 4, p i l x • dir l (A n) (kelvin x)) =
        ∑ l : Fin 4, ∑ n : Fin 4, (p i l x * p j n x) • dir l (A n) (kelvin x) := by
    calc
      _ = ∑ n : Fin 4, ∑ l : Fin 4, (p i l x * p j n x) • dir l (A n) (kelvin x) := by
        simp_rw [Finset.smul_sum, smul_smul, mul_comm]
      _ = _ := Finset.sum_comm
  have hBackward :
      (∑ l : Fin 4, p i l x • ∑ n : Fin 4, p j n x • dir n (A l) (kelvin x)) =
        ∑ l : Fin 4, ∑ n : Fin 4, (p i l x * p j n x) • dir n (A l) (kelvin x) := by
    simp_rw [Finset.smul_sum, smul_smul]
  rw [da, hPullDerivative, hPullDerivative, hForward, hBackward]
  have hMatch : (∑ n : Fin 4, dir i (p j n) x • A n (kelvin x)) =
      ∑ n : Fin 4, dir j (p i n) x • A n (kelvin x) := by
    simp_rw [hSym i j]
  rw [hMatch, add_sub_add_left_eq_sub, fromCoord2_value]
  simp only [← Finset.sum_sub_distrib, ← smul_sub, da, p]

run_cmd recordBoundary "ACTUAL_ONE_FORM_AND_EXTERIOR_DERIVATIVE_PULLBACK"

private def traceR : K →ₗ[ℝ] ℂ := Matrix.traceLinearMap (Fin 2) ℝ ℂ

private def csEvaluate (A : E →ₗ[ℝ] K) (F : E →ₗ[ℝ] E →ₗ[ℝ] K) (u v w : E) : ℂ :=
  traceR (A u * F v w + A v * F w u + A w * F u v + (2 / 3 : ℂ) • altProduct (A u) (A v) (A w))

run_cmd recordBoundary "CHECK_CS_CYCLE"
set_option maxHeartbeats 240000 in
private theorem cs_cycle (A : E →ₗ[ℝ] K) (F : E →ₗ[ℝ] E →ₗ[ℝ] K) (u v w : E) :
    csEvaluate A F u v w = csEvaluate A F v w u := by
  unfold csEvaluate altProduct
  apply congrArg traceR
  simp only [smul_add, smul_sub]
  abel

run_cmd recordBoundary "CHECK_CS_ADD_FIRST"
set_option maxHeartbeats 240000 in
private theorem cs_add_first (A : E →ₗ[ℝ] K) (F : E →ₗ[ℝ] E →ₗ[ℝ] K) (u u' v w : E) :
    csEvaluate A F (u + u') v w = csEvaluate A F u v w + csEvaluate A F u' v w := by
  unfold csEvaluate altProduct
  rw [← map_add]
  apply congrArg traceR
  simp only [map_add, LinearMap.add_apply, add_mul, mul_add, smul_add, smul_sub]
  abel

run_cmd recordBoundary "CHECK_CS_SMUL_FIRST"
set_option maxHeartbeats 240000 in
private theorem cs_smul_first (A : E →ₗ[ℝ] K) (F : E →ₗ[ℝ] E →ₗ[ℝ] K)
    (r : ℝ) (u v w : E) :
    csEvaluate A F (r • u) v w = r • csEvaluate A F u v w := by
  unfold csEvaluate altProduct
  rw [← map_smul]
  apply congrArg traceR
  simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
    smul_comm r (2 / 3 : ℂ)]

run_cmd recordBoundary "CHECK_CSLAST"
set_option maxHeartbeats 240000 in
private def csLast (A : E →ₗ[ℝ] K) (F : E →ₗ[ℝ] E →ₗ[ℝ] K) (u v : E) : E →ₗ[ℝ] ℂ where
  toFun := csEvaluate A F u v
  map_add' w w' := by
    rw [← cs_cycle A F (w + w') u v, ← cs_cycle A F w u v, ← cs_cycle A F w' u v]
    exact cs_add_first A F w w' u v
  map_smul' r w := by
    rw [← cs_cycle A F (r • w) u v, ← cs_cycle A F w u v]
    exact cs_smul_first A F r w u v

run_cmd recordBoundary "CHECK_CSLASTTWO"
set_option maxHeartbeats 240000 in
private def csLastTwo (A : E →ₗ[ℝ] K) (F : E →ₗ[ℝ] E →ₗ[ℝ] K) (u : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℂ where
  toFun := csLast A F u
  map_add' v v' := by
    apply LinearMap.ext
    intro w
    change csEvaluate A F u (v + v') w = csEvaluate A F u v w + csEvaluate A F u v' w
    rw [cs_cycle A F u (v + v') w, cs_cycle A F u v w, cs_cycle A F u v' w]
    exact cs_add_first A F v v' w u
  map_smul' r v := by
    apply LinearMap.ext
    intro w
    change csEvaluate A F u (r • v) w = r • csEvaluate A F u v w
    rw [cs_cycle A F u (r • v) w, cs_cycle A F u v w]
    exact cs_smul_first A F r v w u

run_cmd recordBoundary "CHECK_CSMULTILINEAR"
set_option maxHeartbeats 240000 in
private def csMultilinear (A : E →ₗ[ℝ] K) (F : E →ₗ[ℝ] E →ₗ[ℝ] K) :
    E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℂ where
  toFun := csLastTwo A F
  map_add' u u' := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact cs_add_first A F u u' v w
  map_smul' r u := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact cs_smul_first A F r u v w

private theorem csMultilinear_apply (A : E →ₗ[ℝ] K) (F : E →ₗ[ℝ] E →ₗ[ℝ] K) (u v w : E) :
    csMultilinear A F u v w = csEvaluate A F u v w := rfl

run_cmd recordBoundary "CHECK_CS_LINEAR_EXTENSION"
set_option maxHeartbeats 240000 in
private theorem cs_linear_extension (A : AForm) (x : E) :
    fromCoord3 (fun i j k => CS A i j k x) =
      csMultilinear (fromCoord (fun i => A i x)) (fromCoord2 (fun i j => da A i j x)) := by
  apply euclideanBasis.ext
  intro i
  apply euclideanBasis.ext
  intro j
  apply euclideanBasis.ext
  intro k
  rw [basis_eq i, basis_eq j, basis_eq k]
  simp only [fromCoord3_basis, csMultilinear_apply, csEvaluate, fromCoord_basis, fromCoord2_basis]
  rfl

run_cmd recordBoundary "CHECK_CS_NATURAL"
set_option maxHeartbeats 240000 in
private theorem cs_natural {O U : Set E} (A : AForm)
    (hO : IsOpen O) (hU : IsOpen U) (h0 : (0 : E) ∉ O)
    (hMap : MapsTo kelvin O U) (hA : ∀ l, ContDiffOn ℝ ∞ (A l) U)
    {x : E} (hx : x ∈ O) (i j k : Fin 4) :
    CS (pull A) i j k x = pull3 (CS A) i j k x := by
  rw [pull3_value, cs_linear_extension, csMultilinear_apply, csEvaluate]
  change traceR (pull A i x * da (pull A) j k x + pull A j x * da (pull A) k i x +
    pull A k x * da (pull A) i j x +
      (2 / 3 : ℂ) • altProduct (pull A i x) (pull A j x) (pull A k x)) = _
  simp only [pull_value, pull_da A hO hU h0 hMap hA hx]

run_cmd recordBoundary "ACTUAL_CHERN_SIMONS_FORM_NATURALITY_CHECKED"

private def matrixMultiply : K →L[ℝ] K →L[ℝ] K :=
  (LinearMap.mk₂ ℝ (fun A B : K => A * B) add_mul smul_mul_assoc mul_add
    (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private theorem smooth_matrix_mul {O : Set E} {f g : E → K}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) O := by
  have h : IsBoundedBilinearMap ℝ (fun z : K × K => z.1 * z.2) :=
    matrixMultiply.isBoundedBilinearMap
  exact h.contDiff.comp_contDiffOn (hf.prodMk hg)

run_cmd recordBoundary "CHECK_CS_SMOOTHON"
set_option maxHeartbeats 240000 in
private theorem cs_smoothOn {O : Set E} (A : AForm) (hO : IsOpen O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (CS A i j k) O := by
  have hDa (a l : Fin 4) : ContDiffOn ℝ ∞ (da A a l) O :=
    (smooth_dir_on hO (hA l) a).sub (smooth_dir_on hO (hA a) l)
  have hM (a l n : Fin 4) : ContDiffOn ℝ ∞ (fun x => A a x * A l x * A n x) O :=
    smooth_matrix_mul (smooth_matrix_mul (hA a) (hA l)) (hA n)
  have hC : ContDiffOn ℝ ∞ (fun x => altProduct (A i x) (A j x) (A k x)) O :=
    (((((hM i j k).add (hM j k i)).add (hM k i j)).sub (hM i k j)).sub (hM k j i)).sub (hM j i k)
  have hScaled : ContDiffOn ℝ ∞ (fun x => (2 / 3 : ℂ) • altProduct (A i x) (A j x) (A k x)) O :=
    (show ContDiffOn ℝ ∞ (fun _ : E => (2 / 3 : ℂ)) O from contDiffOn_const).smul hC
  exact traceR.toContinuousLinearMap.contDiff.comp_contDiffOn
    ((((smooth_matrix_mul (hA i) (hDa j k)).add (smooth_matrix_mul (hA j) (hDa k i))).add
      (smooth_matrix_mul (hA k) (hDa i j))).add hScaled)

private theorem da_skew (A : AForm) (i j : Fin 4) (x : E) : da A j i x = -da A i j x := by
  simp only [da, neg_sub]

run_cmd recordBoundary "CHECK_FROMCOORD2_SKEW"
set_option maxHeartbeats 240000 in
private theorem fromCoord2_skew {A : Fin 4 → Fin 4 → K}
    (hA : ∀ i j, A j i = -A i j) (u v : E) : fromCoord2 A v u = -fromCoord2 A u v := by
  have h : (fromCoord2 A).flip = -fromCoord2 A := by
    apply euclideanBasis.ext
    intro i
    apply euclideanBasis.ext
    intro j
    change fromCoord2 A (euclideanBasis j) (euclideanBasis i) =
      -fromCoord2 A (euclideanBasis i) (euclideanBasis j)
    simp only [basis_eq, fromCoord2_basis]
    exact hA i j
  exact congrArg (fun L : E →ₗ[ℝ] E →ₗ[ℝ] K => L u v) h

private theorem altProduct_swap (X Y Z : K) : altProduct Y X Z = -altProduct X Y Z := by
  unfold altProduct
  abel

run_cmd recordBoundary "CHECK_CS_EVALUATE_SWAP"
set_option maxHeartbeats 240000 in
private theorem cs_evaluate_swap (A : E →ₗ[ℝ] K) (F : E →ₗ[ℝ] E →ₗ[ℝ] K)
    (hF : ∀ u v, F v u = -F u v) (u v w : E) :
    csEvaluate A F v u w = -csEvaluate A F u v w := by
  unfold csEvaluate
  rw [hF w u, hF v w, hF u v, altProduct_swap, ← traceR.map_neg]
  apply congrArg traceR
  simp only [mul_neg, smul_neg]
  abel

private abbrev Triple := E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℂ

run_cmd recordBoundary "CHECK_RADIAL_EXPANSION"
set_option maxHeartbeats 240000 in
private theorem radial_expansion (M : Triple)
    (hCycle : ∀ a b c, M a b c = M b c a) (hSwap : ∀ a b c, M b a c = -M a b c)
    (n a b c : E) (r s t : ℝ) :
    M (a - r • n) (b - s • n) (c - t • n) =
      M a b c - r • M n b c - s • M a n c - t • M a b n := by
  have h₁ (v : E) : M n n v = 0 := by
    linear_combination (1 / 2 : ℂ) * hSwap n n v
  have h₂ (v : E) : M n v n = 0 := (hCycle n v n).trans ((hCycle v n n).trans (h₁ v))
  have h₃ (v : E) : M v n n = 0 := (hCycle v n n).trans (h₁ v)
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, h₁, h₂, h₃,
    smul_zero, sub_zero, smul_sub]

run_cmd recordBoundary "CHECK_RADIAL_FLUX_CANCELS"
set_option maxHeartbeats 240000 in
private theorem radial_flux_cancels (M : Triple)
    (hCycle : ∀ a b c, M a b c = M b c a) (hSwap : ∀ a b c, M b a c = -M a b c)
    (a : Fin 4 → E) (n z : E) :
    let m := fun i : Fin 4 => a i - (2 * z i) • n;
    ((z 0 : ℂ) * M (m 1) (m 2) (m 3) - (z 1 : ℂ) * M (m 0) (m 2) (m 3) +
      (z 2 : ℂ) * M (m 0) (m 1) (m 3) - (z 3 : ℂ) * M (m 0) (m 1) (m 2)) =
    ((z 0 : ℂ) * M (a 1) (a 2) (a 3) - (z 1 : ℂ) * M (a 0) (a 2) (a 3) +
      (z 2 : ℂ) * M (a 0) (a 1) (a 3) - (z 3 : ℂ) * M (a 0) (a 1) (a 2)) := by
  dsimp
  have hLast (v w : E) : M v w n = M n v w := (hCycle n v w).symm
  have hMid (v w : E) : M v n w = -M n v w := hSwap n v w
  simp only [radial_expansion M hCycle hSwap, hLast, hMid, Algebra.smul_def, algebraMap_complex,
    Complex.ofReal_mul]
  ring

private def realReflectSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

private theorem reflection_on_basis (i : Fin 4) : R (basis i) = realReflectSign i • basis i := by
  rw [reflection_actual]
  apply WithLp.ofLp_injective 2
  funext j
  by_cases hj : j = i
  · subst j
    by_cases hi : i = 0 <;> simp [basis, realReflectSign, S4StereographicMetric.reflection,
      S4StereographicMetric.basis, PiLp.toLp_apply, PiLp.single_apply, hi]
  · by_cases hi : i = 0
    · subst i
      simp [basis, realReflectSign, S4StereographicMetric.reflection,
        S4StereographicMetric.basis, PiLp.toLp_apply, PiLp.single_apply, hj]
    · simp [basis, realReflectSign, S4StereographicMetric.reflection,
        S4StereographicMetric.basis, PiLp.toLp_apply, PiLp.single_apply, hi, hj]

private theorem reflection_sign_cast (i : Fin 4) : (realReflectSign i : ℂ) = reflectSign i := by
  by_cases hi : i = 0 <;> simp [realReflectSign, reflectSign, hi]

run_cmd recordBoundary "CHECK_REFLECTED_FLUX_PULL3"
set_option maxHeartbeats 240000 in
private theorem reflected_flux_pull3 (A : AForm) (u : S) :
    flux (pull3 (CS A)) u = flux (reflectPull (CS A)) u := by
  let y := R (u : E)
  let M : Triple := fromCoord3 (fun i j k => CS A i j k y)
  have hM : M = csMultilinear (fromCoord (fun i => A i y)) (fromCoord2 (fun i j => da A i j y)) :=
    cs_linear_extension A y
  have hCycle (a b c : E) : M a b c = M b c a := by
    rw [hM, csMultilinear_apply, csMultilinear_apply]
    exact cs_cycle _ _ a b c
  have hSwap (a b c : E) : M b a c = -M a b c := by
    rw [hM, csMultilinear_apply, csMultilinear_apply]
    exact cs_evaluate_swap _ _ (fromCoord2_skew (fun i j => da_skew A i j y)) a b c
  have hKelvin (i j k : Fin 4) :
      pull3 (CS A) i j k u =
        M (R (basis i) - (2 * (u : E) i) • R (u : E))
          (R (basis j) - (2 * (u : E) j) • R (u : E))
          (R (basis k) - (2 * (u : E) k) • R (u : E)) := by
    rw [pull3_value, kelvin_eq_on_equator, kelvin_derivative_equator,
      kelvin_derivative_equator, kelvin_derivative_equator]
  have hRef (i j k : Fin 4) :
      M (R (basis i)) (R (basis j)) (R (basis k)) = reflectPull (CS A) i j k u := by
    simp only [reflection_on_basis, M, map_smul, LinearMap.smul_apply, fromCoord3_basis]
    simp only [Algebra.smul_def, algebraMap_complex, reflection_sign_cast]
    rw [reflectPull, ← reflection_actual]
    dsimp [y]
    ring
  unfold flux
  simp only [hKelvin, ← hRef]
  exact radial_flux_cancels M hCycle hSwap (fun i => R (basis i)) (R (u : E)) (u : E)

run_cmd recordBoundary "REFLECTED_BOUNDARY_FLUX_RADIAL_TERMS_CANCEL"

private def gauged (A : AForm) (g h : E → K) (i : Fin 4) (x : E) : K :=
  g x * A i x * h x - dir i g x * h x

private def maurerCartan (g h : E → K) (i : Fin 4) (x : E) : K := h x * dir i g x

private def clutch (g h : E → K) (i j k : Fin 4) (x : E) : ℂ :=
  Matrix.trace (altProduct (maurerCartan g h i x) (maurerCartan g h j x) (maurerCartan g h k x))

private def transgression (A : AForm) (g h : E → K) (i j : Fin 4) (x : E) : ℂ :=
  Matrix.trace (maurerCartan g h i x * A j x - maurerCartan g h j x * A i x)

private def exteriorTwo (Q : Fin 4 → Fin 4 → E → ℂ) (i j k : Fin 4) (x : E) : ℂ :=
  dir i (Q j k) x - dir j (Q i k) x + dir k (Q i j) x

private theorem cs_congr_open {O : Set E} {A B : AForm} (hO : IsOpen O)
    (hEq : ∀ x ∈ O, ∀ i, A i x = B i x) {x : E} (hx : x ∈ O) (i j k : Fin 4) :
    CS A i j k x = CS B i j k x := by
  have hGerm (l : Fin 4) : A l =ᶠ[𝓝 x] B l := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hEq y hy l
  have hFirst (l n : Fin 4) : dir l (A n) x = dir l (B n) x :=
    congrArg (fun L : E →L[ℝ] K => L (basis l)) ((hGerm n).fderiv_eq (𝕜 := ℝ))
  unfold CS altProduct da
  simp only [hEq x hx, hFirst]

run_cmd recordBoundary "CHECK_NORMALIZED_CHERN_INTEGRAL"
set_option maxHeartbeats 240000 in
private theorem normalized_chern_integral {Oi Oo O : Set E} (Ai Ao : AForm) (g h : E → K)
    (hOi : IsOpen Oi) (hOo : IsOpen Oo) (hO : IsOpen O)
    (hDi : D ⊆ Oi) (hDo : D ⊆ Oo) (hEq : Equator ⊆ O)
    (hOiSub : O ⊆ Oi) (h0 : (0 : E) ∉ O) (hMap : MapsTo kelvin O Oo)
    (hAi : ∀ i, ContDiffOn ℝ ∞ (Ai i) Oi) (hAo : ∀ i, ContDiffOn ℝ ∞ (Ao i) Oo)
    (hg : ContDiffOn ℝ ∞ g O) (hh : ContDiffOn ℝ ∞ h O)
    (hInv : ∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1)
    (hPull : ∀ x ∈ O, ∀ i, pull Ao i x = gauged Ai g h i x) :
    Integrable (flux (clutch g h)) σ ∧
      (1 / (8 * (Real.pi : ℂ)^2)) *
        ((∫ x in D, dCS Ai x ∂(volume : Measure E)) +
          (∫ x in D, dCS Ao x ∂(volume : Measure E))) =
          (-1 / (24 * (Real.pi : ℂ)^2)) * (∫ u : S, flux (clutch g h) u ∂σ) := by
  obtain ⟨_, hTransSmooth, _, hTransition⟩ :=
    OriginalChernSimonsGaugeTransitionTransgression.the_original_chern_simons_transition_is_maurer_cartan_cubic_plus_exact
      O Ai g h hO (fun i => (hAi i).mono hOiSub) hg hh hInv
  let exactTerm := exteriorTwo (transgression Ai g h)
  have hGauge (x : E) (hx : x ∈ O) (i j k : Fin 4) :
      CS (gauged Ai g h) i j k x - CS Ai i j k x =
        (1 / 3 : ℂ) * clutch g h i j k x + exactTerm i j k x :=
    hTransition x hx i j k
  obtain ⟨hExactInt, hExactZero⟩ :=
    ExactThreeFormHasZeroIntegralOnTheOriginalClosedEquator.the_exact_three_form_integrates_to_zero_on_the_original_closed_equator
      O (transgression Ai g h) hO hEq hTransSmooth
  have hExactI : Integrable (flux exactTerm) σ := hExactInt
  have hExactZ : (∫ u : S, flux exactTerm u ∂σ) = 0 := hExactZero
  obtain ⟨_, _, hIn, hOut, hStokes⟩ :=
    TwoOriginalFourBallStokesIntegralsHaveTheirCommonOrientedEquator.the_two_original_four_ball_integrals_have_their_common_oriented_equator
      Oi Oo (CS Ai) (CS Ao) hOi hOo hDi hDo (cs_smoothOn Ai hOi hAi) (cs_smoothOn Ao hOo hAo)
  have hInI : Integrable (flux (CS Ai)) σ := hIn
  have hOutI : Integrable (flux (reflectPull (CS Ao))) σ := hOut
  have hBallToBoundary :
      (∫ x in D, dCS Ai x ∂(volume : Measure E)) + (∫ x in D, dCS Ao x ∂(volume : Measure E)) =
        ∫ u : S, (flux (CS Ai) u - flux (reflectPull (CS Ao)) u) ∂σ := hStokes
  have hFluxTrans (u : S) :
      flux (reflectPull (CS Ao)) u - flux (CS Ai) u =
        (1 / 3 : ℂ) * flux (clutch g h) u + flux exactTerm u := by
    rw [← reflected_flux_pull3 Ao u]
    have hu : (u : E) ∈ O := hEq u.property
    have hCoeff (i j k : Fin 4) :
        pull3 (CS Ao) i j k u =
          CS Ai i j k u + ((1 / 3 : ℂ) * clutch g h i j k u + exactTerm i j k u) := by
      rw [← cs_natural Ao hO hOo h0 hMap hAo hu, cs_congr_open hO hPull hu]
      linear_combination hGauge (u : E) hu i j k
    unfold flux
    simp only [hCoeff]
    ring
  have hClutchInt : Integrable (flux (clutch g h)) σ :=
    (((hOutI.sub hInI).sub hExactI).const_mul (3 : ℂ)).congr (Eventually.of_forall fun u => by
      change 3 * ((flux (reflectPull (CS Ao)) u - flux (CS Ai) u) - flux exactTerm u) = _
      rw [hFluxTrans]
      ring)
  have hBoundary (u : S) :
      flux (CS Ai) u - flux (reflectPull (CS Ao)) u =
        (-(1 / 3) : ℂ) * flux (clutch g h) u - flux exactTerm u := by
    linear_combination -hFluxTrans u
  have hEqIntegral :
      (∫ x in D, dCS Ai x ∂(volume : Measure E)) + (∫ x in D, dCS Ao x ∂(volume : Measure E)) =
        (-(1 / 3) : ℂ) * ∫ u : S, flux (clutch g h) u ∂σ := by
    rw [hBallToBoundary]
    calc
      _ = ∫ u : S, ((-(1 / 3) : ℂ) * flux (clutch g h) u - flux exactTerm u) ∂σ :=
        integral_congr_ae (Eventually.of_forall hBoundary)
      _ = _ := by rw [integral_sub (hClutchInt.const_mul _) hExactI, integral_const_mul, hExactZ, sub_zero]
  refine ⟨hClutchInt, ?_⟩
  rw [hEqIntegral]
  have hPi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hPi]
  ring

run_cmd recordBoundary "ACTUAL_GAUGE_EXACT_TERM_STOKES_AND_CHERN_NORMALIZATION"


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_oriented_chern_integral_is_its_clutch_cubic :
let E4 := S4StereographicMetric.E4;
let D := Metric.closedBall (0 : E4) 1;
let eq := Metric.sphere (0 : E4) 1;
let S := ↥eq;
let σ := (volume : Measure E4).toSphere;
let R := S4StereographicMetric.reflection;
let φ := fun x : E4 => (‖x‖ ^ 2 : ℝ)⁻¹ • R x;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let AForm := Fin 4 → E4 → K;
let CForm := Fin 4 → Fin 4 → Fin 4 → E4 → ℂ;
let b := S4StereographicMetric.basis;
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
let p := fun (i j : Fin 4) (x : E4) => (fderiv ℝ φ x (b i)) j;
let pull := fun (A : AForm) (i : Fin 4) (x : E4) =>
  ∑ j : Fin 4, p i j x • A j (φ x);
let pull3 := fun (C : CForm) (i j k : Fin 4) (x : E4) =>
  ∑ l : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
    ((p i l x * p j m x * p k n x : ℝ) : ℂ) * C l m n (φ x);
let da := fun (C : AForm) (i j : Fin 4) (x : E4) => d i (C j) x - d j (C i) x;
let cubic := fun (C : AForm) (i j k : Fin 4) (x : E4) =>
  C i x * C j x * C k x + C j x * C k x * C i x + C k x * C i x * C j x -
    C i x * C k x * C j x - C k x * C j x * C i x - C j x * C i x * C k x;
let CS := fun (A : AForm) (i j k : Fin 4) (x : E4) => Matrix.trace
  (A i x * da A j k x + A j x * da A k i x + A k x * da A i j x + (2 / 3 : ℂ) • cubic A i j k x);
let flux := fun (C : CForm) (u : S) =>
  ((u : E4) 0 : ℂ) * C 1 2 3 u - ((u : E4) 1 : ℂ) * C 0 2 3 u +
    ((u : E4) 2 : ℂ) * C 0 1 3 u - ((u : E4) 3 : ℂ) * C 0 1 2 u;
let dCS := fun (A : AForm) (x : E4) =>
  dc 0 (CS A 1 2 3) x - dc 1 (CS A 0 2 3) x +
    dc 2 (CS A 0 1 3) x - dc 3 (CS A 0 1 2) x;
(∀ c : Bool, ∀ x : E4, x ≠ 0 →
  S4StereographicMetric.sphereMap (!c) (φ x) = S4StereographicMetric.sphereMap c x) ∧
∀ (Oi Oo O : Set E4) (Ai Ao : AForm) (g h : E4 → K),
  IsOpen Oi → IsOpen Oo → IsOpen O → D ⊆ Oi → D ⊆ Oo → eq ⊆ O →
  O ⊆ Oi → (0 : E4) ∉ O → MapsTo φ O Oo →
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (Ai i) Oi ∧ ContDiffOn ℝ ∞ (Ao i) Oo) →
  ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
  (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
  (∀ x ∈ O, ∀ i : Fin 4,
    pull Ao i x = g x * Ai i x * h x - d i g x * h x) →
  let θ := fun (i : Fin 4) (x : E4) => h x * d i g x;
  let T := fun (i j k : Fin 4) (x : E4) => Matrix.trace (cubic θ i j k x);
  (∀ x ∈ O, ∀ i j k : Fin 4, CS (pull Ao) i j k x = pull3 (CS Ao) i j k x) ∧
  Integrable (flux T) σ ∧
  (1 / (8 * (Real.pi : ℂ)^2)) *
    ((∫ x in D, dCS Ai x ∂(volume : Measure E4)) +
      (∫ x in D, dCS Ao x ∂(volume : Measure E4))) =
    (-1 / (24 * (Real.pi : ℂ)^2)) * (∫ u : S, flux T u ∂σ)
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro E4 D eq S σ R φ K AForm CForm basis d dc p pull pull3 da cubic CS flux dCS
  refine ⟨kelvin_overlap, ?_⟩
  intro Oi Oo O Ai Ao g h hOi hOo hO hDi hDo hEq hSub h0 hMap hSmooth hg hh hInv hGauge θ T
  have hAi (i : Fin 4) : ContDiffOn ℝ ∞ (Ai i) Oi := (hSmooth i).1
  have hAo (i : Fin 4) : ContDiffOn ℝ ∞ (Ao i) Oo := (hSmooth i).2
  refine ⟨fun x hx i j k => cs_natural Ao hO hOo h0 hMap hAo hx i j k, ?_⟩
  exact normalized_chern_integral Ai Ao g h hOi hOo hO hDi hDo hEq hSub h0 hMap hAi hAo
    hg hh hInv hGauge


run_cmd recordBoundary "ORIGINAL_NORMALIZED_CHERN_CUBIC_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalChernIntegralIsItsOrientedClutchCubic
