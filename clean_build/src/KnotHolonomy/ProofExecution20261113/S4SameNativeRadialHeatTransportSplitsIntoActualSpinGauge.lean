import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.NativeRadialVolterraTransport
import KnotHolonomy.ProofExecution20261113.SmoothNativeRadialConnectionPath
import KnotHolonomy.ProofExecution20261113.S4ActualGreatCircleSpinAndTangentTransport
import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators ContDiff InnerProductSpace Manifold Pointwise Matrix ComplexConjugate Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option debug.skipKernelTC false
open scoped Interval
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeRadialHeatTransportSplitsIntoActualSpinGauge

universe u

private def recordBoundary (stage : String) : IO Unit := do
  IO.eprintln s!"B723:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev Z := E4 × E4
private abbrev Time := Icc (0 : ℝ) 1
private abbrev Path (B : Type*) [TopologicalSpace B] := ContinuousMap Time B

private def timeZero : Time := ⟨0, by simp [Time]⟩
private def timeOne : Time := ⟨1, by simp [Time]⟩

private def timeMul (t s : Time) : Time :=
  ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.2.1 s.2.1, (mul_le_of_le_one_left s.2.1 t.2.2).trans s.2.2⟩

private theorem timeMul_one (t : Time) : timeMul t timeOne = t :=
  Subtype.ext (mul_one (t : ℝ))

private def timeMulCM (t : Time) : ContinuousMap Time Time where
  toFun := timeMul t
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

private def zeroExtend {B : Type*} [TopologicalSpace B] [Zero B] (u : Path B) (s : ℝ) : B :=
  if hs : s ∈ Time then u ⟨s, hs⟩ else 0

private theorem zeroExtend_at {B : Type*} [TopologicalSpace B] [Zero B] (u : Path B)
    (s : ℝ) (hs : s ∈ Time) : zeroExtend u s = u ⟨s, hs⟩ := dite_eq_left hs

private def ray (z : Z) (t : ℝ) : Z := (t • z.1, z.2)

private theorem ray_mem {ρ : ℝ} {Y : Set E4} {z : Z}
    (hz : z ∈ Metric.ball (0 : E4) ρ ×ˢ Y) (t : Time) :
    ray z t ∈ Metric.ball (0 : E4) ρ ×ˢ Y := by
  have hr : ‖z.1‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1
  have ht : ‖(t : ℝ) • z.1‖ ≤ ‖z.1‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
  refine ⟨?_, hz.2⟩
  exact Metric.mem_ball.mpr (by rw [dist_zero_right]; exact ht.trans_lt hr)

private theorem ray_derivative (z : Z) (t : ℝ) :
    HasDerivAt (ray z) (z.1, (0 : E4)) t := by
  let D := ContinuousLinearMap.toSpanSingleton ℝ (z.1, (0 : E4))
  have hEq : (fun s : ℝ => D s + ((0 : E4), z.2)) = ray z := by
    funext s
    simp [D, ray]
  have h : HasFDerivAt (ray z) D t := by
    rw [← hEq]
    exact D.hasFDerivAt.add_const ((0 : E4), z.2)
  simpa only [D, ContinuousLinearMap.toSpanSingleton_apply_one] using h.hasDerivAt

section SameVolterraPath

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

private theorem rescaled_volterra (a a' u : Path B) (t : Time)
    (ha : ∀ s : Time, a' s = (t : ℝ) • a (timeMul t s))
    (hu : ∀ s : Time, u s = (1 : B) -
      ∫ q in (0 : ℝ)..(s : ℝ), zeroExtend a q * zeroExtend u q) :
    ∀ s : Time, (u.comp (timeMulCM t)) s = (1 : B) -
      ∫ q in (0 : ℝ)..(s : ℝ), zeroExtend a' q * zeroExtend (u.comp (timeMulCM t)) q := by
  intro s
  let v := u.comp (timeMulCM t)
  let f : ℝ → B := fun q => zeroExtend a q * zeroExtend u q
  have hIntegral :
      (∫ q in (0 : ℝ)..(s : ℝ), zeroExtend a' q * zeroExtend v q) =
        ∫ q in (0 : ℝ)..((t : ℝ) * (s : ℝ)), f q := by
    calc
      _ = ∫ q in (0 : ℝ)..(s : ℝ), (t : ℝ) • f ((t : ℝ) * q) := by
        apply intervalIntegral.integral_congr
        intro q hq
        rw [uIcc_of_le s.2.1] at hq
        have hqI : q ∈ Time := ⟨hq.1, hq.2.trans s.2.2⟩
        let r : Time := ⟨q, hqI⟩
        have htr : ((t : ℝ) * q) ∈ Time := (timeMul t r).2
        change zeroExtend a' q * zeroExtend v q =
          (t : ℝ) • (zeroExtend a ((t : ℝ) * q) * zeroExtend u ((t : ℝ) * q))
        rw [zeroExtend_at a' q hqI, zeroExtend_at v q hqI,
          zeroExtend_at a _ htr, zeroExtend_at u _ htr]
        change a' r * u (timeMul t r) = (t : ℝ) • (a (timeMul t r) * u (timeMul t r))
        rw [ha, smul_mul_assoc]
      _ = _ := by
        rw [intervalIntegral.integral_smul]
        simpa only [mul_zero] using
          intervalIntegral.smul_integral_comp_mul_left f (a := (0 : ℝ)) (b := (s : ℝ)) (t : ℝ)
  change u (timeMul t s) = (1 : B) -
    ∫ q in (0 : ℝ)..(s : ℝ), zeroExtend a' q * zeroExtend v q
  rw [hIntegral]
  exact hu (timeMul t s)

private theorem endpoint_from_rescaling {D : Set Z} (hD : IsOpen D)
    (R : Z → B) (hR : DifferentiableOn ℝ R D) {z : Z} (hz : z ∈ D)
    (v a : Path B)
    (hEnd : ∀ t : Time, R (ray z t) = v t)
    (hVol : HasDerivWithinAt (zeroExtend v) (-(a timeOne * v timeOne)) Time 1) :
    fderiv ℝ R z (z.1, (0 : E4)) = -(a timeOne * v timeOne) := by
  have hRay : ray z 1 = z := by simp [ray]
  have hd : HasFDerivAt R (fderiv ℝ R z) (ray z 1) := by
    rw [hRay]
    exact ((hR z hz).differentiableAt (hD.mem_nhds hz)).hasFDerivAt
  have hRad : HasDerivAt (fun t => R (ray z t)) (fderiv ℝ R z (z.1, (0 : E4))) 1 :=
    hd.comp_hasDerivAt 1 (ray_derivative z 1)
  have hI : (1 : ℝ) ∈ Time := timeOne.2
  have hV : HasDerivWithinAt (zeroExtend v) (fderiv ℝ R z (z.1, (0 : E4))) Time 1 :=
    (hRad.hasDerivWithinAt (s := Time)).congr_of_mem
      (fun t ht => (zeroExtend_at v t ht).trans (hEnd ⟨t, ht⟩).symm) hI
  have hUnique := uniqueDiffOn_Icc_zero_one 1 hI
  exact (hV.derivWithin hUnique).symm.trans (hVol.derivWithin hUnique)

end SameVolterraPath

private abbrev End (n : Type) := EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n
private abbrev SpinIndex := Fin 2 ⊕ Fin 2
private abbrev GaugeIndex := Fin 2
private abbrev HeatIndex := SpinIndex × GaugeIndex
private abbrev SpinMat := Matrix SpinIndex SpinIndex ℂ
private abbrev GaugeMat := Matrix GaugeIndex GaugeIndex ℂ
private abbrev HeatMat := Matrix HeatIndex HeatIndex ℂ

private def matEnd (n : Type) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ ≃ₗ[ℂ] End n :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

private theorem matEnd_value {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    matEnd n A x = Matrix.toEuclideanLin A x := rfl

private theorem matEnd_mul {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : matEnd n (A * B) = matEnd n A * matEnd n B := by
  apply ContinuousLinearMap.ext
  intro x
  change Matrix.toLpLin 2 2 (A * B) x = (Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 B) x)
  simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private theorem matEnd_one {n : Type} [Fintype n] [DecidableEq n] :
    matEnd n (1 : Matrix n n ℂ) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change Matrix.toLpLin 2 2 (1 : Matrix n n ℂ) x = x
  simp only [Matrix.toLpLin_one, LinearMap.id_apply]

private def matEndR (n : Type) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →L[ℝ] End n :=
  ((matEnd n).toLinearMap.restrictScalars ℝ).toContinuousLinearMap

private def endMatR (n : Type) [Fintype n] [DecidableEq n] :
    End n →L[ℝ] Matrix n n ℂ := by
  let g := (matEnd n).symm.toLinearMap.restrictScalars ℝ
  letI : FiniteDimensional ℝ (End n) :=
    FiniteDimensional.of_injective g (matEnd n).symm.injective
  exact g.toContinuousLinearMap

private def kronCLM : SpinMat →L[ℝ] GaugeMat →L[ℝ] HeatMat :=
  (Matrix.kroneckerBilinear (R := ℝ) (α := ℂ) :
    SpinMat →ₗ[ℝ] GaugeMat →ₗ[ℝ] HeatMat).toContinuousBilinearMap

private theorem kronCLM_value (S : SpinMat) (B : GaugeMat) :
    kronCLM S B = Matrix.kronecker S B := rfl

private theorem kron_deriv {S : ℝ → SpinMat} {B : ℝ → GaugeMat} {t : ℝ} {s : Set ℝ}
    {DS : SpinMat} {DB : GaugeMat}
    (hS : HasDerivWithinAt S DS s t) (hB : HasDerivWithinAt B DB s t) :
    HasDerivWithinAt (fun a => matEnd HeatIndex (Matrix.kronecker (S a) (B a)))
      (matEnd HeatIndex (Matrix.kronecker (S t) DB + Matrix.kronecker DS (B t))) s t := by
  have hd := kronCLM.hasDerivWithinAt_of_bilinear hS hB
  exact (matEndR HeatIndex).hasFDerivAt.comp_hasDerivWithinAt t hd

private theorem kron_rhs (s d : SpinMat) (g b : GaugeMat) :
    Matrix.kronecker s (-(g*b)) + Matrix.kronecker (-(d*s)) b =
      -((Matrix.kronecker d (1 : GaugeMat) + Matrix.kronecker (1 : SpinMat) g) *
          Matrix.kronecker s b) := by
  have hs : Matrix.kronecker d (1 : GaugeMat) * Matrix.kronecker s b =
      Matrix.kronecker (d*s) b := by
    simpa only [one_mul, Matrix.kronecker] using
      (Matrix.mul_kronecker_mul d s (1 : GaugeMat) b).symm
  have hb : Matrix.kronecker (1 : SpinMat) g * Matrix.kronecker s b =
      Matrix.kronecker s (g*b) := by
    simpa only [one_mul, Matrix.kronecker] using
      (Matrix.mul_kronecker_mul (1 : SpinMat) s g b).symm
  rw [add_mul, hs, hb]
  have h1 : Matrix.kronecker s (-(g*b)) = -(Matrix.kronecker s (g*b)) :=
    (kronCLM s).map_neg _
  have h2 : Matrix.kronecker (-(d*s)) b = -(Matrix.kronecker (d*s) b) :=
    (kronCLM.flip b).map_neg _
  rw [h1, h2]
  abel

private theorem kron_inverse (S Sinv : SpinMat) (B Binv : GaugeMat)
    (hS : Sinv * S = 1) (hB : Binv * B = 1) :
    matEnd HeatIndex (Matrix.kronecker Sinv Binv) *
      matEnd HeatIndex (Matrix.kronecker S B) = 1 := by
  have h : Matrix.kronecker Sinv Binv * Matrix.kronecker S B =
      Matrix.kronecker (Sinv*S) (Binv*B) :=
    (Matrix.mul_kronecker_mul Sinv S Binv B).symm
  rw [← matEnd_mul, h, hS, hB]
  have hk : Matrix.kronecker (1 : SpinMat) (1 : GaugeMat) = (1 : HeatMat) :=
    Matrix.one_kronecker_one
  rw [hk, matEnd_one]

private theorem end_smul_mul {n : Type} [Fintype n] (t : ℝ) (A B : End n) :
    (t • A) * B = t • (A * B) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

private theorem end_mul_neg {n : Type} [Fintype n] (A B : End n) :
    A * (-B) = -(A * B) := by
  apply ContinuousLinearMap.ext
  intro x
  exact A.map_neg (B x)

private theorem end_neg_smul {n : Type} [Fintype n] (t : ℝ) (A : End n) :
    -(t • A) = t • (-A) := by
  apply ContinuousLinearMap.ext
  intro x
  exact (smul_neg t (A x)).symm

private theorem adjoint_inverse_sign {B : Type*} [Ring B] [StarRing B] (a b : B) :
    -(star a * star (-star b)) = star a * b := by
  rw [star_neg, star_star, mul_neg, neg_neg]

private theorem ioo_constant_to_Icc {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : ℝ → B) (hF : ContinuousOn F Time)
    (hD : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F 0 t) :
    EqOn F (fun _ => F 0) Time := by
  have hc : EqOn F (fun _ => F (1/2)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    have hI : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    apply (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun a ha => (hD a ha).differentiableAt.differentiableWithinAt) _ ht hI
    intro a ha
    rw [fderivWithin_of_isOpen isOpen_Ioo ha, (hD a ha).hasFDerivAt.fderiv]
    simp
  have hcl : closure (Ioo (0 : ℝ) 1) = Time := closure_Ioo zero_ne_one
  have hClose : EqOn F (fun _ => F (1/2)) (closure (Ioo (0 : ℝ) 1)) :=
    ContinuousWithinAt.eqOn_const_closure
      (fun t ht => (hF t (hcl ▸ ht)).mono (fun _ h => ⟨h.1.le, h.2.le⟩)) hc
  rw [hcl] at hClose
  intro t ht
  exact (hClose ht).trans (hClose timeZero.2).symm

private theorem same_left_ode {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (A F P Q : ℝ → B) (hF : ContinuousOn F Time) (hQ : ContinuousOn Q Time)
    (hInit : F 0 = P 0)
    (hInv : ∀ t ∈ Time, Q t * P t = 1 ∧ P t * Q t = 1)
    (hF' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (-(A t * F t)) t)
    (hP' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt P (-(A t * P t)) t)
    (hQ' : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ Q t) :
    EqOn F P Time := by
  have hProd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s => Q s * F s) 0 t := by
    have htI : t ∈ Time := ⟨ht.1.le, ht.2.le⟩
    have hZ := ((hQ' t ht).hasDerivAt.mul (hP' t ht))
    have h0 : HasDerivAt (fun s => Q s * P s) (0 : B) t := by
      apply (hasDerivAt_const t (1 : B)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hInv s ⟨hs.1.le, hs.2.le⟩).1
    have hh := hZ.unique h0
    change deriv Q t * P t + Q t * (-(A t * P t)) = 0 at hh
    have he : deriv Q t = Q t * A t := by
      have hh' : deriv Q t * P t = (Q t * A t) * P t := by
        rwa [mul_neg, add_neg_eq_zero, ← mul_assoc] at hh
      have he' := congrArg (fun b : B => b * Q t) hh'
      simpa only [mul_assoc, (hInv t htI).2, mul_one] using he'
    have he' := (hQ' t ht).hasDerivAt.mul (hF' t ht)
    change HasDerivAt (fun s => Q s * F s) (deriv Q t * F t + Q t * (-(A t * F t))) t at he'
    rw [he, mul_neg, mul_assoc, add_neg_cancel] at he'
    exact he'
  have hSame := ioo_constant_to_Icc (fun t => Q t * F t) (hQ.mul hF) hProd
  intro t ht
  have hh : Q t * F t = 1 := (hSame ht).trans (by rw [hInit, (hInv 0 timeZero.2).1])
  have h := congrArg (fun x : B => P t * x) hh
  simpa only [← mul_assoc, (hInv t ht).2, one_mul, mul_one] using h

private theorem ray_deriv_of_euler {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {D : Set Z} (hD : IsOpen D)
    (F : Z → B) (hF : ContDiffOn ℝ ∞ F D) (z : Z)
    (t : ℝ) (ht : t ≠ 0) (hz : ray z t ∈ D) (b : B)
    (hb : fderiv ℝ F (ray z t) ((ray z t).1, 0) = t • b) :
    HasDerivAt (F ∘ ray z) b t := by
  have hd : DifferentiableAt ℝ F (ray z t) :=
    ((hF (ray z t) hz).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt t (ray_derivative z t)
  have hScale : t • (z.1, (0 : E4)) = ((ray z t).1, (0 : E4)) := by simp [ray]
  rw [← hScale, map_smul] at hb
  have he : fderiv ℝ F (ray z t) (z.1, (0 : E4)) = b := by
    have he' := congrArg (fun x : B => t⁻¹ • x) hb
    simpa [smul_smul, inv_mul_cancel₀ ht] using he'
  rwa [he] at h

run_cmd recordBoundary "EXACT_CONTINUOUS_LINEAR_MATRIX_PRODUCTS_AND_RAY_UNIQUENESS"

private theorem smooth_forward_transport (r : ℝ) (hr : 0 < r) (Y : Set E4) (hY : IsOpen Y)
    (C : Fin 4 → Z → End GaugeIndex)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) (Metric.ball (0 : E4) r ×ˢ Y)) :
    let O := Metric.ball (0 : E4) r ×ˢ Y;
    ∃ R : Z → End GaugeIndex,
      ContDiffOn ℝ ∞ R O ∧
      (∀ y ∈ Y, R (0,y) = 1) ∧
      ∀ z ∈ O, fderiv ℝ R z (z.1, 0) = -((∑ i, z.1 i • C i z) * R z) := by
  intro O
  have hO : IsOpen O := Metric.isOpen_ball.prod hY
  obtain ⟨A, hAS, hA, _, _⟩ :=
    SmoothNativeRadialConnectionPath.native_radial_contraction_is_a_smooth_compact_time_path
      2 (by decide) r hr Y hY C hC
  obtain ⟨U, _, hRS, hUData, _⟩ :=
    NativeRadialVolterraTransport.actual_matrix_radial_volterra_transport_exists_is_unique_smooth_and_unitary
      2 (by decide) O hO A hAS
  let R (z : Z) := U z timeOne
  have hAU (z : Z) (hz : z ∈ O) (t s : Time) :
      A (ray z t) s = (t : ℝ) • A z (timeMul t s) := by
    rw [hA (ray z t) (ray_mem hz t) s, hA z hz (timeMul t s), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ray, timeMul, PiLp.smul_apply, smul_eq_mul, smul_smul,
      mul_comm (s : ℝ) (t : ℝ)]
  have hEnd (z : Z) (hz : z ∈ O) (t : Time) : R (ray z t) = U z t := by
    let V : Path (End GaugeIndex) := (U z).comp (timeMulCM t)
    have hSame : V = U (ray z t) :=
      (hUData (ray z t) (ray_mem hz t)).2.2.2 V
        (rescaled_volterra (A z) (A (ray z t)) (U z) t (hAU z hz t) (hUData z hz).2.1)
    calc
      R (ray z t) = V timeOne := (DFunLike.congr_fun hSame timeOne).symm
      _ = U z t := by change U z (timeMul t timeOne) = _; rw [timeMul_one]
  refine ⟨R, hRS, ?_, ?_⟩
  · intro y hy
    have hz : ((0 : E4), y) ∈ O := ⟨Metric.mem_ball_self hr, hy⟩
    have h := hEnd (0,y) hz timeZero
    change R ((0 : ℝ) • (0 : E4), y) = U (0,y) timeZero at h
    rw [zero_smul] at h
    exact h.trans (hUData _ hz).1
  · intro z hz
    have hATime : A z timeOne = ∑ i : Fin 4, z.1 i • C i z := by
      simpa only [timeOne, one_smul, Prod.mk.eta] using hA z hz timeOne
    have hVol : HasDerivWithinAt (zeroExtend (U z))
        (-(A z timeOne * U z timeOne)) Time 1 := (hUData z hz).2.2.1 timeOne
    have hh := endpoint_from_rescaling hO R (hRS.differentiableOn (by simp)) hz
      (U z) (A z) (hEnd z hz) hVol
    rw [hATime] at hh
    exact hh

private theorem ray_sum_scale {B : Type*} [AddCommGroup B] [Module ℝ B]
    (C : Fin 4 → Z → B) (z : Z) (s : ℝ) :
    (∑ i : Fin 4, (ray z s).1 i • C i (ray z s)) =
      s • (∑ i : Fin 4, z.1 i • C i (ray z s)) := by
  rw [Finset.smul_sum]
  simp only [ray, PiLp.smul_apply, smul_eq_mul, smul_smul]

private theorem adjoint_end_of_mul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [StarRing B] [ContinuousStar B] [StarModule ℝ B] {f : Z → B} {z : Z}
    (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun q => star (f q)) z (z.1, 0) =
      star (fderiv ℝ f z (z.1, 0)) := by
  let L : B →L[ℝ] B := (starL' ℝ : B ≃L[ℝ] B).toContinuousLinearMap
  exact congrArg (fun T : Z →L[ℝ] B => T (z.1,0))
    ((L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv)

private theorem smooth_gauge_factors (r : ℝ) (hr : 0 < r) (Y : Set E4) (hY : IsOpen Y)
    (C : Fin 4 → Z → GaugeMat)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) (Metric.ball (0 : E4) r ×ˢ Y)) :
    let O := Metric.ball (0 : E4) r ×ˢ Y;
    ∃ B Q : Z → GaugeMat,
      ContDiffOn ℝ ∞ B O ∧ ContDiffOn ℝ ∞ Q O ∧
      (∀ y ∈ Y, B (0,y) = 1 ∧ Q (0,y) = 1) ∧
      (∀ z ∈ O, Q z * B z = 1 ∧ B z * Q z = 1) ∧
      (∀ z ∈ O, fderiv ℝ B z (z.1,0) = -((∑ i, z.1 i • C i z) * B z)) := by
  intro O
  have hO : IsOpen O := Metric.isOpen_ball.prod hY
  let CL := matEndR GaugeIndex
  let CO (i : Fin 4) (z : Z) := CL (C i z)
  let Adj : End GaugeIndex →L[ℝ] End GaugeIndex :=
    (starL' ℝ : End GaugeIndex ≃L[ℝ] End GaugeIndex).toContinuousLinearMap
  let CR (i : Fin 4) (z : Z) := -(Adj (CO i z))
  have hCO (i : Fin 4) : ContDiffOn ℝ ∞ (CO i) O := CL.contDiff.comp_contDiffOn (hC i)
  have hCR (i : Fin 4) : ContDiffOn ℝ ∞ (CR i) O :=
    (Adj.contDiff.comp_contDiffOn (hCO i)).neg
  obtain ⟨R, hR, hR0, hRD⟩ := smooth_forward_transport r hr Y hY CO hCO
  obtain ⟨U, hU, hU0, hUD⟩ := smooth_forward_transport r hr Y hY CR hCR
  let W (z : Z) := Adj (U z)
  have hW : ContDiffOn ℝ ∞ W O := Adj.contDiff.comp_contDiffOn hU
  have hW0 (y : E4) (hy : y ∈ Y) : W (0,y) = 1 := by
    change star (U (0,y)) = 1
    rw [hU0 y hy, star_one]
  have hWD (z : Z) (hz : z ∈ O) :
      fderiv ℝ W z (z.1,0) = W z * (∑ i, z.1 i • CO i z) := by
    change fderiv ℝ (fun q => star (U q)) z (z.1,0) = star (U z) * _
    rw [adjoint_end_of_mul ((hU z hz).contDiffAt (hO.mem_nhds hz) |>.differentiableAt (by simp)),
      hUD z hz, star_neg, star_mul]
    have hSum : (∑ i : Fin 4, z.1 i • CR i z) = -(Adj (∑ i, z.1 i • CO i z)) := by
      simp only [CR, smul_neg, Finset.sum_neg_distrib, map_sum, map_smul]
    rw [hSum]
    change -(star (U z) * star (-star (∑ i : Fin 4, z.1 i • CO i z))) = _
    exact adjoint_inverse_sign (U z) (∑ i : Fin 4, z.1 i • CO i z)
  have hLeft (z : Z) (hz : z ∈ O) : W z * R z = 1 := by
    let K (t : ℝ) := ∑ i : Fin 4, z.1 i • CO i (ray z t)
    have hP (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun s => W (ray z s) * R (ray z s)) 0 t := by
      have hzt : ray z t ∈ O := ray_mem hz (⟨t, ht.1.le, ht.2.le⟩ : Time)
      have hw := hWD _ hzt
      have hrr := hRD _ hzt
      rw [ray_sum_scale CO z t, mul_smul_comm] at hw
      rw [ray_sum_scale CO z t, end_smul_mul, end_neg_smul] at hrr
      have dw := ray_deriv_of_euler hO W hW z t ht.1.ne' hzt (W (ray z t) * K t) hw
      have dr := ray_deriv_of_euler hO R hR z t ht.1.ne' hzt (-(K t * R (ray z t))) hrr
      have hh := dw.mul dr
      change HasDerivAt (fun s => W (ray z s) * R (ray z s))
        (W (ray z t) * K t * R (ray z t) + W (ray z t) * (-(K t * R (ray z t)))) t at hh
      rwa [mul_assoc, end_mul_neg, add_neg_cancel] at hh
    have hmap : MapsTo (ray z) Time O := fun t ht => ray_mem hz ⟨t,ht⟩
    have hCont := (hW.continuousOn.mul hR.continuousOn).comp
      (fun t _ => (ray_derivative z t).continuousAt.continuousWithinAt) hmap
    have h := ioo_constant_to_Icc _ hCont hP timeOne.2
    change W (ray z 1) * R (ray z 1) = W (ray z 0) * R (ray z 0) at h
    simpa only [ray, one_smul, zero_smul, Prod.mk.eta, hW0 _ hz.2, hR0 _ hz.2,
      one_mul] using h
  have hRight (z : Z) (hz : z ∈ O) : R z * W z = 1 := by
    have hleft : Function.LeftInverse (W z) (R z) := fun x => DFunLike.congr_fun (hLeft z hz) x
    have hs : Function.Surjective (R z) := LinearMap.injective_iff_surjective.mp hleft.injective
    exact ContinuousLinearMap.ext (hleft.rightInverse_of_surjective hs)
  let L := endMatR GaugeIndex
  let B := L ∘ R
  let Q := L ∘ W
  have hB (z : Z) : matEnd GaugeIndex (B z) = R z := (matEnd GaugeIndex).apply_symm_apply _
  have hQ (z : Z) : matEnd GaugeIndex (Q z) = W z := (matEnd GaugeIndex).apply_symm_apply _
  refine ⟨B, Q, L.contDiff.comp_contDiffOn hR, L.contDiff.comp_contDiffOn hW, ?_, ?_, ?_⟩
  · intro y hy
    constructor <;> apply (matEnd GaugeIndex).injective
    · rw [hB, hR0 y hy, matEnd_one]
    · rw [hQ, hW0 y hy, matEnd_one]
  · intro z hz
    constructor <;> apply (matEnd GaugeIndex).injective
    · rw [matEnd_mul, hQ, hB, matEnd_one, hLeft z hz]
    · rw [matEnd_mul, hB, hQ, matEnd_one, hRight z hz]
  · intro z hz
    have hd := congrArg (fun T : Z →L[ℝ] GaugeMat => T (z.1,0))
      ((L.hasFDerivAt.comp z ((hR z hz).contDiffAt (hO.mem_nhds hz) |>.differentiableAt (by simp)).hasFDerivAt).fderiv)
    change fderiv ℝ B z (z.1,0) = L (fderiv ℝ R z (z.1,0)) at hd
    rw [hd, hRD z hz]
    apply (matEnd GaugeIndex).injective
    change matEnd GaugeIndex ((matEnd GaugeIndex).symm (-((∑ i, z.1 i • CO i z) * R z))) = _
    rw [LinearEquiv.apply_symm_apply, map_neg, matEnd_mul, hB]
    change _ = -((CL (∑ i : Fin 4, z.1 i • C i z)) * R z)
    rw [map_sum]
    simp only [map_smul, CO]

run_cmd recordBoundary "ACTUAL_SMOOTH_FUNDAMENTAL_TRANSPORT_AND_NEGATIVE_ADJOINT_INVERSE"

private def gammaLinear : E5 →ₗ[ℝ] SpinMat where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

private def spinMatrixMul : SpinMat →L[ℝ] SpinMat →L[ℝ] SpinMat :=
  (LinearMap.mk₂ ℝ (fun A B : SpinMat => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private abbrev A4 := S4AmbientClifford.G

private def normalizedPlane (c : Bool) (z : Z) : E5 :=
  (conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1

private theorem normalizedPlane_data (c : Bool) (z : Z) :
    inner ℝ (sphereMap c z.2 : E5) (normalizedPlane c z) = 0 ∧
      ‖normalizedPlane c z‖ = ‖z.1‖ := by
  let a := conformalFactor z.2
  have ha := conformalFactor_positive z.2
  have hn := (native_metric c z.2 z.1 z.1).2.2
  rw [roundInner, (native_metric c z.2 z.1 z.1).1] at hn
  change inner ℝ (ambientDerivative c z.2 z.1) (ambientDerivative c z.2 z.1) =
    a^2 * inner ℝ z.1 z.1 at hn
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hn
  have hNorm : ‖ambientDerivative c z.2 z.1‖ = a * ‖z.1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha.le (norm_nonneg _))).mp
    rw [hn, mul_pow]
  constructor
  · simp only [normalizedPlane, real_inner_smul_right]
    exact mul_eq_zero_of_right _ (native_metric c z.2 z.1 z.1).2.1
  · change ‖a⁻¹ • ambientDerivative c z.2 z.1‖ = ‖z.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), hNorm,
      ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private theorem normalizedPlane_ray (c : Bool) (z : Z) (s : ℝ) :
    normalizedPlane c (ray z s) = s • normalizedPlane c z := by
  simp only [normalizedPlane, ray, map_smul]
  rw [smul_comm]

private def spinCos (z : Z) : ℝ := Real.cos (‖z.1‖ / 2)
private def spinVec (c : Bool) (z : Z) : E5 :=
  ((1 / 2 : ℝ) * Real.sinc (‖z.1‖ / 2)) • normalizedPlane c z
private def spinFactor (c : Bool) (z : Z) : SpinMat :=
  spinCos z • (1 : SpinMat) + A4 (spinVec c z) * A4 (sphereMap c z.2 : E5)

private theorem sinc_mul_arg (a : ℝ) : Real.sinc a * a = Real.sin a := by
  by_cases h : a = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]

private def spinFormLinear (q : S4) : TangentSpace (𝓡 4) q →ₗ[ℝ] SpinMat where
  toFun := S4GrassmannConnection.connectionForm q
  map_add' v w := by
    change (1/2 : ℂ) • (A4 (q : E5) * gammaLinear (S4OutwardNativeOrientation.ambientColumn q (v+w))) = _
    rw [show S4OutwardNativeOrientation.ambientColumn q (v + w) =
      S4OutwardNativeOrientation.ambientColumn q v + S4OutwardNativeOrientation.ambientColumn q w from
        by simp [S4OutwardNativeOrientation.ambientColumn], map_add, mul_add, smul_add]
    rfl
  map_smul' a v := by
    change (1/2 : ℂ) • (A4 (q : E5) * gammaLinear (S4OutwardNativeOrientation.ambientColumn q (a • v))) = _
    rw [show S4OutwardNativeOrientation.ambientColumn q (a • v) =
      a • S4OutwardNativeOrientation.ambientColumn q v from
        by simp [S4OutwardNativeOrientation.ambientColumn], map_smul, mul_smul_comm, smul_comm]
    rfl

private theorem basis_direction_sum (x : E4) :
    (∑ i : Fin 4, x i • (basis i, (0 : E4))) = (x,0) := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  have hb : (∑ i : Fin 4, x i • basis i) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using h
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact hb
  · rw [Prod.snd_sum]
    exact Finset.sum_eq_zero (fun _ _ => smul_zero _)

private theorem spin_initial (c : Bool) (y : E4) : spinFactor c (0,y) = 1 := by
  have h0 : A4 (0 : E5) = 0 := gammaLinear.map_zero
  simp [spinFactor, spinCos, spinVec, normalizedPlane, h0]

private theorem normal_initial (c : Bool) (N : Z → S4)
    (hN : ∀ z : Z, (N z : E5) = Real.cos ‖z.1‖ • (sphereMap c z.2 : E5) +
      Real.sinc ‖z.1‖ • normalizedPlane c z) (y : E4) :
    N (0,y) = sphereMap c y := by
  apply Subtype.ext
  rw [hN]
  simp [normalizedPlane]

private theorem spin_smooth (c : Bool) {r : ℝ} {Y : Set E4} (N : Z → S4)
    (hN : ∀ z : Z, (N z : E5) = Real.cos ‖z.1‖ • (sphereMap c z.2 : E5) +
      Real.sinc ‖z.1‖ • normalizedPlane c z)
    (hNS : ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) (Metric.ball (0 : E4) r ×ˢ Y)) :
    let O := Metric.ball (0 : E4) r ×ˢ Y;
    ContDiffOn ℝ ∞ spinCos O ∧ ContDiffOn ℝ ∞ (spinVec c) O ∧
      ContDiffOn ℝ ∞ (spinFactor c) O := by
  intro O
  let p (z : Z) : E5 := sphereMap c z.2
  have hp : ContDiff ℝ ∞ p :=
    (((contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).comp
      (sphereMap_smooth c ∞)).contDiff).comp contDiff_snd
  let L : Z →L[ℝ] Z :=
    (((1/2 : ℝ) • ContinuousLinearMap.fst ℝ E4 E4).prod (ContinuousLinearMap.snd ℝ E4 E4))
  have hMap : MapsTo L O O := by
    intro z hz
    exact ray_mem hz (⟨1/2, by constructor <;> norm_num⟩ : Time)
  let half (z : Z) : E5 := N (L z)
  have hHalf : ContDiffOn ℝ ∞ half O := hNS.comp L.contDiff.contDiffOn hMap
  have hHalfVal (z : Z) :
      half z = spinCos z • p z + spinVec c z := by
    change (N (ray z (1/2)) : E5) = _
    rw [hN, normalizedPlane_ray]
    simp only [ray, norm_smul, Real.norm_eq_abs, show |(1/2 : ℝ)| = 1/2 by norm_num,
      spinCos, spinVec, p, smul_smul]
    rw [show (1/2 : ℝ) * ‖z.1‖ = ‖z.1‖ / 2 by ring, mul_comm (Real.sinc (‖z.1‖ / 2))]
  have hAC (z : Z) : inner ℝ (p z) (half z) = spinCos z := by
    have hu : ‖p z‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereMap c z.2).property
    rw [hHalfVal, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one]
    simp only [spinVec, real_inner_smul_right, (normalizedPlane_data c z).1, mul_zero, add_zero, p]
  have hCS : ContDiffOn ℝ ∞ spinCos O :=
    (hp.contDiffOn.inner ℝ hHalf).congr (fun z _ => (hAC z).symm)
  have hVS : ContDiffOn ℝ ∞ (spinVec c) O :=
    (hHalf.sub (hCS.smul hp.contDiffOn)).congr (fun z _ => by
      change spinVec c z = half z - spinCos z • p z
      rw [hHalfVal, add_sub_cancel_left])
  let g := gammaLinear.toContinuousLinearMap
  have hF (z : Z) : spinFactor c z =
      spinCos z • (1 : SpinMat) + spinMatrixMul (g (spinVec c z)) (g (p z)) := rfl
  refine ⟨hCS, hVS, ?_⟩
  have hm := ((spinMatrixMul.contDiff.comp_contDiffOn
    (g.contDiff.comp_contDiffOn hVS)).clm_apply (g.contDiff.comp_contDiffOn hp.contDiffOn))
  exact ((hCS.smul contDiffOn_const).add hm).congr (fun z _ => hF z)

private theorem normalize_real (x : E5) (a : ℝ) (ha : a > 0) (h : ‖x‖ = a) :
    ‖a⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), h, inv_mul_cancel₀ ha.ne']

private theorem spin_values_on_ray (c : Bool) {r : ℝ} {Y : Set E4} (hY : IsOpen Y)
    (N : Z → S4)
    (hN : ∀ z : Z, (N z : E5) = Real.cos ‖z.1‖ • (sphereMap c z.2 : E5) +
      Real.sinc ‖z.1‖ • normalizedPlane c z)
    (hNS : ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) (Metric.ball (0 : E4) r ×ˢ Y))
    (z : Z) (hz : z ∈ Metric.ball (0 : E4) r ×ˢ Y) :
    let B := fun (i : Fin 4) (q : Z) => fderiv ℝ (fun q : Z => (N q : E5)) q (basis i,0);
    let k := fun (s : ℝ) =>
      ∑ i : Fin 4, z.1 i • S4GrassmannConnection.connectionForm (N (ray z s))
        (S4NativeProjectedConnection.tangentProjection (N (ray z s)) (B i (ray z s)));
    ∀ s ∈ Time,
      (spinFactor c (ray z s))ᴴ * spinFactor c (ray z s) = 1 ∧
      spinFactor c (ray z s) * (spinFactor c (ray z s))ᴴ = 1 ∧
      A4 (N (ray z s) : E5) * spinFactor c (ray z s) =
        spinFactor c (ray z s) * A4 (sphereMap c z.2 : E5) ∧
      HasDerivWithinAt (spinFactor c ∘ ray z) (-(k s * spinFactor c (ray z s))) Time s := by
  intro B k
  by_cases hzero : z.1 = 0
  · intro s hs
    have hF : spinFactor c ∘ ray z = fun _ => (1 : SpinMat) := by
      funext t
      simp only [Function.comp_apply, ray, hzero, smul_zero, spin_initial]
    have hN0 : N (ray z s) = sphereMap c z.2 := by
      simpa only [ray, hzero, smul_zero] using normal_initial c N hN z.2
    have hk : k s = 0 := by simp [k,hzero]
    rw [show spinFactor c (ray z s) = (1 : SpinMat) from congrFun hF s, hN0, hF, hk]
    simp only [Matrix.conjTranspose_one, one_mul, mul_one, neg_zero, true_and]
    exact (hasDerivAt_const s (1 : SpinMat)).hasDerivWithinAt
  let ρ := ‖z.1‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hzero
  let v := ρ⁻¹ • normalizedPlane c z
  have hv : ‖v‖ = 1 := normalize_real _ _ hρ (normalizedPlane_data c z).2
  have hpv : inner ℝ (sphereMap c z.2 : E5) v = 0 := by
    simp only [v, real_inner_smul_right, (normalizedPlane_data c z).1, mul_zero]
  let S (s : ℝ) : SpinMat := Real.cos (s * ρ / 2) • (1 : SpinMat) +
    Real.sin (s * ρ / 2) • (A4 v * A4 (sphereMap c z.2 : E5))
  obtain ⟨γ, hγ, _, hvel, _, _, _, hSpinD, hUni, hChi, _, _⟩ :=
    S4ActualGreatCircleSpinAndTangentTransport.the_original_spin_and_levi_civita_transport_follow_the_same_great_circle
      (sphereMap c z.2) v ρ hv hpv
  have hSin (s : ℝ) : Real.sinc (s * ρ) * s = Real.sin (s * ρ) * ρ⁻¹ := by
    apply (mul_right_cancel₀ hρ.ne')
    rw [mul_assoc, sinc_mul_arg, mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one]
  have hSinHalf (s : ℝ) : (1/2 : ℝ) * Real.sinc (s * ρ / 2) * s =
      Real.sin (s * ρ / 2) * ρ⁻¹ := by
    apply (mul_right_cancel₀ hρ.ne')
    rw [show (1/2 : ℝ) * Real.sinc (s * ρ / 2) * s * ρ =
      Real.sinc (s * ρ / 2) * (s * ρ / 2) by ring,
      sinc_mul_arg, mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one]
  have hNorm (s : ℝ) (hs : s ∈ Time) : ‖(ray z s).1‖ = s * ρ := by
    rw [ray, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hNC (s : ℝ) (hs : s ∈ Time) : N (ray z s) = γ s := by
    apply Subtype.ext
    rw [hN, hγ, hNorm s hs, normalizedPlane_ray, smul_smul, hSin, mul_smul]
    rfl
  have hSC (s : ℝ) (hs : s ∈ Time) : spinFactor c (ray z s) = S s := by
    have hV : spinVec c (ray z s) = Real.sin (s * ρ / 2) • v := by
      rw [spinVec, hNorm s hs, normalizedPlane_ray, smul_smul, hSinHalf, mul_smul]
    change spinCos (ray z s) • (1 : SpinMat) +
      gammaLinear (spinVec c (ray z s)) * A4 (sphereMap c z.2 : E5) = S s
    rw [hV, map_smul, smul_mul_assoc]
    simp only [spinCos, hNorm s hs, S] <;> rfl
  intro s hs
  have hzt : ray z s ∈ Metric.ball (0 : E4) r ×ˢ Y := ray_mem hz (⟨s,hs⟩ : Time)
  have hO : IsOpen (Metric.ball (0 : E4) r ×ˢ Y) := Metric.isOpen_ball.prod hY
  let vel := fun t : ℝ => ρ • (-Real.sin (t * ρ) • (sphereMap c z.2 : E5) +
    Real.cos (t * ρ) • v)
  have hdiff : DifferentiableAt ℝ (fun q : Z => (N q : E5)) (ray z s) :=
    ((hNS (ray z s) hzt).contDiffAt (hO.mem_nhds hzt)).differentiableAt (by simp)
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt s (ray_derivative z s)
  have hV : fderiv ℝ (fun q : Z => (N q : E5)) (ray z s) (z.1,0) = vel s := by
    have hVγ : HasDerivWithinAt (fun t => (N (ray z t) : E5)) (vel s) Time s :=
      ((hvel s).hasDerivWithinAt (s := Time)).congr_of_mem
        (fun t ht => congrArg Subtype.val (hNC t ht)) hs
    exact (hd.hasDerivWithinAt (s := Time).derivWithin (uniqueDiffOn_Icc_zero_one s hs)).symm.trans
      (hVγ.derivWithin (uniqueDiffOn_Icc_zero_one s hs))
  have hKS : k s = S4GrassmannConnection.connectionForm (N (ray z s))
      (S4NativeProjectedConnection.tangentProjection (N (ray z s)) (vel s)) := by
    let D := (S4NativeProjectedConnection.tangentProjection (N (ray z s))).comp
      (fderiv ℝ (fun q : Z => (N q : E5)) (ray z s))
    change (∑ i : Fin 4, z.1 i • spinFormLinear (N (ray z s)) (D (basis i,0))) = _
    let T := (spinFormLinear (N (ray z s))).comp D.toLinearMap
    change (∑ i : Fin 4, z.1 i • T (basis i,0)) = _
    have hh := congrArg T (basis_direction_sum z.1)
    simp only [map_sum, map_smul] at hh
    refine hh.trans ?_
    change S4GrassmannConnection.connectionForm _ (S4NativeProjectedConnection.tangentProjection _
      (fderiv ℝ (fun q : Z => (N q : E5)) (ray z s) (z.1,0))) = _
    rw [hV]
  have hD : HasDerivWithinAt (spinFactor c ∘ ray z)
      (-(k s * spinFactor c (ray z s))) Time s := by
    have hh : HasDerivAt S (-(S4GrassmannConnection.connectionForm (γ s)
        (S4NativeProjectedConnection.tangentProjection (γ s) (vel s)) * S s)) s := hSpinD s
    rw [hKS, hNC s hs, hSC s hs]
    exact (hh.hasDerivWithinAt (s := Time)).congr_of_mem (fun t ht => hSC t ht) hs
  refine ⟨?_, ?_, ?_, hD⟩
  · simpa only [hSC s hs] using (hUni s).1
  · simpa only [hSC s hs] using (hUni s).2
  · have hh := (hChi s).1
    change S s * S4AmbientClifford.Pplus (sphereMap c z.2) =
      S4AmbientClifford.Pplus (γ s) * S s at hh
    simp only [S4AmbientClifford.Pplus, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
      mul_one, one_mul] at hh
    have hh' := congrArg (fun q : SpinMat => (2 : ℂ) • q) hh
    rw [smul_smul, smul_smul, show (2 : ℂ) * (1/2) = 1 by norm_num, one_smul, one_smul] at hh'
    rw [hNC s hs, hSC s hs]
    exact (add_left_cancel hh').symm

run_cmd recordBoundary "SAME_ORIGINAL_GREAT_CIRCLE_AT_ALL_RADIAL_TIMES"

private abbrev Input := EuclideanSpace ℂ (Fin 8)
private abbrev Heat := EuclideanSpace ℂ HeatIndex
private abbrev Frame := Input →L[ℂ] Heat
private abbrev Back := Heat →L[ℂ] Input

private def composeFrame : Frame →L[ℝ] End (Fin 8) →L[ℝ] Frame := by
  letI : FiniteDimensional ℂ Frame :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℂ) (fun _ _ h => ContinuousLinearMap.coe_injective h)
  letI : FiniteDimensional ℝ Frame := FiniteDimensional.trans ℝ ℂ Frame
  letI : FiniteDimensional ℝ (End (Fin 8)) :=
    FiniteDimensional.of_injective ((matEnd (Fin 8)).symm.toLinearMap.restrictScalars ℝ)
      (matEnd (Fin 8)).symm.injective
  exact (LinearMap.mk₂ ℝ (fun J R => J.comp R)
    (fun _ _ _ => by ext; rfl) (fun _ _ _ => by ext; rfl)
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)).toContinuousBilinearMap

private theorem composeFrame_value (J : Frame) (R : End (Fin 8)) :
    composeFrame J R = J.comp R := rfl

private def applyBack (L : Back) : Frame →L[ℝ] End HeatIndex :=
  ((ContinuousLinearMap.compL ℂ Heat Input Heat).flip L).restrictScalars ℝ

private def spinAdjoint : SpinMat →L[ℝ] SpinMat :=
  (show SpinMat →ₗ[ℝ] SpinMat from
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by simp only [Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply] }).toContinuousLinearMap

private theorem matrix_sum_split (s : Fin 4 → SpinMat) (g : Fin 4 → GaugeMat) (a : E4) :
    Matrix.kronecker (∑ i, a i • s i) (1 : GaugeMat) +
      Matrix.kronecker (1 : SpinMat) (∑ i, a i • g i) =
      ∑ i, a i • (Matrix.kronecker (s i) (1 : GaugeMat) + Matrix.kronecker (1 : SpinMat) (g i)) := by
  let SL := kronCLM.flip (1 : GaugeMat)
  let gaugeInsert := kronCLM (1 : SpinMat)
  change SL (∑ i, a i • s i) + gaugeInsert (∑ i, a i • g i) =
    ∑ i, a i • (SL (s i) + gaugeInsert (g i))
  simp only [map_sum, map_smul, smul_add, Finset.sum_add_distrib]

private theorem frame_sum (J : Z → Frame) (Γ : Fin 4 → Z → End (Fin 8))
    (s : Fin 4 → Z → SpinMat) (g : Fin 4 → Z → GaugeMat) (q : Z)
    (h : ∀ (i : Fin 4) (w : Input), (fderiv ℝ J q (basis i,0)) w +
      Matrix.toEuclideanLin (Matrix.kronecker (s i q) (1 : GaugeMat) +
        Matrix.kronecker (1 : SpinMat) (g i q)) (J q w) = J q (Γ i q w))
    (a : E4) :
    (fderiv ℝ J q (a,0)) +
      (matEnd HeatIndex (Matrix.kronecker (∑ i, a i • s i q) (1 : GaugeMat) +
        Matrix.kronecker (1 : SpinMat) (∑ i, a i • g i q))).comp (J q) =
        (J q).comp (∑ i, a i • Γ i q) := by
  apply ContinuousLinearMap.ext
  intro w
  have hd : (fderiv ℝ J q (a,0)) w =
      ∑ i : Fin 4, a i • (fderiv ℝ J q (basis i,0)) w := by
    rw [← basis_direction_sum a, map_sum, sum_apply]
    simp only [map_smul, smul_apply]
  have hC : (matEnd HeatIndex (Matrix.kronecker (∑ i, a i • s i q) (1 : GaugeMat) +
      Matrix.kronecker (1 : SpinMat) (∑ i, a i • g i q))) (J q w) =
    ∑ i, a i • Matrix.toEuclideanLin (Matrix.kronecker (s i q) (1 : GaugeMat) +
      Matrix.kronecker (1 : SpinMat) (g i q)) (J q w) := by
    rw [matrix_sum_split]
    let L := matEndR HeatIndex
    change L (∑ i, a i • _) (J q w) = _
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [hd, hC, ← Finset.sum_add_distrib]
  have hG : (∑ i : Fin 4, a i • Γ i q) w = ∑ i : Fin 4, a i • Γ i q w := by
    simp only [sum_apply, smul_apply]
  rw [hG]
  simp only [← smul_add, h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (((J q).restrictScalars ℝ).map_smul (a i) (Γ i q w)).symm

run_cmd recordBoundary "FIXED_FULL_FRAME_IDENTITY_ON_THE_EXACT_NORMAL_VELOCITY"

private theorem chart_transport_identity {r : ℝ} (hr : 0 < r) {Y : Set E4} (hY : IsOpen Y)
    (Γ : Fin 4 → Z → End (Fin 8)) (Γs : Fin 4 → Z → SpinMat) (Γg : Fin 4 → Z → GaugeMat)
    (Rpar : Z → End (Fin 8)) (J : Z → Frame) (Jinv : Z → Back)
    (S : Z → SpinMat) (B Binv : Z → GaugeMat) :
    let Ω := Metric.ball (0 : E4) r ×ˢ Y;
    ContDiffOn ℝ ∞ Rpar Ω → ContDiffOn ℝ ∞ J Ω →
    (∀ z ∈ Ω, ∀ v : Input, Jinv z (J z v) = v) →
    (∀ z ∈ Ω, ∀ w : Heat, J z (Jinv z w) = w) →
    (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = 1 ∧ Rpar z * (Rpar z).adjoint = 1) →
    (∀ y ∈ Y, Rpar (0,y) = 1) →
    (∀ z ∈ Ω, fderiv ℝ Rpar z (z.1, 0) = -((∑ i, z.1 i • Γ i z) * Rpar z)) →
    (∀ z ∈ Ω, ∀ (i : Fin 4) (w : Input), (fderiv ℝ J z (basis i,0)) w +
      Matrix.toEuclideanLin (Matrix.kronecker (Γs i z) (1 : GaugeMat) +
        Matrix.kronecker (1 : SpinMat) (Γg i z)) (J z w) = J z (Γ i z w)) →
    ContDiffOn ℝ ∞ S Ω → ContDiffOn ℝ ∞ B Ω → ContDiffOn ℝ ∞ Binv Ω →
    (∀ y ∈ Y, S (0,y) = 1) →
    (∀ y ∈ Y, B (0,y) = 1 ∧ Binv (0,y) = 1) →
    (∀ z ∈ Ω, (S z)ᴴ * S z = 1 ∧ S z * (S z)ᴴ = 1) →
    (∀ z ∈ Ω, Binv z * B z = 1 ∧ B z * Binv z = 1) →
    (∀ z ∈ Ω, fderiv ℝ B z (z.1,0) = -((∑ i, z.1 i • Γg i z) * B z)) →
    (∀ z ∈ Ω, ∀ t ∈ Time,
      HasDerivWithinAt (S ∘ ray z)
        (-((∑ i : Fin 4, z.1 i • Γs i (ray z t)) * S (ray z t))) Time t) →
    ∀ z ∈ Ω, ∀ w : Heat,
      J z (Rpar z (Jinv (0,z.2) w)) = Matrix.toEuclideanLin (Matrix.kronecker (S z) (B z)) w ∧
      J (0,z.2) ((Rpar z).adjoint (Jinv z w)) =
        Matrix.toEuclideanLin (Matrix.kronecker (S z)ᴴ (Binv z)) w := by
  intro Ω hR hJ hLeft hRight hUnit hR0 hRD hJd hS hB hBinv hS0 hB0 hVal hBI hBD hSray
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  let P (z : Z) : End HeatIndex := matEnd HeatIndex (Matrix.kronecker (S z) (B z))
  let Q (z : Z) : End HeatIndex := matEnd HeatIndex (Matrix.kronecker (S z)ᴴ (Binv z))
  have PQ (z : Z) (hz : z ∈ Ω) : Q z * P z = 1 ∧ P z * Q z = 1 :=
    ⟨kron_inverse _ _ _ _ (hVal z hz).1 (hBI z hz).1,
      kron_inverse _ _ _ _ (hVal z hz).2 (hBI z hz).2⟩
  have holo {f : Z → SpinMat} {g : Z → GaugeMat}
      (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
      ContDiffOn ℝ ∞ (fun z => matEnd HeatIndex (Matrix.kronecker (f z) (g z))) Ω :=
    (matEndR HeatIndex).contDiff.comp_contDiffOn
      ((kronCLM.contDiff.comp_contDiffOn hf).clm_apply hg)
  have hPS : ContDiffOn ℝ ∞ P Ω := holo hS hB
  have hQS : ContDiffOn ℝ ∞ Q Ω := holo (spinAdjoint.contDiff.comp_contDiffOn hS) hBinv
  have hP0 (y : E4) (hy : y ∈ Y) : P (0,y) = 1 := by
    change matEnd HeatIndex (Matrix.kronecker (S (0,y)) (B (0,y))) = 1
    have hK : Matrix.kronecker (1 : SpinMat) (1 : GaugeMat) = (1 : HeatMat) :=
      Matrix.one_kronecker_one
    rw [hS0 y hy, (hB0 y hy).1, hK, matEnd_one]
  intro z hz
  let C : Back := Jinv (0,z.2)
  let F (q : Z) : End HeatIndex := (J q).comp ((Rpar q).comp C)
  let Kₛ (t : ℝ) := ∑ i, z.1 i • Γs i (ray z t)
  let K_g (t : ℝ) := ∑ i, z.1 i • Γg i (ray z t)
  let Kₐ (t : ℝ) := matEnd HeatIndex (Matrix.kronecker (Kₛ t) (1 : GaugeMat) +
    Matrix.kronecker (1 : SpinMat) (K_g t))
  have hFS : ContDiffOn ℝ ∞ F Ω := by
    have hCFrame := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Frame)
      (F := End (Fin 8) →L[ℝ] Frame) (n := ∞) composeFrame
    have hOuter : ContDiffOn ℝ ∞ (fun q : Z => composeFrame (J q)) Ω :=
      hCFrame.comp_contDiffOn hJ
    have hc : ContDiffOn ℝ ∞ (fun q => composeFrame (J q) (Rpar q)) Ω :=
      hOuter.clm_apply hR
    refine ((applyBack C).contDiff.comp_contDiffOn hc).congr (fun q _ => ?_)
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have hmap : MapsTo (ray z) Time Ω := fun t ht => ray_mem hz ⟨t,ht⟩
  have hContR : Continuous (ray z) := continuous_iff_continuousAt.mpr
    (fun t => (ray_derivative z t).continuousAt)
  have hF0 : F (ray z 0) = P (ray z 0) := by
    have hz0 : ((0 : E4), z.2) ∈ Ω := ⟨Metric.mem_ball_self hr, hz.2⟩
    rw [show ray z 0 = (0,z.2) by simp [ray], hP0 z.2 hz.2]
    apply ContinuousLinearMap.ext
    intro w
    simpa only [F, C, hR0 _ hz.2, ContinuousLinearMap.comp_apply,
      one_apply_eq_self] using hRight _ hz0 w
  have hPD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (P ∘ ray z) (-(Kₐ t * P (ray z t))) t := by
    have htI : t ∈ Time := ⟨ht.1.le, ht.2.le⟩
    have hzt := hmap htI
    have hS' := hSray z hz t htI
    have hb := hBD _ hzt
    rw [ray_sum_scale Γg z t, smul_mul_assoc, ← smul_neg] at hb
    have hB' := ray_deriv_of_euler hΩ B hB z t ht.1.ne' hzt (-(K_g t * B (ray z t))) hb
    have hd := kron_deriv hS' hB'.hasDerivWithinAt
    change HasDerivWithinAt (P ∘ ray z)
      (matEnd HeatIndex (Matrix.kronecker (S (ray z t)) (-(K_g t * B (ray z t))) +
        Matrix.kronecker (-(Kₛ t * S (ray z t))) (B (ray z t)))) Time t at hd
    rw [kron_rhs, map_neg, matEnd_mul] at hd
    exact hd.hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ hs => ⟨hs.1.le,hs.2.le⟩)
  have hFD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (F ∘ ray z) (-(Kₐ t * F (ray z t))) t := by
    have htI : t ∈ Time := ⟨ht.1.le, ht.2.le⟩
    let q := ray z t
    have hq : q ∈ Ω := hmap htI
    let Korig := ∑ i : Fin 4, z.1 i • Γ i q
    have hrD := hRD q hq
    change fderiv ℝ Rpar (ray z t) ((ray z t).1,0) = -((∑ i, (ray z t).1 i • Γ i (ray z t)) * _) at hrD
    rw [ray_sum_scale Γ z t, end_smul_mul, end_neg_smul] at hrD
    have hr' := ray_deriv_of_euler hΩ Rpar hR z t ht.1.ne' hq (-(Korig * Rpar q)) hrD
    have hjDiff : DifferentiableAt ℝ J q :=
      ((hJ q hq).contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
    have hj' : HasDerivAt (J ∘ ray z) (fderiv ℝ J q (z.1,0)) t :=
      hjDiff.hasFDerivAt.comp_hasDerivAt t (ray_derivative z t)
    have hh := (composeFrame.hasFDerivAt_of_bilinear hj'.hasFDerivAt hr'.hasFDerivAt).hasDerivAt
    have hEval : HasDerivAt (fun t => (J (ray z t)).comp (Rpar (ray z t)))
        ((J q).comp (-(Korig * Rpar q)) + (fderiv ℝ J q (z.1,0)).comp (Rpar q)) t := by
      simpa only [Function.comp_apply, add_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
        composeFrame_value] using hh
    have he := (applyBack C).hasFDerivAt.comp_hasDerivAt t hEval
    have hAlgebra := frame_sum J Γ Γs Γg q (hJd q hq) z.1
    have hEq : applyBack C ((J q).comp (-(Korig * Rpar q)) +
        (fderiv ℝ J q (z.1,0)).comp (Rpar q)) = -(Kₐ t * F q) := by
      apply ContinuousLinearMap.ext
      intro w
      have ha := DFunLike.congr_fun hAlgebra (Rpar q (C w))
      change (fderiv ℝ J q (z.1,0)) (Rpar q (C w)) +
        Kₐ t (J q (Rpar q (C w))) = J q (Korig (Rpar q (C w))) at ha
      change J q (-(Korig (Rpar q (C w)))) + (fderiv ℝ J q (z.1,0)) (Rpar q (C w)) =
        -(Kₐ t (J q (Rpar q (C w))))
      rw [map_neg, ← ha]
      abel
    rw [hEq] at he
    exact he
  have hSame := same_left_ode Kₐ (F ∘ ray z) (P ∘ ray z) (Q ∘ ray z)
    (hFS.continuousOn.comp hContR.continuousOn hmap) (hQS.continuousOn.comp hContR.continuousOn hmap)
    hF0 (fun t ht => PQ _ (hmap ht)) hFD hPD
    (fun t ht => ((hQS (ray z t) (hmap (show t ∈ Time from ⟨ht.1.le,ht.2.le⟩))).contDiffAt
      (hΩ.mem_nhds (hmap (show t ∈ Time from ⟨ht.1.le,ht.2.le⟩)))).differentiableAt (by simp) |>.comp t
        (ray_derivative z t).differentiableAt)
  have hFP : F z = P z := by
    have h := hSame (show (1 : ℝ) ∈ Time from timeOne.2)
    change F (ray z 1) = P (ray z 1) at h
    simpa only [ray, one_smul, Prod.mk.eta] using h
  intro w
  have hf : J z (Rpar z (C w)) = P z w := DFunLike.congr_fun hFP w
  refine ⟨hf.trans (matEnd_value _ _), ?_⟩
  have hz0 : ((0 : E4), z.2) ∈ Ω := ⟨Metric.mem_ball_self hr, hz.2⟩
  let v := J (0,z.2) ((Rpar z).adjoint (Jinv z w))
  have hFv : F z v = w := by
    change J z (Rpar z (Jinv (0,z.2) (J (0,z.2) ((Rpar z).adjoint (Jinv z w))))) = w
    rw [hLeft _ hz0]
    have hu := DFunLike.congr_fun (hUnit z hz).2 (Jinv z w)
    change Rpar z ((Rpar z).adjoint (Jinv z w)) = Jinv z w at hu
    rw [hu, hRight z hz]
  have hPv : P z v = w := hFP ▸ hFv
  have hw := DFunLike.congr_fun (PQ z hz).1 v
  change Q z (P z v) = v at hw
  rw [hPv] at hw
  exact hw.symm.trans (matEnd_value _ _)


run_cmd recordBoundary "SAME_NATIVE_RPAR_VERSUS_TRUE_SPIN_GAUGE_ALONG_THE_RAY"

set_option linter.unusedTactic false in
theorem the_same_radial_heat_transport_is_the_original_spin_gauge_product :
  let Z := E4 × E4;
  let F₈ := EuclideanSpace ℂ (Fin 8);
  let M₈ := F₈ →L[ℂ] F₈;
  let I := (Fin 2 ⊕ Fin 2) × Fin 2;
  let H := EuclideanSpace ℂ I;
  let M := S4AmbientClifford.M;
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let G := S4AmbientClifford.G;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a : S4) (c : Bool) (r : ℝ) (Y : Set E4),
    0 < r → r < Real.pi / 2 → IsOpen Y →
  let Ω := Metric.ball (0 : E4) r ×ˢ Y;
  let p := sphereMap c;
  let vN := fun (z : Z) => (conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1;
  ∀ (N : Z → S4),
    (∀ z : Z, (N z : E5) = Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • vN z) →
    ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω →
  let b := S4StereographicMetric.basis;
  let dN := fun (i : Fin 4) (z : Z) => fderiv ℝ (fun z : Z => (N z : E5)) z (b i, (0 : E4));
  let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (dN i z);
  let Γg := fun (i : Fin 4) (z : Z) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (N z) (tN i z);
  let Λ := fun (i : Fin 4) (z : Z) =>
    Matrix.toEuclideanLin (Matrix.kronecker
      (S4GrassmannConnection.connectionForm (N z) (tN i z)) (1 : K) +
        Matrix.kronecker (1 : M) (Γg i z));
    (∀ i, ContDiffOn ℝ ∞ (Γg i) Ω) →
  ∀ (Γ : Fin 4 → Z → M₈) (Rpar : Z → M₈)
    (J : Z → F₈ →L[ℂ] H) (Jinv : Z → H →L[ℂ] F₈),
    (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) →
    ContDiffOn ℝ ∞ Rpar Ω → ContDiffOn ℝ ∞ J Ω →
    (∀ z ∈ Ω, ∀ v : F₈, Jinv z (J z v) = v) →
    (∀ z ∈ Ω, ∀ w : H, J z (Jinv z w) = w) →
    (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧ Rpar z * (Rpar z).adjoint = (1 : M₈)) →
    (∀ y ∈ Y, Rpar (0,y) = (1 : M₈)) →
    (∀ z ∈ Ω, fderiv ℝ Rpar z (z.1, (0 : E4)) =
      -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) →
    (∀ z ∈ Ω, ∀ (i : Fin 4) (v : F₈),
      (fderiv ℝ J z (b i, (0 : E4))) v + Λ i z (J z v) = J z (Γ i z v)) →
  let ac := fun z : Z => Real.cos (‖z.1‖ / 2);
  let vc := fun z : Z => ((1 / 2 : ℝ) * Real.sinc (‖z.1‖ / 2)) • vN z;
  let S := fun z : Z => ac z • (1 : M) + G (vc z) * G (p z.2 : E5);
    ContDiffOn ℝ ∞ ac Ω ∧ ContDiffOn ℝ ∞ vc Ω ∧
    (∀ z ∈ Ω, inner ℝ (p z.2 : E5) (vc z) = 0 ∧
      (S z)ᴴ * S z = (1 : M) ∧ S z * (S z)ᴴ = (1 : M) ∧
      G (N z : E5) * S z = S z * G (p z.2 : E5)) ∧
    ∃ B Binv : Z → K,
      ContDiffOn ℝ ∞ B Ω ∧ ContDiffOn ℝ ∞ Binv Ω ∧
      (∀ y ∈ Y, B (0,y) = (1 : K) ∧ Binv (0,y) = (1 : K)) ∧
      (∀ z ∈ Ω, Binv z * B z = (1 : K) ∧ B z * Binv z = (1 : K)) ∧
      (∀ z ∈ Ω,
        fderiv ℝ B z (z.1, (0 : E4)) = -((∑ i : Fin 4, z.1 i • Γg i z) * B z)) ∧
      (∀ z ∈ Ω, ∀ w : H,
        J z (Rpar z (Jinv (0,z.2) w)) = Matrix.toEuclideanLin (Matrix.kronecker (S z) (B z)) w ∧
        J (0,z.2) ((Rpar z).adjoint (Jinv z w)) =
          Matrix.toEuclideanLin (Matrix.kronecker (S z)ᴴ (Binv z)) w) := by
  intro Z F₈ M₈ I H M K G E A a c r Y hr _hrπ hY Ω p vN N hN hNS b dN tN Γg Λ hg
    Γ Rpar J Jinv hΓ hR hJ hLeft hRight hUnit hR0 hRD hJd ac vc S
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hNFormula : ∀ z : Z, (N z : E5) = Real.cos ‖z.1‖ • (sphereMap c z.2 : E5) +
      Real.sinc ‖z.1‖ • normalizedPlane c z := hN
  obtain ⟨hAc, hVC, hS⟩ := spin_smooth c N hNFormula hNS
  have hVal (z : Z) (hz : z ∈ Ω) :
      (S z)ᴴ * S z = 1 ∧ S z * (S z)ᴴ = 1 ∧ G (N z : E5) * S z = S z * G (p z.2 : E5) := by
    change (spinFactor c z)ᴴ * spinFactor c z = 1 ∧
      spinFactor c z * (spinFactor c z)ᴴ = 1 ∧
      A4 (N z : E5) * spinFactor c z = spinFactor c z * A4 (sphereMap c z.2 : E5)
    have h := spin_values_on_ray c hY N hNFormula hNS z hz 1 timeOne.2
    exact ⟨by simpa only [ray, one_smul, Prod.mk.eta] using h.1,
      by simpa only [ray, one_smul, Prod.mk.eta] using h.2.1,
      by simpa only [ray, one_smul, Prod.mk.eta] using h.2.2.1⟩
  refine ⟨hAc, hVC, ?_, ?_⟩
  · intro z hz
    have ho : inner ℝ (p z.2 : E5) (vc z) = 0 := by
      change inner ℝ (sphereMap c z.2 : E5) (spinVec c z) = 0
      simp only [spinVec, real_inner_smul_right, (normalizedPlane_data c z).1, mul_zero]
    exact ⟨ho, hVal z hz⟩
  obtain ⟨B, Binv, hB, hBinv, hB0, hBI, hBD⟩ := smooth_gauge_factors r hr Y hY Γg hg
  refine ⟨B, Binv, hB, hBinv, hB0, hBI, hBD, ?_⟩
  let Γs (i : Fin 4) (z : Z) := S4GrassmannConnection.connectionForm (N z) (tN i z)
  have hS0 (y : E4) (_hy : y ∈ Y) : S (0,y) = 1 := spin_initial c y
  have hSray : ∀ z ∈ Ω, ∀ t ∈ Time, HasDerivWithinAt (S ∘ ray z)
      (-((∑ i : Fin 4, z.1 i • Γs i (ray z t)) * S (ray z t))) Time t := by
    intro z hz t ht
    exact (spin_values_on_ray c hY N hNFormula hNS z hz t ht).2.2.2
  exact chart_transport_identity hr hY Γ Γs Γg Rpar J Jinv S B Binv hR hJ hLeft hRight
    hUnit hR0 hRD hJd hS hB hBinv hS0 hB0
    (fun z hz => ⟨(hVal z hz).1, (hVal z hz).2.1⟩) hBI hBD hSray

run_cmd recordBoundary "EXACT_ORIGINAL_PRODUCTS_AND_SIMILARITY_INVERSE"

end KnotHolonomy.ProofExecution20261113.S4SameNativeRadialHeatTransportSplitsIntoActualSpinGauge
