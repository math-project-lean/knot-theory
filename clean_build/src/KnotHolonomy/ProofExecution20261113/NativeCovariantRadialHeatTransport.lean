import KnotHolonomy.ProofExecution20261113.NativeRadialVolterraTransport
import KnotHolonomy.ProofExecution20261113.SmoothNativeRadialConnectionPath
import KnotHolonomy.ProofExecution20261113.S4NativeRadialHeatTransportMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace Interval BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

private def b650Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B650:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_40404a12c66a_B650_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B650" then
    IO.FS.withFile "B650_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b650Boundary "BEGIN"




namespace KnotHolonomy.ProofExecution20261113.NativeCovariantRadialHeatTransport

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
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

run_cmd b650Boundary "VOL_TERRA_RESCALING_AND_ENDPOINT_WITHIN_DERIVATIVE"

section CovariantMoment

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

private abbrev euler (f : Z → B) (z : Z) : B :=
  fderiv ℝ f z (z.1, (0 : E4))

private theorem euler_product {f g : Z → B} {z : Z}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    euler (fun y => f y * g y) z = euler f z * g z + f z * euler g z := by
  have h := congrArg (fun d : Z →L[ℝ] B => d (z.1, (0 : E4))) (fderiv_fun_mul' hf hg)
  exact h.trans (add_comm _ _)

private theorem forward_product_cancel (k r v dv : B) (j : ℝ) :
    (-(k * r) * v + r * dv) + k * (r * v) + j • (r * v) =
      r * (dv + j • v) := by
  simp only [neg_mul, mul_assoc, mul_add, mul_smul_comm]
  abel

private theorem backward_product (s k w dw : B) (j : ℝ) :
    ((s * k) * w + s * dw) + j • (s * w) =
      s * (dw + k * w + j • w) := by
  simp only [mul_assoc, mul_add, mul_smul_comm]
  abel

variable [CompleteSpace B] [StarRing B] [ContinuousStar B] [StarModule ℝ B]

private theorem covariant_moment (ρ : ℝ) (hρ : 0 < ρ) (Y : Set E4) (hY : IsOpen Y)
    (κ R : Z → B)
    (hR : ContDiffOn ℝ ∞ R (Metric.ball (0 : E4) ρ ×ˢ Y))
    (hR0 : ∀ y ∈ Y, R (0, y) = 1)
    (hRder : ∀ z ∈ Metric.ball (0 : E4) ρ ×ˢ Y, euler R z = -(κ z * R z))
    (hStar : ∀ z ∈ Metric.ball (0 : E4) ρ ×ˢ Y, star (κ z) = -(κ z))
    (hRight : ∀ z ∈ Metric.ball (0 : E4) ρ ×ˢ Y, R z * star (R z) = 1)
    (j : ℕ) (hj : 0 < j)
    (F : Z → B) (hF : ContDiffOn ℝ ∞ F (Metric.ball (0 : E4) ρ ×ˢ Y)) :
    let D := Metric.ball (0 : E4) ρ ×ˢ Y
    let Q := fun z : Z =>
      R z * (-∫ s in (0 : ℝ)..1, (s ^ (j - 1)) • (star (R (ray z s)) * F (ray z s)))
    ContDiffOn ℝ ∞ Q D ∧
      (∀ z ∈ D, euler Q z + κ z * Q z + (j : ℝ) • Q z = -F z) ∧
      (∀ y ∈ Y, Q (0, y) = -((j : ℝ)⁻¹ • F (0, y))) ∧
      ∀ (W : Z → B), DifferentiableOn ℝ W D →
        (∀ z ∈ D, euler W z + κ z * W z + (j : ℝ) • W z = -F z) →
        EqOn W Q D := by
  intro D Q
  have hD : IsOpen D := Metric.isOpen_ball.prod hY
  let adjointCLM : B →L[ℝ] B := (starL' ℝ : B ≃L[ℝ] B).toContinuousLinearMap
  let S : Z → B := fun z => star (R z)
  let G : Z → B := fun z => S z * F z
  have hS : ContDiffOn ℝ ∞ S D := adjointCLM.contDiff.comp_contDiffOn hR
  have hG : ContDiffOn ℝ ∞ G D := hS.mul hF
  let V : Z → B := fun z =>
    -∫ s in (0 : ℝ)..1, (s ^ (j - 1)) • G (ray z s)
  obtain ⟨hV, hVEuler, hV0, hVUnique⟩ :=
    S4NativeRadialHeatTransportMoment.original_radial_heat_transport_moment_is_smooth_and_unique
      B ρ hρ Y hY j hj G hG
  have atPoint (g : Z → B) (hg : ContDiffOn ℝ ∞ g D) (z : Z) (hz : z ∈ D) :
      DifferentiableAt ℝ g z :=
    (hg.differentiableOn (by simp) z hz).differentiableAt (hD.mem_nhds hz)
  have hSder (z : Z) (hz : z ∈ D) : euler S z = S z * κ z := by
    have hh := (adjointCLM.hasFDerivAt.comp z (atPoint R hR z hz).hasFDerivAt).fderiv
    have hEval : euler S z = star (euler R z) :=
      congrArg (fun d : Z →L[ℝ] B => d (z.1, (0 : E4))) hh
    rw [hEval, hRder z hz]
    change star (-(κ z * R z)) = star (R z) * κ z
    rw [star_neg, star_mul, hStar z hz, mul_neg, neg_neg]
  have hVV (z : Z) (hz : z ∈ D) : euler V z + (j : ℝ) • V z = -G z :=
    hVEuler z hz
  have hVsm : ContDiffOn ℝ ∞ V D := hV
  have hQsm : ContDiffOn ℝ ∞ Q D := hR.mul hVsm
  refine ⟨hQsm, ?_, ?_, ?_⟩
  · intro z hz
    change euler (fun q => R q * V q) z + κ z * (R z * V z) +
      (j : ℝ) • (R z * V z) = -F z
    rw [euler_product (atPoint R hR z hz) (atPoint V hVsm z hz), hRder z hz]
    calc
      _ = R z * (euler V z + (j : ℝ) • V z) :=
        forward_product_cancel (κ z) (R z) (V z) (euler V z) j
      _ = _ := by rw [hVV z hz]; simp only [G, S, mul_neg, ← mul_assoc, hRight z hz, one_mul]
  · intro y hy
    change R (0, y) * V (0, y) = _
    have hVzero : V (0, y) = -((j : ℝ)⁻¹ • G (0, y)) := hV0 y hy
    rw [hR0 y hy, one_mul, hVzero]
    simp only [G, S, hR0 y hy, star_one, one_mul]
  · intro W hW hWder
    let X : Z → B := fun z => S z * W z
    have hXDiff : DifferentiableOn ℝ X D := (hS.differentiableOn (by simp)).mul hW
    have hXEuler (z : Z) (hz : z ∈ D) : euler X z + (j : ℝ) • X z = -G z := by
      change euler (fun q => S q * W q) z + (j : ℝ) • (S z * W z) = -G z
      rw [euler_product (atPoint S hS z hz) ((hW z hz).differentiableAt (hD.mem_nhds hz)),
        hSder z hz]
      calc
        _ = S z * (euler W z + κ z * W z + (j : ℝ) • W z) :=
          backward_product (S z) (κ z) (W z) (euler W z) j
        _ = _ := by simp only [hWder z hz, mul_neg, G]
    have hXV : EqOn X V D := hVUnique X hXDiff hXEuler
    intro z hz
    have hXeq : S z * W z = V z := hXV hz
    change W z = R z * V z
    rw [← hXeq, ← mul_assoc]
    change W z = (R z * star (R z)) * W z
    rw [hRight z hz, one_mul]

end CovariantMoment

run_cmd b650Boundary "ACTUAL_B639_MOMENT_CONJUGATED_BY_SAME_RADIAL_PATH"

private def originalCovariantRadialClaim : Prop :=
    let E4 := EuclideanSpace ℝ (Fin 4)
    let Z := E4 × E4
    ∀ (n : ℕ), 0 < n →
    let H := EuclideanSpace ℂ (Fin n)
    let L := H →L[ℂ] H
    let I := Set.Icc (0 : ℝ) 1
    let Path := ContinuousMap I L
    let s₀ : I := ⟨0, by simp [I]⟩
    let s₁ : I := ⟨1, by simp [I]⟩
    let ext := fun (u : Path) (s : ℝ) => if hs : s ∈ I then u ⟨s, hs⟩ else 0
    ∀ (ρ : ℝ), 0 < ρ →
    ∀ (Y : Set E4), IsOpen Y →
    let Ω := Metric.ball (0 : E4) ρ ×ˢ Y
    ∀ (Γ : Fin 4 → Z → L), (∀ j, ContDiffOn ℝ ∞ (Γ j) Ω) →
      (∀ j z, z ∈ Ω → (Γ j z).adjoint = -(Γ j z)) →
      let radial := fun (z : Z) => ∑ j : Fin 4, z.1 j • Γ j z
      ∃ (A U : Z → Path) (R : Z → L),
        ContDiffOn ℝ ∞ A Ω ∧ ContDiffOn ℝ ∞ U Ω ∧ ContDiffOn ℝ ∞ R Ω ∧
        (∀ z ∈ Ω, ∀ s : I, A z s =
          ∑ j : Fin 4, z.1 j • Γ j ((s : ℝ) • z.1, z.2)) ∧
        (∀ z ∈ Ω,
          U z s₀ = (1 : L) ∧ R z = U z s₁ ∧
          (∀ s : I, U z s = (1 : L) -
            ∫ t in (0 : ℝ)..(s : ℝ), (ext (A z) t) * (ext (U z) t)) ∧
          (∀ s : I, HasDerivWithinAt (ext (U z)) (-(A z s * U z s)) I (s : ℝ)) ∧
          (∀ V : Path, (∀ s : I, V s = (1 : L) -
            ∫ t in (0 : ℝ)..(s : ℝ), (ext (A z) t) * (ext V t)) → V = U z)) ∧
        (∀ z ∈ Ω, ∀ (t s : I),
          U ((t : ℝ) • z.1, z.2) s = U z ⟨(t : ℝ) * (s : ℝ), by
            exact ⟨mul_nonneg t.2.1 s.2.1, (mul_le_of_le_one_left s.2.1 t.2.2).trans s.2.2⟩⟩) ∧
        (∀ z ∈ Ω, ∀ t : I, R ((t : ℝ) • z.1, z.2) = U z t) ∧
        (∀ y ∈ Y, R (0, y) = (1 : L)) ∧
        (∀ z ∈ Ω,
          fderiv ℝ R z (z.1, (0 : E4)) = -(radial z * R z) ∧
          (R z).adjoint * R z = (1 : L) ∧ R z * (R z).adjoint = (1 : L)) ∧
        ∀ (j : ℕ), 0 < j →
        ∀ (F : Z → L), ContDiffOn ℝ ∞ F Ω →
          let Q := fun z : Z =>
            R z * (-∫ s in (0 : ℝ)..1, (s ^ (j - 1)) •
              ((R (s • z.1, z.2)).adjoint * F (s • z.1, z.2)))
          ContDiffOn ℝ ∞ Q Ω ∧
          (∀ z ∈ Ω, fderiv ℝ Q z (z.1, (0 : E4)) + radial z * Q z +
            (j : ℝ) • Q z = -F z) ∧
          (∀ y ∈ Y, Q (0, y) = -((j : ℝ)⁻¹ • F (0, y))) ∧
          ∀ (W : Z → L), DifferentiableOn ℝ W Ω →
            (∀ z ∈ Ω, fderiv ℝ W z (z.1, (0 : E4)) + radial z * W z +
              (j : ℝ) • W z = -F z) → Set.EqOn W Q Ω

set_option linter.unusedTactic false in
theorem actual_radial_transport_and_all_inhomogeneous_covariant_moments : originalCovariantRadialClaim := by
  unfold originalCovariantRadialClaim
  dsimp only
  intro n hn ρ hρ Y hY Γ hΓ hSkew
  let Ω : Set Z := Metric.ball (0 : E4) ρ ×ˢ Y
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  let H := EuclideanSpace ℂ (Fin n)
  let B := H →L[ℂ] H
  let radial (z : Z) : B := ∑ j : Fin 4, z.1 j • Γ j z
  obtain ⟨A, hAS, hA, _hADer, hASkew⟩ :=
    SmoothNativeRadialConnectionPath.native_radial_contraction_is_a_smooth_compact_time_path
      n hn ρ hρ Y hY Γ hΓ
  obtain ⟨U, hUS, hRS, hUData, hUnit⟩ :=
    NativeRadialVolterraTransport.actual_matrix_radial_volterra_transport_exists_is_unique_smooth_and_unitary
      n hn Ω hΩ A hAS
  let R (z : Z) := U z timeOne
  have hRSmooth : ContDiffOn ℝ ∞ R Ω := hRS
  have hATime (z : Z) (hz : z ∈ Ω) : A z timeOne = radial z := by
    simpa only [timeOne, one_smul, radial] using hA z hz timeOne
  have hUVal (z : Z) (hz : z ∈ Ω) (s : Time) :
      U z s = (1 : B) - ∫ t in (0 : ℝ)..(s : ℝ), zeroExtend (A z) t * zeroExtend (U z) t :=
    (hUData z hz).2.1 s
  have hAU (z : Z) (hz : z ∈ Ω) (t s : Time) :
      A (ray z t) s = (t : ℝ) • A z (timeMul t s) := by
    rw [hA (ray z t) (ray_mem hz t) s, hA z hz (timeMul t s), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ray, timeMul, PiLp.smul_apply, smul_eq_mul, smul_smul,
      mul_comm (s : ℝ) (t : ℝ)]
  have hScale (z : Z) (hz : z ∈ Ω) (t s : Time) :
      U (ray z t) s = U z (timeMul t s) := by
    let V : Path B := (U z).comp (timeMulCM t)
    have hUnique : V = U (ray z t) :=
      (hUData (ray z t) (ray_mem hz t)).2.2.2 V
        (rescaled_volterra (A z) (A (ray z t)) (U z) t (hAU z hz t) (hUVal z hz))
    exact (DFunLike.congr_fun hUnique s).symm
  have hEnd (z : Z) (hz : z ∈ Ω) (t : Time) : R (ray z t) = U z t := by
    change U (ray z t) timeOne = _
    rw [hScale z hz t timeOne, timeMul_one]
  have hRzero (y : E4) (hy : y ∈ Y) : R (0, y) = (1 : B) := by
    have hz : ((0 : E4), y) ∈ Ω := ⟨Metric.mem_ball_self hρ, hy⟩
    have h := hEnd (0, y) hz timeZero
    change R ((0 : ℝ) • (0 : E4), y) = U (0, y) timeZero at h
    rw [zero_smul] at h
    exact h.trans (hUData (0, y) hz).1
  run_tac do liftM (b650Boundary "ACTUAL_B647_COEFFICIENT_AND_B646_RESCALED_SAME_PATH")
  have hRadialDeriv (z : Z) (hz : z ∈ Ω) : euler R z = -(radial z * R z) := by
    have hVol : HasDerivWithinAt (zeroExtend (U z)) (-(A z timeOne * U z timeOne)) Time 1 :=
      (hUData z hz).2.2.1 timeOne
    have h := endpoint_from_rescaling hΩ R (hRSmooth.differentiableOn (by simp)) hz
      (U z) (A z) (hEnd z hz) hVol
    rw [hATime z hz] at h
    exact h
  have hKSkew (z : Z) (hz : z ∈ Ω) : star (radial z) = -(radial z) := by
    have h := hASkew hSkew z hz timeOne
    rw [hATime z hz] at h
    exact h
  have hRUnit (z : Z) (hz : z ∈ Ω) :
      (R z).adjoint * R z = (1 : B) ∧ R z * (R z).adjoint = (1 : B) :=
    hUnit z hz (hASkew hSkew z hz) timeOne
  have hWholeR (z : Z) (hz : z ∈ Ω) :
      euler R z = -(radial z * R z) ∧
      (R z).adjoint * R z = (1 : B) ∧ R z * (R z).adjoint = (1 : B) :=
    ⟨hRadialDeriv z hz, hRUnit z hz⟩
  have hWholeU (z : Z) (hz : z ∈ Ω) :
      U z timeZero = (1 : B) ∧ R z = U z timeOne ∧
      (∀ s : Time, U z s = (1 : B) -
        ∫ t in (0 : ℝ)..(s : ℝ), zeroExtend (A z) t * zeroExtend (U z) t) ∧
      (∀ s : Time, HasDerivWithinAt (zeroExtend (U z)) (-(A z s * U z s)) Time (s : ℝ)) ∧
      (∀ V : Path B, (∀ s : Time, V s = (1 : B) -
        ∫ t in (0 : ℝ)..(s : ℝ), zeroExtend (A z) t * zeroExtend V t) → V = U z) :=
    ⟨(hUData z hz).1, rfl, (hUData z hz).2⟩
  refine ⟨A, U, R, hAS, hUS, hRSmooth, hA, hWholeU, hScale, hEnd, hRzero, hWholeR, ?_⟩
  intro j hj F hF
  exact covariant_moment ρ hρ Y hY radial R hRSmooth hRzero hRadialDeriv hKSkew
    (fun z hz => (hRUnit z hz).2) j hj F hF

run_cmd b650Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativeCovariantRadialHeatTransport
