import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace Interval BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option debug.skipKernelTC false

private def b646Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B646:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bbcfcb7b7e65_B646_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B646" then
    IO.FS.withFile "B646_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b646Boundary "BEGIN"




namespace KnotHolonomy.ProofExecution20261113.NativeRadialVolterraTransport

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Path (B : Type*) [TopologicalSpace B] := ContinuousMap Time B

private def zeroTime : Time := ⟨0, by simp [Time]⟩
private def oneTime : Time := ⟨1, by simp [Time]⟩

private def timeClamp (t : ℝ) : Time :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem timeClamp_continuous : Continuous timeClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem timeClamp_of_mem (t : ℝ) (ht : t ∈ Time) : timeClamp t = ⟨t, ht⟩ :=
  Subtype.ext <| by simp only [timeClamp, min_eq_right ht.2, max_eq_right ht.1]

private def clamped {B : Type*} [TopologicalSpace B] (f : Path B) (t : ℝ) : B :=
  f (timeClamp t)

private theorem clamped_continuous {B : Type*} [TopologicalSpace B] (f : Path B) :
    Continuous (clamped f) :=
  f.continuous.comp timeClamp_continuous

private theorem clamped_at {B : Type*} [TopologicalSpace B] (f : Path B)
    (t : ℝ) (ht : t ∈ Time) : clamped f t = f ⟨t, ht⟩ := by
  rw [clamped, timeClamp_of_mem t ht]

private def zeroExtension {B : Type*} [TopologicalSpace B] [Zero B] (f : Path B) (t : ℝ) : B :=
  if h : t ∈ Time then f ⟨t, h⟩ else 0

private theorem zeroExtension_at {B : Type*} [TopologicalSpace B] [Zero B] (f : Path B)
    (t : ℝ) (ht : t ∈ Time) : zeroExtension f t = f ⟨t, ht⟩ := dite_eq_left ht

section Primitive

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private def primitivePath (f : Path B) : Path B where
  toFun s := ∫ t in (0 : ℝ)..(s : ℝ), clamped f t
  continuous_toFun :=
    (intervalIntegral.continuous_primitive
      (fun a b => (clamped_continuous f).intervalIntegrable a b) 0).comp continuous_subtype_val

omit [CompleteSpace B] in
private theorem primitivePath_bound (f : Path B) (s : Time) :
    ‖primitivePath f s‖ ≤ ‖f‖ * (s : ℝ) := by
  have hb : ‖∫ t in (0 : ℝ)..(s : ℝ), clamped f t‖ ≤ ‖f‖ * |(s : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => ContinuousMap.norm_coe_le_norm f (timeClamp t))
  simpa only [primitivePath, ContinuousMap.coe_mk, sub_zero, abs_of_nonneg s.property.1] using hb

private def primitive : Path B →L[ℝ] Path B :=
  LinearMap.mkContinuous
    { toFun := primitivePath
      map_add' := fun f g => ContinuousMap.ext fun s => by
        exact intervalIntegral.integral_add ((clamped_continuous f).intervalIntegrable 0 s)
          ((clamped_continuous g).intervalIntegrable 0 s)
      map_smul' := fun c f => ContinuousMap.ext fun s => by
        exact intervalIntegral.integral_smul c (clamped f) }
    1 (fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le (primitivePath f) (norm_nonneg f)).2 fun s =>
        (primitivePath_bound f s).trans (mul_le_of_le_one_right (norm_nonneg f) s.property.2))

omit [CompleteSpace B] in
private theorem primitive_apply (f : Path B) (s : Time) :
    primitive f s = ∫ t in (0 : ℝ)..(s : ℝ), clamped f t := rfl

private theorem primitive_derivative (f : Path B) (s : ℝ) :
    HasDerivAt (fun r => ∫ t in (0 : ℝ)..r, clamped f t) (clamped f s) s :=
  intervalIntegral.integral_hasDerivAt_right ((clamped_continuous f).intervalIntegrable 0 s)
    (clamped_continuous f).stronglyMeasurable.stronglyMeasurableAtFilter
    (clamped_continuous f).continuousAt

end Primitive

run_cmd b646Boundary "EXACT_BOUNDED_CONTINUOUS_PATH_PRIMITIVE"

private theorem derivative_product {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {f g : ℝ → B} {f' g' : B} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  let m := ContinuousLinearMap.mul ℝ B
  have h := ((m.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).hasDerivAt
  apply h.congr_deriv
  simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
    m, ContinuousLinearMap.mul_apply', add_comm]

private theorem monomial_derivative (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m : ℝ) + 1) * x ^ m) x := by
  induction m with
  | zero =>
    simpa only [Nat.zero_add, pow_one, Nat.cast_zero, zero_add, pow_zero, one_mul]
      using hasDerivAt_id' x
  | succ m hm =>
    convert derivative_product hm (hasDerivAt_id' x) using 1
    · funext t
      exact pow_succ t (m + 1)
    · simp only [Nat.cast_succ, pow_succ x m, mul_one]
      ring

private theorem integral_monomial (m : ℕ) (s : ℝ) :
    (∫ t in (0 : ℝ)..s, t ^ m) = s ^ (m + 1) / ((m : ℝ) + 1) := by
  have hn : (m : ℝ) + 1 ≠ 0 := by positivity
  have hd (t : ℝ) :
      HasDerivAt (fun x : ℝ => x ^ (m + 1) / ((m : ℝ) + 1)) (t ^ m) t := by
    let L : ℝ →L[ℝ] ℝ := ((m : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    have hL (y : ℝ) : L y = y / ((m : ℝ) + 1) := by
      simp [L, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have h := L.hasFDerivAt.comp_hasDerivAt t (monomial_derivative m t)
    convert h using 1
    · funext x
      exact (hL (x ^ (m + 1))).symm
    · rw [hL, mul_div_cancel_left₀ _ hn]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
    (fun t _ => hd t) ((continuous_id.pow m).intervalIntegrable 0 s)
  simpa only [zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero] using hFTC

section Volterra

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private def volterra : Path B →L[ℝ] (Path B →L[ℝ] Path B) :=
  ((ContinuousLinearMap.compL ℝ (Path B) (Path B) (Path B)) primitive).comp
    (ContinuousLinearMap.mul ℝ (Path B))

omit [CompleteSpace B] in
private theorem volterra_apply (A u : Path B) (s : Time) :
    volterra A u s = ∫ t in (0 : ℝ)..(s : ℝ), clamped (A * u) t := rfl

omit [CompleteSpace B] in
private theorem volterra_integral (A u : Path B) (s : Time) :
    volterra A u s =
      ∫ t in (0 : ℝ)..(s : ℝ), zeroExtension A t * zeroExtension u t := by
  rw [volterra_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le s.property.1] at ht
  have hI : t ∈ Time := ⟨ht.1, ht.2.trans s.property.2⟩
  change clamped (A * u) t = zeroExtension A t * zeroExtension u t
  rw [clamped_at (A * u) t hI, zeroExtension_at A t hI, zeroExtension_at u t hI]
  rfl

private def factorialBound (a : ℝ) (m : ℕ) : ℝ :=
  a ^ m / (Nat.factorial m : ℝ)

private theorem factorialBound_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    0 ≤ factorialBound a m := by
  unfold factorialBound
  positivity

private theorem factorialBound_succ (a : ℝ) (m : ℕ) :
    a * factorialBound a m / ((m : ℝ) + 1) = factorialBound a (m + 1) := by
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hs : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [factorialBound, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hm, hs]

omit [CompleteSpace B] in
private theorem volterra_power_pointwise (A u : Path B) (m : ℕ) (s : Time) :
    ‖((volterra A) ^ m) u s‖ ≤ factorialBound ‖A‖ m * (s : ℝ) ^ m * ‖u‖ := by
  induction m generalizing s with
  | zero =>
    simpa only [pow_zero, one_apply_eq_self, factorialBound, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one, one_mul] using ContinuousMap.norm_coe_le_norm u s
  | succ m hm =>
    let v : Path B := ((volterra A) ^ m) u
    let a : ℝ := ‖A‖
    let Q : ℝ → ℝ := fun t => (a * factorialBound a m * ‖u‖) * t ^ m
    have hQ : Continuous Q := continuous_const.mul (continuous_id.pow _)
    have hqBound : ∀ t ∈ Ioc (0 : ℝ) (s : ℝ), ‖clamped (A * v) t‖ ≤ Q t := by
      intro t ht
      have hI : t ∈ Time := ⟨ht.1.le, ht.2.trans s.property.2⟩
      let τ : Time := ⟨t, hI⟩
      have hA : ‖A τ‖ ≤ a := ContinuousMap.norm_coe_le_norm A τ
      have hv : ‖v τ‖ ≤ factorialBound a m * t ^ m * ‖u‖ := hm τ
      rw [clamped_at (A * v) t hI]
      change ‖A τ * v τ‖ ≤ Q t
      calc
        _ ≤ ‖A τ‖ * ‖v τ‖ := norm_mul_le _ _
        _ ≤ a * (factorialBound a m * t ^ m * ‖u‖) :=
          mul_le_mul hA hv (norm_nonneg _) (norm_nonneg A)
        _ = Q t := by dsimp only [Q]; ring
    have hInt : ‖∫ t in (0 : ℝ)..(s : ℝ), clamped (A * v) t‖ ≤
        ∫ t in (0 : ℝ)..(s : ℝ), Q t :=
      intervalIntegral.norm_integral_le_of_norm_le s.property.1
        (Filter.Eventually.of_forall hqBound) (hQ.intervalIntegrable 0 s)
    have hValue : (∫ t in (0 : ℝ)..(s : ℝ), Q t) =
        factorialBound a (m + 1) * (s : ℝ) ^ (m + 1) * ‖u‖ := by
      dsimp only [Q]
      rw [intervalIntegral.integral_const_mul, integral_monomial, ← factorialBound_succ]
      ring
    rw [pow_succ', mul_apply_eq_comp, volterra_apply]
    exact hInt.trans_eq hValue

omit [CompleteSpace B] in
private theorem volterra_power_norm (A : Path B) (m : ℕ) :
    ‖(volterra A) ^ m‖ ≤ factorialBound ‖A‖ m := by
  have hm : 0 ≤ factorialBound ‖A‖ m :=
    factorialBound_nonneg (norm_nonneg A) m
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro u
  refine (ContinuousMap.norm_le (((volterra A) ^ m) u) (mul_nonneg hm (norm_nonneg u))).2 fun s => ?_
  calc
    _ ≤ factorialBound ‖A‖ m * (s : ℝ) ^ m * ‖u‖ := volterra_power_pointwise A u m s
    _ ≤ factorialBound ‖A‖ m * ‖u‖ := by
      have hs : (s : ℝ) ^ m ≤ 1 := pow_le_one₀ s.property.1 s.property.2
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm hs) (norm_nonneg u)

end Volterra

private theorem unit_add_of_factorial_bound {R : Type*} [NormedRing R] [CompleteSpace R]
    (K : R) (a : ℝ) (hK : ∀ m : ℕ, ‖K ^ m‖ ≤ factorialBound a m) :
    IsUnit (1 + K) := by
  have h : Summable (fun m : ℕ => (-K) ^ m) := by
    refine Summable.of_norm_bounded
      (g := fun m => factorialBound a m) (Real.summable_pow_div_factorial a) ?_
    intro m
    simpa only [norm_neg_pow] using hK m
  let S := ∑' m : ℕ, (-K) ^ m
  have hL : (1 + K) * S = 1 := by
    simpa only [sub_neg_eq_add] using h.one_sub_mul_tsum_pow
  have hR : S * (1 + K) = 1 := by
    simpa only [sub_neg_eq_add] using h.tsum_pow_mul_one_sub
  exact ⟨⟨1 + K, S, hL, hR⟩, rfl⟩

private theorem volterra_shift_unit {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (A : Path B) : IsUnit (1 + volterra A : Path B →L[ℝ] Path B) :=
  unit_add_of_factorial_bound (volterra A) ‖A‖ (volterra_power_norm A)

run_cmd b646Boundary "ACTUAL_VOLTERRA_FACTORIAL_BOUND_AND_TWO_SIDED_NEUMANN_INVERSE"

section Solution

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private def solution (A : Path B) : Path B :=
  Ring.inverse (1 + volterra A : Path B →L[ℝ] Path B) (1 : Path B)

private theorem solution_clamped_value (A : Path B) (s : Time) :
    solution A s = (1 : B) - ∫ t in (0 : ℝ)..(s : ℝ), clamped (A * solution A) t := by
  let C := (1 + volterra A : Path B →L[ℝ] Path B)
  have hC : C * Ring.inverse C = 1 := Ring.mul_inverse_cancel C (volterra_shift_unit A)
  have h : solution A s + volterra A (solution A) s = 1 :=
    DFunLike.congr_fun (DFunLike.congr_fun hC (1 : Path B)) s
  rw [← volterra_apply]
  exact eq_sub_iff_add_eq.mpr h

private theorem solution_value (A : Path B) (s : Time) :
    solution A s = (1 : B) -
      ∫ t in (0 : ℝ)..(s : ℝ), zeroExtension A t * zeroExtension (solution A) t := by
  rw [← volterra_integral, volterra_apply]
  exact solution_clamped_value A s

private def integralSolution (A : Path B) (s : ℝ) : B :=
  (1 : B) - ∫ t in (0 : ℝ)..s, clamped (A * solution A) t

private theorem integralSolution_on (A : Path B) (s : Time) :
    integralSolution A s = solution A s :=
  (solution_clamped_value A s).symm

private theorem integralSolution_derivative (A : Path B) (s : ℝ) :
    HasDerivAt (integralSolution A) (-clamped (A * solution A) s) s :=
  (primitive_derivative (A * solution A) s).const_sub (1 : B)

private theorem solution_derivative (A : Path B) (s : Time) :
    HasDerivWithinAt (zeroExtension (solution A)) (-(A s * solution A s))
      Time (s : ℝ) := by
  have h := integralSolution_derivative A (s : ℝ)
  rw [clamped_at (A * solution A) (s : ℝ) s.property] at h
  exact h.hasDerivWithinAt.congr_of_mem (fun t ht =>
    (zeroExtension_at (solution A) t ht).trans (integralSolution_on A ⟨t, ht⟩).symm) s.property

private theorem solution_unique (A V : Path B)
    (hV : ∀ s : Time, V s = (1 : B) -
      ∫ t in (0 : ℝ)..(s : ℝ), zeroExtension A t * zeroExtension V t) : V = solution A := by
  let C := (1 + volterra A : Path B →L[ℝ] Path B)
  have hIn : C V = 1 := by
    apply ContinuousMap.ext
    intro s
    have hs := hV s
    rw [← volterra_integral] at hs
    exact eq_sub_iff_add_eq.mp hs
  have hi : Ring.inverse C * C = 1 := Ring.inverse_mul_cancel C (volterra_shift_unit A)
  calc
    _ = (Ring.inverse C * C) V := (DFunLike.congr_fun hi V).symm
    _ = _ := congrArg (fun w : Path B => Ring.inverse C w) hIn


end Solution

private theorem smooth_apply_affineUnitInverse
    {X R Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] R) (ev : R →L[ℝ] Y) (h : ∀ x, IsUnit (1 + L x)) :
    ContDiff ℝ ∞ (fun x => ev (Ring.inverse (1 + L x))) := by
  let C (x : X) : R := 1 + L x
  have hLinear : ContDiff ℝ ∞ (⇑L : X → R) := L.contDiff
  have hC : ContDiff ℝ ∞ C := contDiff_const.add hLinear
  have hInv : ContDiff ℝ ∞ (fun x => Ring.inverse (C x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hAt : ContDiffAt ℝ ∞ Ring.inverse (C x) := by
      obtain ⟨w, hw⟩ := h x
      change ContDiffAt ℝ ∞ Ring.inverse (1 + L x)
      rw [← hw]
      exact contDiffAt_ringInverse ℝ w
    exact hAt.comp x hC.contDiffAt
  exact ev.contDiff.comp hInv

private theorem solution_smooth {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] :
    ContDiff ℝ ∞ (solution (B := B)) := by
  let ev : (Path B →L[ℝ] Path B) →L[ℝ] Path B :=
    ContinuousLinearMap.apply ℝ (Path B) (1 : Path B)
  exact smooth_apply_affineUnitInverse (X := Path B) (R := Path B →L[ℝ] Path B) (Y := Path B)
    (volterra (B := B)) ev (fun A => volterra_shift_unit A)

run_cmd b646Boundary "LITERAL_VOLTERRA_PATH_DERIVATIVE_UNIQUENESS_SMOOTHNESS"

section Skew

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  [StarRing B] [ContinuousStar B] [StarModule ℝ B]

private theorem solution_star_mul_self (A : Path B) (hA : ∀ s : Time, star (A s) = -(A s))
    (s : Time) : star (solution A s) * solution A s = (1 : B) := by
  let P : ℝ → B := integralSolution A
  let Q : ℝ → B := fun t => star (P t) * P t
  let adjointCLM : B →L[ℝ] B := (starL' ℝ : B ≃L[ℝ] B).toContinuousLinearMap
  have hQ (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (s : ℝ)) : HasDerivAt Q 0 t := by
    rw [uIcc_of_le s.property.1] at ht
    have htI : t ∈ Time := ⟨ht.1, ht.2.trans s.property.2⟩
    let τ : Time := ⟨t, htI⟩
    have hPt : P t = solution A τ := integralSolution_on A τ
    have hP := integralSolution_derivative A t
    rw [clamped_at (A * solution A) t htI] at hP
    have hd : HasDerivAt P (-(A τ * solution A τ)) t := hP
    have hd' : HasDerivAt (fun r => star (P r)) (star (-(A τ * solution A τ))) t :=
      adjointCLM.hasFDerivAt.comp_hasDerivAt t hd
    apply (derivative_product hd' hd).congr_deriv
    simp [hPt, star_neg, star_mul, hA, mul_assoc]
  have hFTC : (∫ _ in (0 : ℝ)..(s : ℝ), (0 : B)) = Q (s : ℝ) - Q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hQ (continuous_const.intervalIntegrable _ _)
  have hconst : Q (s : ℝ) = Q 0 := by simpa only [intervalIntegral.integral_zero, sub_eq_zero] using hFTC.symm
  have h0 : P 0 = (1 : B) := by simp [P, integralSolution]
  calc
    _ = Q (s : ℝ) := by
      change _ = star (integralSolution A s) * integralSolution A s
      rw [integralSolution_on A s]
    _ = Q 0 := hconst
    _ = _ := by change star (P 0) * P 0 = _; rw [h0, star_one, one_mul]

end Skew

run_cmd b646Boundary "ACTUAL_ADJOINT_PRODUCT_DERIVATIVE_AND_INITIAL_IDENTITY"

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

private theorem adjoint_left_to_right (u : H →L[ℂ] H)
    (hu : u.adjoint * u = 1) : u * u.adjoint = 1 := by
  have hleft : Function.LeftInverse u.adjoint u :=
    fun x => DFunLike.congr_fun hu x
  have hs : Function.Surjective u :=
    LinearMap.injective_iff_surjective.mp hleft.injective
  have hright : Function.RightInverse u.adjoint u := hleft.rightInverse_of_surjective hs
  exact ContinuousLinearMap.ext hright

end Hilbert

private def radialTransportClaim : Prop :=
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
    ∀ (Ω : Set Z), IsOpen Ω →
    ∀ (A : Z → Path), ContDiffOn ℝ ∞ A Ω →
    ∃ U : Z → Path,
      ContDiffOn ℝ ∞ U Ω ∧ ContDiffOn ℝ ∞ (fun z => U z s₁) Ω ∧
      (∀ z ∈ Ω,
        U z s₀ = (1 : L) ∧
        (∀ s : I, U z s = (1 : L) -
          ∫ t in (0 : ℝ)..(s : ℝ), (ext (A z) t) * (ext (U z) t)) ∧
        (∀ s : I, HasDerivWithinAt (ext (U z)) (-(A z s * U z s)) I (s : ℝ)) ∧
        (∀ V : Path, (∀ s : I, V s = (1 : L) -
          ∫ t in (0 : ℝ)..(s : ℝ), (ext (A z) t) * (ext V t)) → V = U z)) ∧
      ∀ z ∈ Ω, (∀ s : I, (A z s).adjoint = -(A z s)) →
        ∀ s : I, (U z s).adjoint * U z s = (1 : L) ∧
          U z s * (U z s).adjoint = (1 : L)

set_option linter.unusedTactic false in
theorem actual_matrix_radial_volterra_transport_exists_is_unique_smooth_and_unitary : radialTransportClaim := by
  unfold radialTransportClaim
  dsimp only
  intro n _hn Ω _hΩ A hA
  let H := EuclideanSpace ℂ (Fin n)
  let B := H →L[ℂ] H
  let U := fun z => solution (A z)
  have hU : ContDiffOn ℝ ∞ U Ω := solution_smooth.comp_contDiffOn hA
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · exact (ContinuousMap.evalCLM ℝ (M := B) oneTime).contDiff.comp_contDiffOn hU
  · intro z _hz
    refine ⟨?_, solution_value (A z), solution_derivative (A z), ?_⟩
    · simpa only [zeroTime, intervalIntegral.integral_same, sub_zero] using solution_value (A z) zeroTime
    · intro V hV
      exact solution_unique (A z) V hV
  · intro z _hz hSkew s
    have hStar (r : Time) : star (A z r) = -(A z r) := hSkew r
    have hLeft := solution_star_mul_self (A z) hStar s
    have hAdj : (U z s).adjoint * U z s = (1 : B) := hLeft
    exact ⟨hAdj, adjoint_left_to_right (U z s) hAdj⟩

run_cmd b646Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativeRadialVolterraTransport
