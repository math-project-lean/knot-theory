import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateSchwartzEllipticEnergy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Set MeasureTheory
open scoped BigOperators ContDiff MeasureTheory ENNReal _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateLocalEllipticEnergy

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B295:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c7e4106b65f2_B295_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B295" then
    IO.FS.withFile "B295_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coord := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Lebesgue := (volume : Measure E4)
private abbrev EnergySpace := Lp Coord 2 Lebesgue

private theorem compact_of_zero_outside {K : Set E4} (hK : IsCompact K) (g : E4 → Coord)
    (hZero : ∀ x : E4, x ∉ K → g x = 0) : HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  by_contra hxK
  exact hx (hZero x hxK)

private theorem continuous_of_supported_continuousOn {K U : Set E4}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (g : E4 → Coord)
    (hCont : ContinuousOn g U) (hZero : ∀ x : E4, x ∉ K → g x = 0) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hCont.continuousAt (hU.mem_nhds hx)
  · have hxK : x ∈ Kᶜ := fun hk => hx (hKU hk)
    apply (continuousAt_const (y := (0 : Coord))).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact hZero y hy

private theorem compact_memLp_two (g : E4 → Coord) (hCont : Continuous g)
    (hCompact : HasCompactSupport g) : MemLp g 2 Lebesgue := by
  apply (memLp_two_iff_integrable_sq_norm hCont.aestronglyMeasurable).2
  apply (hCont.norm.pow 2).integrable_of_hasCompactSupport
  exact hCompact.comp_left (g := fun y : Coord => ‖y‖ ^ 2) (by simp)

private theorem integral_lp_norm_sq (g : EnergySpace) :
    (∫ x : E4, ‖g x‖ ^ 2 ∂Lebesgue) = ‖g‖ ^ 2 := by
  calc
    _ = ∫ x : E4, RCLike.re (inner ℂ (g x) (g x)) ∂Lebesgue := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (g x)
    _ = RCLike.re (∫ x : E4, inner ℂ (g x) (g x) ∂Lebesgue) :=
      integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) g g)
    _ = _ := by
      rw [← MeasureTheory.L2.inner_def]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) g).symm

private theorem sqrt_integral_eq_norm {g : E4 → Coord} (hg : MemLp g 2 Lebesgue) :
    Real.sqrt (∫ x : E4, ‖g x‖ ^ 2 ∂Lebesgue) = ‖hg.toLp g‖ := by
  have hIntegral : (∫ x : E4, ‖g x‖ ^ 2 ∂Lebesgue) =
      ∫ x : E4, ‖hg.toLp g x‖ ^ 2 ∂Lebesgue := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  rw [hIntegral, integral_lp_norm_sq, Real.sqrt_sq (norm_nonneg _)]

run_cmd recordBoundary "ACTUAL_COMPACT_L2_AND_INTEGRAL_NORM_END"

private theorem finite_coefficient_bound (A : Fin 4 → Coord →L[ℂ] Coord)
    (v : Fin 4 → Coord) (a : ℝ) (hA : (∑ i : Fin 4, ‖A i‖ ^ 2) ≤ a) :
    ‖∑ i : Fin 4, A i (v i)‖ ^ 2 ≤ a * ∑ i : Fin 4, ‖v i‖ ^ 2 := by
  have hNorm : ‖∑ i : Fin 4, A i (v i)‖ ≤ ∑ i : Fin 4, ‖A i‖ * ‖v i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (A i).le_opNorm (v i))
  calc
    _ ≤ (∑ i : Fin 4, ‖A i‖ * ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ ≤ (∑ i : Fin 4, ‖A i‖ ^ 2) * ∑ i : Fin 4, ‖v i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖A i‖) (fun i => ‖v i‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem norm_frozen_le
    (frozen actual err orderZero : E4 → Coord)
    (hFrozen : MemLp frozen 2 Lebesgue) (hActual : MemLp actual 2 Lebesgue)
    (hErr : MemLp err 2 Lebesgue) (hZero : MemLp orderZero 2 Lebesgue)
    (hDecomp : ∀ x, actual x = frozen x + err x + orderZero x) :
    ‖hFrozen.toLp frozen‖ ≤ ‖hActual.toLp actual‖ + (‖hErr.toLp err‖ + ‖hZero.toLp orderZero‖) := by
  let X : EnergySpace := hActual.toLp actual
  let Y : EnergySpace := hErr.toLp err
  let Z : EnergySpace := hZero.toLp orderZero
  have hLp : hFrozen.toLp frozen = X - (Y + Z) := by
    apply Lp.ext
    filter_upwards [hFrozen.coeFn_toLp, hActual.coeFn_toLp, hErr.coeFn_toLp, hZero.coeFn_toLp,
      Lp.coeFn_add Y Z, Lp.coeFn_sub X (Y + Z)] with x hxF hxA hxE hxZ hxAdd hxSub
    change X x = actual x at hxA
    change Y x = err x at hxE
    change Z x = orderZero x at hxZ
    change (Y + Z) x = Y x + Z x at hxAdd
    change (X - (Y + Z)) x = X x - (Y + Z) x at hxSub
    rw [hxF, hxSub, hxAdd, hxA, hxE, hxZ, hDecomp]
    abel
  rw [hLp]
  exact (norm_sub_le X (Y + Z)).trans (add_le_add le_rfl (norm_add_le Y Z))

run_cmd recordBoundary "FINITE_CAUCHY_SCHWARZ_AND_ACTUAL_L2_TRIANGLE_END"

theorem local_frozen_symbol_gradient_bound :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    ∀ (U : Set E4), IsOpen U →
    ∀ (A : Fin 4 → E4 → C →L[ℂ] C) (A₀ : Fin 4 → C →L[ℂ] C)
      (B : E4 → C →L[ℂ] C) (ellipticity M : ℝ),
      0 < ellipticity → 0 ≤ M →
      (∀ i : Fin 4, ContinuousOn (A i) U) → ContinuousOn B U →
      (∀ (ξ : E4) (v : C), ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 ≤
        ‖∑ i : Fin 4, ξ i • A₀ i v‖ ^ 2) →
      (∀ x : E4, x ∈ U → (∑ i : Fin 4, ‖A i x - A₀ i‖ ^ 2) ≤ ellipticity / 4) →
      (∀ x : E4, x ∈ U → ‖B x‖ ≤ M) →
      ∀ f : E4 → C, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
        let P := fun x : E4 => (∑ i : Fin 4, A i x (fderiv ℝ f x (basis i))) + B x (f x);
        Integrable (fun x : E4 => ‖P x‖ ^ 2) volume ∧
        (Real.sqrt ellipticity / 2) *
            Real.sqrt (∑ i : Fin 4, ∫ x : E4, ‖fderiv ℝ f x (basis i)‖ ^ 2) ≤
          Real.sqrt (∫ x : E4, ‖P x‖ ^ 2) + M * Real.sqrt (∫ x : E4, ‖f x‖ ^ 2) := by
  intro C U hU A A₀ B ellipticity M hEll hM hA hB hSymbol hLocalErr hLocalB f hf hCompact hSupport P
  let d (i : Fin 4) (x : E4) : C := fderiv ℝ f x (basis i)
  let frozen (x : E4) : C := ∑ i : Fin 4, A₀ i (d i x)
  let err (x : E4) : C := ∑ i : Fin 4, (A i x - A₀ i) (d i x)
  let orderZero (x : E4) : C := B x (f x)
  let supportF := tsupport f
  have hK : IsCompact supportF := hCompact
  have hdCont (i : Fin 4) : Continuous (d i) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdZero (x : E4) (hx : x ∉ supportF) (i : Fin 4) : d i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hi => hx (tsupport_fderiv_apply_subset ℝ (basis i) hi))
  have hfZero (x : E4) (hx : x ∉ supportF) : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hFrozenZero (x : E4) (hx : x ∉ supportF) : frozen x = 0 := by
    simp only [frozen, hdZero x hx, map_zero, Finset.sum_const_zero]
  have hErrZero (x : E4) (hx : x ∉ supportF) : err x = 0 := by
    simp only [err, hdZero x hx, map_zero, Finset.sum_const_zero]
  have hOrderZero (x : E4) (hx : x ∉ supportF) : orderZero x = 0 := by
    simp only [orderZero, hfZero x hx, map_zero]
  have hDecomp (x : E4) : P x = frozen x + err x + orderZero x := by
    change (∑ i : Fin 4, A i x (d i x)) + orderZero x = _
    simp only [frozen, err, _root_.sub_apply, Finset.sum_sub_distrib]
    abel
  have hFCont : Continuous frozen := continuous_finsetSum Finset.univ fun i _ =>
    (A₀ i).continuous.comp (hdCont i)
  have hECont : Continuous err := by
    apply continuous_of_supported_continuousOn hK hU hSupport err _ hErrZero
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      ((hA i).sub continuousOn_const).clm_apply (hdCont i).continuousOn
  have hZCont : Continuous orderZero :=
    continuous_of_supported_continuousOn hK hU hSupport orderZero
      (hB.clm_apply hf.continuous.continuousOn) hOrderZero
  have hPCont : Continuous P := by
    rw [show P = (fun x : E4 => frozen x + err x + orderZero x) from funext hDecomp]
    exact (hFCont.add hECont).add hZCont
  have hFrozenLp := compact_memLp_two frozen hFCont (compact_of_zero_outside hK frozen hFrozenZero)
  have hErrLp := compact_memLp_two err hECont (compact_of_zero_outside hK err hErrZero)
  have hOrderLp := compact_memLp_two orderZero hZCont (compact_of_zero_outside hK orderZero hOrderZero)
  have hPLp := compact_memLp_two P hPCont (compact_of_zero_outside hK P (fun x hx => by
    simp only [hDecomp, hFrozenZero x hx, hErrZero x hx, hOrderZero x hx, add_zero]))
  have hfLp := compact_memLp_two f hf.continuous hCompact
  have hdLp (i : Fin 4) := compact_memLp_two (d i) (hdCont i) (HasCompactSupport.fderiv_apply ℝ hCompact (basis i))
  have hIntD (i : Fin 4) : Integrable (fun x : E4 => ‖d i x‖ ^ 2) Lebesgue :=
    (memLp_two_iff_integrable_sq_norm (hdLp i).aestronglyMeasurable).1 (hdLp i)
  have hIntDSum : Integrable (fun x : E4 => ∑ i : Fin 4, ‖d i x‖ ^ 2) Lebesgue :=
    integrable_finsetSum Finset.univ (fun i _ => hIntD i)
  have hIntf := (memLp_two_iff_integrable_sq_norm hfLp.aestronglyMeasurable).1 hfLp
  have hIntP := (memLp_two_iff_integrable_sq_norm hPLp.aestronglyMeasurable).1 hPLp
  have hIntE := (memLp_two_iff_integrable_sq_norm hErrLp.aestronglyMeasurable).1 hErrLp
  have hIntZ := (memLp_two_iff_integrable_sq_norm hOrderLp.aestronglyMeasurable).1 hOrderLp
  let G : ℝ := ∑ i : Fin 4, ∫ x : E4, ‖d i x‖ ^ 2 ∂Lebesgue
  have hErrPoint (x : E4) : ‖err x‖ ^ 2 ≤ (ellipticity / 4) * ∑ i : Fin 4, ‖d i x‖ ^ 2 := by
    by_cases hx : x ∈ U
    · exact finite_coefficient_bound (fun i => A i x - A₀ i) (fun i => d i x)
        (ellipticity / 4) (hLocalErr x hx)
    · have hxK : x ∉ supportF := fun hk => hx (hSupport hk)
      simp only [hErrZero x hxK, hdZero x hxK, norm_zero, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero, mul_zero, le_refl]
  have hOrderPoint (x : E4) : ‖orderZero x‖ ^ 2 ≤ M ^ 2 * ‖f x‖ ^ 2 := by
    by_cases hx : x ∈ U
    · have h := pow_le_pow_left₀ (norm_nonneg _) ((B x).le_of_opNorm_le (hLocalB x hx) (f x)) 2
      simpa only [orderZero, mul_pow] using h
    · have hxK : x ∉ supportF := fun hk => hx (hSupport hk)
      simp [hOrderZero x hxK, hfZero x hxK]
  have hErrEnergy : (∫ x : E4, ‖err x‖ ^ 2 ∂Lebesgue) ≤ (ellipticity / 4) * G := by
    have h := integral_mono hIntE (hIntDSum.const_mul (ellipticity / 4)) hErrPoint
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hIntD i)] at h
    exact h
  have hOrderEnergy : (∫ x : E4, ‖orderZero x‖ ^ 2 ∂Lebesgue) ≤
      M ^ 2 * (∫ x : E4, ‖f x‖ ^ 2 ∂Lebesgue) := by
    have h := integral_mono hIntZ (hIntf.const_mul (M ^ 2)) hOrderPoint
    rwa [integral_const_mul] at h
  have hFrozenEnergy : ellipticity * G ≤ (∫ x : E4, ‖frozen x‖ ^ 2 ∂Lebesgue) :=
    FourCoordinateSchwartzEllipticEnergy.constant_symbol_integrated_elliptic_energy
      C C A₀ ellipticity hEll.le hSymbol f hCompact hf
  have hLower : Real.sqrt ellipticity * Real.sqrt G ≤ ‖hFrozenLp.toLp frozen‖ := by
    have h := Real.sqrt_le_sqrt hFrozenEnergy
    rwa [Real.sqrt_mul hEll.le, sqrt_integral_eq_norm hFrozenLp] at h
  have hUpperE : ‖hErrLp.toLp err‖ ≤ (Real.sqrt ellipticity / 2) * Real.sqrt G := by
    have h := Real.sqrt_le_sqrt hErrEnergy
    rwa [sqrt_integral_eq_norm hErrLp, Real.sqrt_mul (by positivity), Real.sqrt_div hEll.le,
      (show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])] at h
  have hUpperZ : ‖hOrderLp.toLp orderZero‖ ≤ M * Real.sqrt (∫ x : E4, ‖f x‖ ^ 2 ∂Lebesgue) := by
    have h := Real.sqrt_le_sqrt hOrderEnergy
    rwa [sqrt_integral_eq_norm hOrderLp, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM] at h
  have hBoth := hLower.trans ((norm_frozen_le frozen P err orderZero hFrozenLp hPLp hErrLp hOrderLp
    hDecomp).trans (add_le_add le_rfl (add_le_add hUpperE hUpperZ)))
  refine ⟨hIntP, ?_⟩
  rw [sqrt_integral_eq_norm hPLp]
  change (Real.sqrt ellipticity / 2) * Real.sqrt G ≤
    ‖hPLp.toLp P‖ + M * Real.sqrt (∫ x : E4, ‖f x‖ ^ 2 ∂Lebesgue)
  nlinarith only [hBoth]

run_cmd recordBoundary "ACTUAL_FROZEN_ENERGY_PERTURBATION_ABSORBED_END"

end KnotHolonomy.ProofExecution20261113.FourCoordinateLocalEllipticEnergy

run_cmd IO.eprintln "B295:SOURCE_EOF:NOT_PASS"
