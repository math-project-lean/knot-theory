import TauCeti.Analysis.Calculus.ContinuousMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixPicard
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasKeepsItsSameFixedAxisCharacter
import KnotHolonomy.ProofExecution20261113.OriginalNativeMatrixConnectionsReadTheirActualAdjointRows
import KnotHolonomy.Dots.Development.GaugeGeometry.GaugeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsActualSmoothPositiveCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev Time := Icc (0 : ℝ) 1

private def timeZero : Time := ⟨0, by simp⟩
private def timeOne : Time := ⟨1, by simp⟩
private def clampTime : ℝ → Time := projIcc 0 1 zero_le_one

private theorem clampTime_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    clampTime t = ⟨t, ht⟩ := projIcc_of_mem zero_le_one ht

private theorem continuous_clampTime : Continuous clampTime := continuous_projIcc

section LinearTransport

variable {X F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private def volterraCLM :
    C(Time, F →L[ℝ] F) →L[ℝ] C(Time, F) →L[ℝ] C(Time, F) :=
  (ContinuousLinearMap.compL ℝ C(Time, F) C(Time, F) C(Time, F)
    ContinuousMap.unitIntervalIntegral).comp ContinuousMap.applyContinuousLinearMap

omit [CompleteSpace F] in
private theorem volterraCLM_apply (L : C(Time, F →L[ℝ] F)) (p : C(Time, F)) (t : Time) :
    volterraCLM L p t = ∫ s in (0 : ℝ)..(t : ℝ), L (clampTime s) (p (clampTime s)) := by
  change (ContinuousMap.unitIntervalIntegral (ContinuousMap.applyContinuousLinearMap L p)) t = _
  simp [clampTime]

omit [CompleteSpace F] in
private theorem volterra_pow_apply_bound (L : C(Time, F →L[ℝ] F)) (p : C(Time, F)) (n : ℕ)
    (t : Time) :
    ‖((volterraCLM L) ^ n) p t‖ ≤ ‖L‖ ^ n / (n.factorial : ℝ) * (t : ℝ) ^ n * ‖p‖ := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.norm_coe_le_norm p t
  | succ n ih =>
    let K := volterraCLM L
    let f : ℝ → F := fun s => L (clampTime s) ((K ^ n) p (clampTime s))
    let c : ℝ := (‖L‖ ^ (n + 1) / (n.factorial : ℝ)) * ‖p‖
    have hf : Continuous f := by
      change Continuous fun s => L (clampTime s) ((K ^ n) p (clampTime s))
      exact (L.continuous.comp continuous_clampTime).clm_apply
        (((K ^ n) p).continuous.comp continuous_clampTime)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hbound (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : ‖f s‖ ≤ c * s ^ n := by
      have hst : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans t.2.2⟩
      have hpow := ih (clampTime s)
      have hsval : ((clampTime s : Time) : ℝ) = s := by rw [clampTime_apply hst]
      rw [hsval] at hpow
      calc
        ‖f s‖ ≤ ‖L (clampTime s)‖ * ‖(K ^ n) p (clampTime s)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖L‖ * (‖L‖ ^ n / (n.factorial : ℝ) * s ^ n * ‖p‖) :=
          mul_le_mul (ContinuousMap.norm_coe_le_norm L _) hpow (norm_nonneg _) (norm_nonneg L)
        _ = c * s ^ n := by dsimp [c]; rw [pow_succ]; ring
    have h₀ : (0 : ℝ) ≤ t := t.2.1
    have h₁ : (∫ s in (0 : ℝ)..(t : ℝ), c * s ^ n) =
        c * (t : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
      ring
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    calc
      ‖((volterraCLM L) ^ (n + 1)) p t‖ = ‖∫ s in (0 : ℝ)..(t : ℝ), f s‖ := by
        rw [pow_succ']
        change ‖volterraCLM L (((volterraCLM L) ^ n) p) t‖ = _
        rw [volterraCLM_apply]
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖f s‖ :=
        intervalIntegral.norm_integral_le_integral_norm h₀
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), c * s ^ n :=
        intervalIntegral.integral_mono_on h₀ (hf.norm.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _) hbound
      _ = ‖L‖ ^ (n + 1) / ((n + 1).factorial : ℝ) * (t : ℝ) ^ (n + 1) * ‖p‖ := by
        rw [h₁, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        dsimp [c]
        field_simp

omit [CompleteSpace F] in
private theorem volterra_pow_norm_bound (L : C(Time, F →L[ℝ] F)) (n : ℕ) :
    ‖(volterraCLM L) ^ n‖ ≤ ‖L‖ ^ n / (n.factorial : ℝ) := by
  have hnon : 0 ≤ ‖L‖ ^ n / (n.factorial : ℝ) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hnon
  intro p
  apply (ContinuousMap.norm_le _ (mul_nonneg hnon (norm_nonneg p))).mpr
  intro t
  apply (volterra_pow_apply_bound L p n t).trans
  have ht : (t : ℝ) ^ n ≤ 1 := pow_le_one₀ t.2.1 t.2.2
  calc
    _ ≤ (‖L‖ ^ n / (n.factorial : ℝ)) * 1 * ‖p‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hnon) (norm_nonneg _)
    _ = _ := by rw [mul_one]

private theorem one_sub_volterra_isUnit (L : C(Time, F →L[ℝ] F)) :
    IsUnit (1 - volterraCLM L) := by
  let T : C(Time, F) →L[ℝ] C(Time, F) := volterraCLM L
  have hbound : ∀ n : ℕ, ‖T ^ n‖ ≤ ‖L‖ ^ n / (n.factorial : ℝ) := volterra_pow_norm_bound L
  have hsum : Summable (fun n : ℕ => T ^ n) := Summable.of_norm_bounded
    (f := fun n : ℕ => T ^ n) (Real.summable_pow_div_factorial ‖L‖) hbound
  let W := C(Time, F)
  let cm := ContinuousLinearMap.compL ℝ W W W
  let _ : IsTopologicalRing (W →L[ℝ] W) :=
    { continuous_add := continuous_add
      continuous_neg := continuous_neg
      continuous_mul := (cm.continuous.comp continuous_fst).clm_apply continuous_snd }
  exact ⟨⟨1 - T, ∑' n : ℕ, T ^ n, hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

private def linearTransportPath (L : C(Time, F →L[ℝ] F)) (q : F) : C(Time, F) :=
  Ring.inverse (1 - volterraCLM L) (ContinuousMap.const Time q)

private theorem linearTransportPath_residual (L : C(Time, F →L[ℝ] F)) (q : F) :
    (1 - volterraCLM L) (linearTransportPath L q) = ContinuousMap.const Time q := by
  have h := Ring.mul_inverse_cancel _ (one_sub_volterra_isUnit L)
  exact congrArg (fun T : C(Time, F) →L[ℝ] C(Time, F) => T (ContinuousMap.const Time q)) h

private theorem linearTransportPath_eq (L : C(Time, F →L[ℝ] F)) (q : F) (t : Time) :
    linearTransportPath L q t = q +
      ∫ s in (0 : ℝ)..(t : ℝ), L (clampTime s) (linearTransportPath L q (clampTime s)) := by
  have h := congrArg (fun p : C(Time, F) => p t) (linearTransportPath_residual L q)
  simpa [sub_eq_iff_eq_add, add_comm, volterraCLM_apply] using h

private theorem contDiff_linearTransportPath (L : X → C(Time, F →L[ℝ] F))
    (hL : ContDiff ℝ ∞ L) (q : F) :
    ContDiff ℝ ∞ (fun x => linearTransportPath (L x) q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨u, hu⟩ := one_sub_volterra_isUnit (L x)
  have hw := contDiffAt_ringInverse (𝕜 := ℝ) (R := C(Time, F) →L[ℝ] C(Time, F)) (n := ∞) u
  rw [hu] at hw
  let W := C(Time, F)
  let I := C(Time, F →L[ℝ] F)
  let O := W →L[ℝ] W
  let K : I →L[ℝ] O := volterraCLM
  have hKs := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := I) (F := O) (n := ∞) K
  have hK : ContDiff ℝ ∞ (fun y => volterraCLM (L y)) := hKs.comp hL
  have hA : ContDiff ℝ ∞ (fun y => 1 - volterraCLM (L y)) := contDiff_const.sub hK
  exact ((hw.comp x hA.contDiffAt).clm_apply contDiffAt_const)

private theorem linearTransport_derivative (L : C(Time, F →L[ℝ] F)) (q : F) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => linearTransportPath L q (clampTime s))
      (L ⟨t, ht⟩ (linearTransportPath L q ⟨t, ht⟩)) (Icc (0 : ℝ) 1) t := by
  let f : ℝ → F := fun s => L (clampTime s) (linearTransportPath L q (clampTime s))
  have hf : Continuous f := (L.continuous.comp continuous_clampTime).clm_apply
    ((linearTransportPath L q).continuous.comp continuous_clampTime)
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 t) (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt).const_add q
  have hd' := hd.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  rw [show f t = L ⟨t, ht⟩ (linearTransportPath L q ⟨t, ht⟩) by simp [f, clampTime_apply ht]] at hd'
  refine hd'.congr (fun s hs => ?_) ?_
  · simpa [clampTime_apply hs, f] using linearTransportPath_eq L q ⟨s, hs⟩
  · simpa [clampTime_apply ht, f] using linearTransportPath_eq L q ⟨t, ht⟩

private theorem linearTransport_unique (L : C(Time, F →L[ℝ] F)) (q : F) (p : ℝ → F)
    (hzero : p 0 = q)
    (hderiv : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      HasDerivWithinAt p (L ⟨t, ht⟩ (p t)) (Icc (0 : ℝ) 1) t) :
    ∀ t : Time, p t = linearTransportPath L q t := by
  have hp : ContinuousOn p (Icc (0 : ℝ) 1) := fun t ht => (hderiv t ht).continuousWithinAt
  let p' : C(Time, F) := ⟨fun t => p t, continuousOn_iff_continuous_domRestrict.mp hp⟩
  let f : ℝ → F := fun s => L (clampTime s) (p' (clampTime s))
  have hf : Continuous f := (L.continuous.comp continuous_clampTime).clm_apply
    (p'.continuous.comp continuous_clampTime)
  have heq : (1 - volterraCLM L) p' = ContinuousMap.const Time q := by
    ext t
    have hsub : Icc 0 (t : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_right t.2.2
    have hint : (∫ s in (0 : ℝ)..(t : ℝ), f s) = p t - p 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1 (hp.mono hsub) _ (hf.intervalIntegrable _ _)
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := hsub ⟨hs.1.le, hs.2.le⟩
      have he : f s = L ⟨s, hs'⟩ (p s) := by
        dsimp [f]
        rw [clampTime_apply hs']
        rfl
      rw [he]
      exact (hderiv s hs').hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le t.2.2))
    change p t - volterraCLM L p' t = q
    rw [volterraCLM_apply]
    change p t - (∫ s in (0 : ℝ)..(t : ℝ), f s) = q
    rw [hint, hzero]
    abel
  have hA := Ring.inverse_mul_cancel _ (one_sub_volterra_isUnit L)
  have hh := congrArg (fun z => Ring.inverse (1 - volterraCLM L) z) heq
  change (Ring.inverse (1 - volterraCLM L) * (1 - volterraCLM L)) p' = linearTransportPath L q at hh
  rw [hA] at hh
  intro t
  exact congrArg (fun z : C(Time, F) => z t) hh

end LinearTransport

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

end


noncomputable section

open Set Filter MeasureTheory Matrix
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Dots.Development.FlatCorrespondence
  (matrixLeftMultiplication matrixLeftMultiplication_apply matrix_parallelODE_gram_hasDerivWithinAt_zero
    matrix_parallelODE_det_hasDerivWithinAt_zero matrixODE_constant_of_zero_derivative)

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

set_option autoImplicit false
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

private def timePath {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    (B : C(X × ℝ, F)) (x : X) : C(Time, F) :=
  B.comp ((ContinuousMap.const Time x).prodMk ⟨Subtype.val, continuous_subtype_val⟩)

private theorem contDiff_timePath {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : C(X × ℝ, F)) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (timePath B) := by
  let J : X →L[ℝ] C(Time, X × ℝ) :=
    ((ContinuousLinearMap.inl ℝ X ℝ).compLeftContinuous ℝ Time).comp
      (ContinuousLinearMap.const ℝ Time)
  let τ : C(Time, X × ℝ) := ⟨fun t => (0, t.val), continuous_const.prodMk continuous_subtype_val⟩
  have hEq (x : X) : J x + τ =
      (ContinuousMap.const Time x).prodMk ⟨Subtype.val, continuous_subtype_val⟩ := by
    ext t <;> simp [J, τ]
  have hJ : ContDiff ℝ ∞ (fun x => J x + τ) := J.contDiff.add (contDiff_const (c := τ))
  have h := (ContinuousMap.contDiff_postcomp (K := Time) (⊤ : ℕ∞) B hB).comp hJ
  change ContDiff ℝ ∞ (fun x => B.comp ((ContinuousMap.const Time x).prodMk
    ⟨Subtype.val, continuous_subtype_val⟩))
  simpa only [Function.comp_def, hEq] using h

private theorem smooth_su2_time_transport {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X × ℝ → Matrix2) (hB : ContDiff ℝ ∞ B) (hLie : ∀ x t, B (x,t) ∈ su2)
    (Q : SU2) :
    ∃ P : X → ℝ → Matrix2,
      (∀ x, P x 0 = (Q : Matrix2) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, P x t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          HasDerivWithinAt (P x) (-(B (x,t) * P x t)) (Icc (0 : ℝ) 1) t) ∧
      ContDiff ℝ ∞ (fun x => P x 1) ∧
      ∀ x (u v : ℝ → Matrix2), u 0 = v 0 →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (-(B (x,t) * u t)) (Icc (0 : ℝ) 1) t) →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (-(B (x,t) * v t)) (Icc (0 : ℝ) 1) t) →
        EqOn u v (Icc (0 : ℝ) 1) := by
  let B' : X × ℝ → Matrix2 →L[ℝ] Matrix2 := fun p => - matrixLeftMultiplication (B p)
  have hB' : ContDiff ℝ ∞ B' := (matrixLeftMultiplication.contDiff.fun_comp hB).neg
  let L := timePath ⟨B', hB'.continuous⟩
  have hL : ContDiff ℝ ∞ L := contDiff_timePath _ hB'
  let P : X → ℝ → Matrix2 := fun x t => linearTransportPath (L x) (Q : Matrix2) (clampTime t)
  have Hzero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hp0 (x : X) : P x 0 = (Q : Matrix2) := by
    rw [show P x 0 = linearTransportPath (L x) (Q : Matrix2) ⟨0, Hzero⟩ by
      simp only [P, clampTime_apply Hzero]]
    rw [linearTransportPath_eq]
    simp
  have hApp (x : X) (t : Time) (H : Matrix2) : L x t H = -(B (x,t) * H) := by
    change (- matrixLeftMultiplication (B (x,t))) H = _
    simp
  have hpD (x : X) (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt (P x) (-(B (x,t) * P x t)) (Icc (0 : ℝ) 1) t := by
    simpa only [hApp, P, clampTime_apply ht] using linearTransport_derivative (L x) (Q : Matrix2) t ht
  refine ⟨P, fun x => ⟨hp0 x, fun t ht => ⟨?_, hpD x t ht⟩⟩, ?_, ?_⟩
  · have hu := matrixODE_constant_of_zero_derivative (convex_Icc (0 : ℝ) 1)
      (fun s => (P x s)ᴴ * P x s)
      (fun s hs => matrix_parallelODE_gram_hasDerivWithinAt_zero (hLie x s).1 (hpD x s hs))
      Hzero ht
    have hd := matrixODE_constant_of_zero_derivative (convex_Icc (0 : ℝ) 1)
      (fun s => (P x s).det)
      (fun s hs => matrix_parallelODE_det_hasDerivWithinAt_zero (hLie x s).2 (hpD x s hs))
      Hzero ht
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, hu, hp0 x]
      exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp Q.property).1
    · rw [hd, hp0 x]
      exact (Matrix.mem_specialUnitaryGroup_iff.mp Q.property).2
  · exact (ContinuousMap.evalCLM ℝ (clampTime 1)).contDiff.fun_comp
      (contDiff_linearTransportPath L hL (Q : Matrix2))
  · intro x u v huv hu hv t ht
    have hdu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt u (L x ⟨s,hs⟩ (u s)) (Icc (0 : ℝ) 1) s := by simpa [hApp] using hu s hs
    have hdv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt v (L x ⟨s,hs⟩ (v s)) (Icc (0 : ℝ) 1) s := by simpa [hApp] using hv s hs
    exact (linearTransport_unique (L x) (v 0) u huv hdu ⟨t,ht⟩).trans
      (linearTransport_unique (L x) (v 0) v rfl hdv ⟨t,ht⟩).symm

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

end


noncomputable section

open scoped Matrix
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

set_option autoImplicit false
set_option maxHeartbeats 4000000

private def quaternionMatrix (a b : ℂ) : Matrix2 := !![a, b; -star b, star a]

private theorem quaternionMatrix_mul (a b c d : ℂ) :
    quaternionMatrix a b * quaternionMatrix c d =
      quaternionMatrix (a*c-b*star d) (a*d+b*star c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] <;> ring

private theorem quaternionMatrix_sub (a b c d : ℂ) :
    quaternionMatrix a b - quaternionMatrix c d = quaternionMatrix (a-c) (b-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix, sub_eq_add_neg, add_comm]

private theorem quaternionMatrix_real_smul (r : ℝ) (a b : ℂ) :
    (r : ℂ) • quaternionMatrix a b = quaternionMatrix ((r : ℂ)*a) ((r : ℂ)*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix, smul_eq_mul, mul_comm]

private theorem su2_star_eq_adjugate (A : SU2) :
    star (A : Matrix2) = Matrix.adjugate (A : Matrix2) := by
  have h := Matrix.mem_specialUnitaryGroup_iff.mp A.property
  have hs := Matrix.mem_unitaryGroup_iff'.mp h.1
  calc
    star (A : Matrix2) = star (A : Matrix2) * ((A : Matrix2) * Matrix.adjugate (A : Matrix2)) := by
      rw [Matrix.mul_adjugate, h.2, one_smul, mul_one]
    _ = Matrix.adjugate (A : Matrix2) := by rw [← mul_assoc, hs, one_mul]

private theorem su2_quaternion_form (A : SU2) :
    (A : Matrix2) = quaternionMatrix (A.val 0 0) (A.val 0 1) := by
  have h := su2_star_eq_adjugate A
  rw [Matrix.adjugate_fin_two] at h
  have h₀ := congrArg (fun M : Matrix2 => M 0 0) h
  have h₁ := congrArg (fun M : Matrix2 => M 1 0) h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.star_apply] at h₀ h₁ ⊢ <;> aesop

private theorem quaternionMatrix_det (a b : ℂ) :
    (quaternionMatrix a b).det = ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) := by
  simp [quaternionMatrix, Matrix.det_fin_two_of, ← Complex.mul_conj, mul_neg]

private theorem quaternionMatrix_mul_star (a b : ℂ) :
    quaternionMatrix a b * star (quaternionMatrix a b) =
      ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) • (1 : Matrix2) := by
  have hstar : star (quaternionMatrix a b) = quaternionMatrix (star a) (-b) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionMatrix, Matrix.star_apply]
  rw [hstar, quaternionMatrix_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, smul_eq_mul, ← Complex.mul_conj] <;> ring

private theorem quaternionMatrix_normalize (a b : ℂ) (h : quaternionMatrix a b ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ ((r : ℂ) • quaternionMatrix a b) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let c := Complex.normSq a + Complex.normSq b
  have hc : 0 < c := by
    apply lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    intro hz
    have h₁ : Complex.normSq a = 0 := by
      change 0 = Complex.normSq a + Complex.normSq b at hz
      linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
    have h₂ : Complex.normSq b = 0 := by
      change 0 = Complex.normSq a + Complex.normSq b at hz
      linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
    apply h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionMatrix, Complex.normSq_eq_zero.mp h₁, Complex.normSq_eq_zero.mp h₂]
  have hs := Real.sq_sqrt hc.le
  have hs0 := Real.sqrt_ne_zero'.2 hc
  let r := (Real.sqrt c)⁻¹
  have hr : r ^ 2 * c = 1 := by
    dsimp [r]
    rw [inv_pow, hs, inv_mul_cancel₀ hc.ne']
  have hrC : (r : ℂ) ^ 2 * (c : ℂ) = 1 := by exact_mod_cast hr
  refine ⟨r, inv_ne_zero hs0, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      quaternionMatrix_mul_star, smul_smul, smul_smul]
    simpa [← sq, c, mul_assoc] using congrArg (fun z : ℂ => z • (1 : Matrix2)) hrC
  · rw [Matrix.det_smul, Fintype.card_fin, quaternionMatrix_det]
    exact hrC

private theorem su2_add_star (A : SU2) :
    (A : Matrix2) + star (A : Matrix2) = Matrix.trace (A : Matrix2) • (1 : Matrix2) := by
  rw [su2_star_eq_adjugate, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, add_comm]

private theorem su2_matrix_star_mul (A : SU2) : star (A : Matrix2) * (A : Matrix2) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp A.property).1

private theorem su2_matrix_mul_star (A : SU2) : (A : Matrix2) * star (A : Matrix2) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp A.property).1

private theorem su2_intertwiner (A B : SU2) (htr : Matrix.trace (A : Matrix2) = Matrix.trace (B : Matrix2)) (T : Matrix2) :
    (A : Matrix2) * ((A : Matrix2) * T - T * star (B : Matrix2)) =
      ((A : Matrix2) * T - T * star (B : Matrix2)) * (B : Matrix2) := by
  have hA : (A : Matrix2) * (A : Matrix2) =
      Matrix.trace (A : Matrix2) • (A : Matrix2) - 1 := by
    have h := congrArg (fun K : Matrix2 => (A : Matrix2) * K) (su2_add_star A)
    simpa only [Matrix.mul_add, Matrix.mul_smul, mul_one, su2_matrix_mul_star, eq_sub_iff_add_eq] using h
  calc
    (A : Matrix2) * ((A : Matrix2) * T - T * star (B : Matrix2)) =
        Matrix.trace (A : Matrix2) • ((A : Matrix2) * T) - T -
          (A : Matrix2) * T * star (B : Matrix2) := by
      rw [mul_sub, ← mul_assoc _ _ T, hA, sub_mul, Matrix.smul_mul, one_mul, mul_assoc ..]
    _ = ((A : Matrix2) * T - T * star (B : Matrix2)) * (B : Matrix2) := by
      rw [sub_mul, mul_assoc T, su2_matrix_star_mul, mul_one]
      have h := congrArg (fun K : Matrix2 => (A : Matrix2) * T * K) (su2_add_star B)
      simp only [mul_add, Matrix.mul_smul, mul_one] at h
      rw [htr, ← h]
      abel

private theorem su2_intertwiner_nonzero (A B : SU2) (hab : A ≠ B) :
    ∃ a b : ℂ,
      (A : Matrix2) * quaternionMatrix a b - quaternionMatrix a b * star (B : Matrix2) ≠ 0 := by
  by_contra! h
  have hone : quaternionMatrix 1 0 = (1 : Matrix2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionMatrix]
  have hAB : (A : Matrix2) = star (B : Matrix2) := by
    simpa [hone, sub_eq_zero] using h 1 0
  have hcomm (a b : ℂ) : (A : Matrix2) * quaternionMatrix a b =
      quaternionMatrix a b * (A : Matrix2) := by
    nth_rw 2 [hAB]
    exact sub_eq_zero.mp (h a b)
  have hm := su2_quaternion_form A
  let a := A.val 0 0
  let b := A.val 0 1
  change (A : Matrix2) = quaternionMatrix a b at hm
  have hb := congrArg (fun M : Matrix2 => M 0 1) (hcomm Complex.I 0)
  rw [hm, quaternionMatrix_mul, quaternionMatrix_mul] at hb
  simp [quaternionMatrix] at hb
  have hb0 : b = 0 := by
    have hmul : Complex.I * (2 * b) = 0 := by linear_combination -hb
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)).resolve_left (by norm_num)
  have ha := congrArg (fun M : Matrix2 => M 0 1) (hcomm 0 1)
  rw [hm, quaternionMatrix_mul, quaternionMatrix_mul] at ha
  have ha' : a = star a := by simpa [quaternionMatrix] using ha
  have hself : star (A : Matrix2) = (A : Matrix2) := by
    rw [hm, hb0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionMatrix, Matrix.star_apply] <;>
      first | exact ha' | exact ha'.symm
  apply hab
  apply Subtype.ext
  calc
    (A : Matrix2) = star (A : Matrix2) := hself.symm
    _ = (B : Matrix2) := by rw [hAB, star_star]

private theorem su2_exists_intertwiner_of_trace (A B : SU2)
    (htr : Matrix.trace (A : Matrix2) = Matrix.trace (B : Matrix2)) :
    ∃ Q : SU2, A * Q = Q * B := by
  by_cases hab : A = B
  · exact ⟨1, by simp [hab]⟩
  obtain ⟨a, b, hT⟩ := su2_intertwiner_nonzero A B hab
  let T := quaternionMatrix a b
  let H := (A : Matrix2) * T - T * star (B : Matrix2)
  have hBstar : star (B : Matrix2) = ((B⁻¹ : SU2) : Matrix2) := rfl
  have hq : ∃ c d : ℂ, H = quaternionMatrix c d := by
    dsimp [H, T]
    rw [hBstar]
    let e := A.val 0 0
    let f := A.val 0 1
    let g := (B⁻¹ : SU2).val 0 0
    let h := (B⁻¹ : SU2).val 0 1
    refine ⟨(e*a-f*star b)-(a*g-b*star h), (e*b+f*star a)-(a*h+b*star g), ?_⟩
    rw [show (A : Matrix2) = quaternionMatrix e f from su2_quaternion_form A,
      show ((B⁻¹ : SU2) : Matrix2) = quaternionMatrix g h from su2_quaternion_form B⁻¹,
      quaternionMatrix_mul, quaternionMatrix_mul, quaternionMatrix_sub]
  obtain ⟨c, d, hcd⟩ := hq
  obtain ⟨r, _, hr⟩ := quaternionMatrix_normalize c d (by rwa [← hcd])
  refine ⟨⟨(r : ℂ) • H, by rwa [hcd]⟩, ?_⟩
  apply Subtype.ext
  change (A : Matrix2) * ((r : ℂ) • H) = ((r : ℂ) • H) * (B : Matrix2)
  rw [Matrix.mul_smul, Matrix.smul_mul, su2_intertwiner A B htr T]


private theorem cyclic_su2_exists_intertwiner_of_trace {ν : ℕ}
    (left right : Multiplicative (ZMod ν) →* SU2)
    (htr : ∀ d, Matrix.trace (left d : Matrix2) = Matrix.trace (right d : Matrix2)) :
    ∃ Q : SU2, ∀ d, left d * Q = Q * right d := by
  let g : Multiplicative (ZMod ν) := Multiplicative.ofAdd 1
  obtain ⟨Q, hQ⟩ := su2_exists_intertwiner_of_trace (left g) (right g) (htr g)
  let c : SU2 →* SU2 :=
    { toFun := fun v => Q * v * Q⁻¹
      map_one' := by simp
      map_mul' := fun u v => by simp [mul_assoc] }
  have hg : left g = c (right g) := (eq_mul_inv_iff_mul_eq).mpr hQ
  refine ⟨Q, fun d => ?_⟩
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd d)
  have hd : d = g ^ k := by
    rw [← show Multiplicative.ofAdd (k : ZMod ν) = d from congrArg Multiplicative.ofAdd hk]
    change Multiplicative.ofAdd (k : ZMod ν) = Multiplicative.ofAdd (k • (1 : ZMod ν))
    simp
  apply (eq_mul_inv_iff_mul_eq).mp
  change left d = c (right d)
  rw [hd, map_zpow left, map_zpow right, map_zpow c, hg]

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

end


noncomputable section

open Set Filter Matrix KnotHolonomy.FullContracts20261013
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff BigOperators
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence (matrix_hasDerivWithinAt_mul)

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd)
open OriginalNativeMatrixConnectionsReadTheirActualAdjointRows
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

set_option autoImplicit false
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
set_option maxRecDepth 4096

private abbrev e4Basis := EuclideanSpace.basisFun (Fin 4) ℝ

private def e4Coord (k : Fin 4) : E4 →L[ℝ] ℝ :=
  (e4Basis.toBasis.coord k).toContinuousLinearMap

private theorem e4Coord_apply (k : Fin 4) (x : E4) : e4Coord k x = x k := by
  simp [e4Coord, Module.Basis.coord_apply, EuclideanSpace.basisFun_repr]

private theorem e4_basis_eq (k : Fin 4) : S4StereographicMetric.basis k = e4Basis k := by
  simp [S4StereographicMetric.basis, EuclideanSpace.basisFun_apply]

private theorem e4_expand (x : E4) : ∑ k : Fin 4, x k • e4Basis k = x := by
  simpa [EuclideanSpace.basisFun_repr] using e4Basis.toBasis.sum_repr x

private def coordinateForm (A : Fin 4 → E4 → Matrix2) : E4 → E4 →L[ℝ] Matrix2 :=
  fun y => ∑ k : Fin 4, ContinuousLinearMap.smulRightL ℝ E4 Matrix2 (e4Coord k) (A k y)

private theorem coordinateForm_apply (A : Fin 4 → E4 → Matrix2) (y w : E4) :
    coordinateForm A y w = ∑ k : Fin 4, w k • A k y := by
  simp [coordinateForm, ContinuousLinearMap.smulRightL, e4Coord_apply]

private theorem coordinateForm_basis (A : Fin 4 → E4 → Matrix2) (y : E4) (k : Fin 4) :
    coordinateForm A y (e4Basis k) = A k y := by
  rw [coordinateForm_apply]
  simp [Finset.sum_ite_eq']

private theorem contDiff_coordinateForm (A : Fin 4 → E4 → Matrix2)
    (hA : ∀ k, ContDiff ℝ ∞ (A k)) : ContDiff ℝ ∞ (coordinateForm A) := by
  unfold coordinateForm
  apply ContDiff.sum
  intro k _
  exact (ContinuousLinearMap.smulRightL ℝ E4 Matrix2 (e4Coord k)).contDiff.fun_comp (hA k)

private theorem coordinateForm_lift_derivative (C : ActualNativeAdjointRead)
    (O : E4 ≃ₗᵢ[ℝ] E4) (L : E4 → Matrix2) (A : Fin 4 → E4 → V)
    (h : ∀ k y, derivativeRow L k y =
      overlapRelativeRow L (fun k y => ∑ l : Fin 4, (O (e4Basis k)) l • A l (O y)) A k y)
    (y w : E4) :
    fderiv ℝ L y w =
      L y * coordinateForm (fun k y => C.read (A k y)) y w -
        coordinateForm (fun k y => C.read (A k y)) (O y) (O w) * L y := by
  let F := coordinateForm (fun k y => C.read (A k y))
  have hb (k : Fin 4) : fderiv ℝ L y (e4Basis k) =
      L y * F y (e4Basis k) - F (O y) (O (e4Basis k)) * L y := by
    have hh := h k y
    unfold derivativeRow overlapRelativeRow at hh
    rw [e4_basis_eq k] at hh
    dsimp [F]
    rw [hh, coordinateForm_basis, coordinateForm_apply]
    simp only [← C.read_exact, map_sum, map_smul]
  let R : E4 →L[ℝ] E4 := O.toContinuousLinearEquiv.toContinuousLinearMap
  let rightMul : Matrix2 →L[ℝ] Matrix2 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M * L y
        map_add' := fun a b => add_mul a b _
        map_smul' := fun r a => by rw [RingHom.id_apply, Matrix.smul_mul] }
  let leftMul := KnotHolonomy.Dots.Development.FlatCorrespondence.matrixLeftMultiplication (L y)
  let D := leftMul.comp (F y) - rightMul.comp ((F (O y)).comp R)
  have hd : fderiv ℝ L y = D := by
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ L y w = D w
    rw [← e4_expand w, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, map_smul, hb]
    rfl
  rw [hd]
  rfl

private theorem derivative_radial_pull (C : ActualNativeAdjointRead)
    (O : E4 ≃ₗᵢ[ℝ] E4) (L : E4 → Matrix2) (A : Fin 4 → E4 → V)
    (hL : ContDiff ℝ ∞ L)
    (h : ∀ k y, derivativeRow L k y =
      overlapRelativeRow L (fun k y => ∑ l : Fin 4, (O (e4Basis k)) l • A l (O y)) A k y)
    (x : E4) (t : ℝ) :
    let F := coordinateForm (fun k y => C.read (A k y))
    HasDerivAt (fun s : ℝ => L (s • x))
      (L (t • x) * F (t • x) x - F (t • O x) (O x) * L (t • x)) t := by
  let F := coordinateForm (fun k y => C.read (A k y))
  have hc := ((hL.differentiable (by simp) (t • x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const x))
  rw [one_smul, coordinateForm_lift_derivative C O L A h (t • x) x, map_smul] at hc
  exact hc

private theorem actual_radial_transport {ν : ℕ} (R : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (L : DeckGroup ν → E4 → SU2) (τ : DeckGroup ν → SU2)
    (A : Fin 4 → E4 → V)
    (hA : ∀ k, ContDiff ℝ ∞ (A k))
    (hL : ∀ d, ContDiff ℝ ∞ (fun x => (L d x : Matrix2)))
    (hLone : ∀ x, L 1 x = 1)
    (hLmul : ∀ d d' x, L d' (R d x) * L d x = L (d' * d) x)
    (hτone : τ 1 = 1) (hτmul : ∀ d d', τ (d * d') = τ d * τ d')
    (hrow : ∀ d k x, derivativeRow (fun y => (L d y : Matrix2)) k x =
      overlapRelativeRow (fun y => (L d y : Matrix2))
        (fun k y => ∑ l : Fin 4, (R d (e4Basis k)) l • A l (R d y)) A k x)
    (htr : ∀ d, Matrix.trace (L d 0 : Matrix2) = Matrix.trace (τ d : Matrix2)) :
    ∃ (Q : SU2) (P : E4 → ℝ → Matrix2) (Ru : E4 → SU2),
      (∀ d, L d 0 * Q = Q * τ d) ∧
      (∀ x, P x 0 = (Q : Matrix2) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, P x t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          HasDerivWithinAt (P x) (-((∑ k : Fin 4, x k • matrixRead (A k (t • x))) * P x t))
            (Icc (0 : ℝ) 1) t) ∧
      (∀ x, (Ru x : Matrix2) = P x 1) ∧
      Ru 0 = Q ∧
      ContDiff ℝ ∞ (fun x => (Ru x : Matrix2)) ∧
      (∀ d x, L d x * Ru x = Ru (R d x) * τ d) := by
  let left : DeckGroup ν →* SU2 :=
    { toFun := fun d => L d 0
      map_one' := hLone 0
      map_mul' := fun d d' => by simpa only [map_zero] using (hLmul d' d 0).symm }
  let right : DeckGroup ν →* SU2 :=
    { toFun := τ
      map_one' := hτone
      map_mul' := hτmul }
  obtain ⟨Q, hQ⟩ := cyclic_su2_exists_intertwiner_of_trace left right htr
  change ∀ d, L d 0 * Q = Q * τ d at hQ
  obtain ⟨C⟩ := the_actual_native_adjoint_matrix_read_has_its_same_linear_lift
  let F := coordinateForm (fun k y => C.read (A k y))
  let B : E4 × ℝ → Matrix2 := fun p => F (p.2 • p.1) p.1
  have hF : ContDiff ℝ ∞ F := contDiff_coordinateForm _ fun k => C.read.contDiff.fun_comp (hA k)
  have hB : ContDiff ℝ ∞ B := (hF.fun_comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst
  have hBval (x : E4) (t : ℝ) : B (x,t) = ∑ k : Fin 4, x k • matrixRead (A k (t • x)) := by
    rw [show B (x,t) = F (t • x) x from rfl, coordinateForm_apply]
    simp [C.read_exact]
  have hBsu (x : E4) (t : ℝ) : B (x,t) ∈ su2 := by
    rw [show B (x,t) = F (t • x) x from rfl, coordinateForm_apply]
    exact su2.toSubmodule.sum_mem fun i _ => su2.toSubmodule.smul_mem _ (C.read_mem _)
  obtain ⟨P, hP, hPS, hUnique⟩ := smooth_su2_time_transport B hB hBsu Q
  have h01 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  let Ru : E4 → SU2 := fun x => ⟨P x 1, ((hP x).2 1 h01).1⟩
  refine ⟨Q, P, Ru, hQ, ?_, fun _ => rfl, ?_, hPS, ?_⟩
  · simpa only [hBval] using hP
  · have hh := hUnique 0 (P 0) (fun _ => (Q : Matrix2)) (hP 0).1
      (fun t ht => ((hP 0).2 t ht).2) ?_ h01
    · exact Subtype.ext hh
    · intro t ht
      simp [B, F, hasDerivWithinAt_const]
  · intro d x
    let U : ℝ → Matrix2 := fun t => (L d (t • x) : Matrix2) * P x t
    let W : ℝ → Matrix2 := fun t => P (R d x) t * (τ d : Matrix2)
    have hU0 : U 0 = W 0 := by
      have hMatrix : (L d 0 : Matrix2) * (Q : Matrix2) = (Q : Matrix2) * (τ d : Matrix2) :=
        congrArg (fun K : SU2 => (K : Matrix2)) (hQ d)
      simpa only [U, W, zero_smul, (hP x).1, (hP (R d x)).1] using hMatrix
    have hU (t : ℝ) (ht : t ∈ Icc 0 1) :
        HasDerivWithinAt U (-(B (R d x,t) * U t)) (Icc (0 : ℝ) 1) t := by
      have hh := matrix_hasDerivWithinAt_mul
        (derivative_radial_pull C (R d) (fun y => (L d y : Matrix2)) A (hL d) (hrow d) x t).hasDerivWithinAt
        ((hP x).2 t ht).2
      apply hh.congr_deriv
      dsimp [U, B, F]
      noncomm_ring
    have hW (t : ℝ) (ht : t ∈ Icc 0 1) :
        HasDerivWithinAt W (-(B (R d x,t) * W t)) (Icc (0 : ℝ) 1) t := by
      have hh := matrix_hasDerivWithinAt_mul ((hP (R d x)).2 t ht).2
        (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (τ d : Matrix2))
      apply hh.congr_deriv
      dsimp [W]
      simp [mul_assoc]
    apply Subtype.ext
    change (L d x : Matrix2) * P x 1 = P (R d x) 1 * (τ d : Matrix2)
    simpa only [U, W, one_smul] using hUnique (R d x) U W hU0 hU hW h01

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

end


noncomputable section

open Set Filter Matrix KnotHolonomy.FullContracts20261013
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff BigOperators
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Dots.Development.GaugeGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalNativeMatrixConnectionsReadTheirActualAdjointRows
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

set_option autoImplicit false
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
set_option maxRecDepth 4096

private theorem native_curvature_eq_form
    (H : E4 → E4 →L[ℝ] Matrix2) (hH : ContDiff ℝ ∞ H)
    (a : Fin 4 → E4 → Matrix2) (ha : ∀ k x, a k x = H x (e4Basis k))
    (k l : Fin 4) (x : E4) :
    nativeMatrixCurvature a (fun j i => derivativeRow (a i) j) k l x =
      matrixFormCurvature H x (e4Basis k) (e4Basis l) := by
  have hD (j i : Fin 4) : derivativeRow (a i) j x =
      (fderiv ℝ H x (e4Basis j)) (e4Basis i) := by
    unfold derivativeRow
    rw [funext (ha i), e4_basis_eq, form_coefficient_fderiv_apply H (hH.differentiable (by simp) x)]
  simp only [nativeMatrixCurvature, matrixFormCurvature, hD, ha]

private theorem gauge_invariant_curvature_skew (a : Fin 4 → E4 → Matrix2)
    (k l : Fin 4) (x : E4) :
    nativeMatrixCurvature a (fun j i => derivativeRow (a i) j) k l x =
      -nativeMatrixCurvature a (fun j i => derivativeRow (a i) j) l k x := by
  unfold nativeMatrixCurvature
  abel

private theorem radial_gauge_matrix_value (F : E4 → E4 →L[ℝ] Matrix2)
    (U : E4 → SU2) (hU : ContDiff ℝ ∞ (fun x => (U x : Matrix2))) (x w : E4) :
    gaugeTransformForm F (fun x => (U x)⁻¹) x w =
      (((U x)⁻¹ : SU2) : Matrix2) *
        (F x w * (U x : Matrix2) + fderiv ℝ (fun y => (U y : Matrix2)) x w) := by
  have hCancel : (↑((U x)⁻¹) : Matrix2) * (U x : Matrix2) = 1 := by
    change (↑((U x)⁻¹ * U x) : Matrix2) = 1
    simp
  rw [gaugeTransformForm_apply, su2Inverse_fderiv_apply U hU]
  simp only [inv_inv, sub_neg_eq_add, neg_mul, mul_add]
  rw [mul_assoc _ _ (U x : Matrix2), ← mul_assoc _ _ (U x : Matrix2),
    mul_assoc _ (↑((U x)⁻¹) : Matrix2), hCancel, mul_one, mul_assoc]

private theorem radial_gauge_equivariant_form (C : ActualNativeAdjointRead)
    (O : E4 ≃ₗᵢ[ℝ] E4) (L U : E4 → SU2) (τ : SU2) (A : Fin 4 → E4 → V)
    (hL : ContDiff ℝ ∞ (fun x => (L x : Matrix2)))
    (hU : ContDiff ℝ ∞ (fun x => (U x : Matrix2)))
    (hRow : ∀ k y, derivativeRow (fun x => (L x : Matrix2)) k y =
      overlapRelativeRow (fun x => (L x : Matrix2))
        (fun k y => ∑ l : Fin 4, (O (e4Basis k)) l • A l (O y)) A k y)
    (hEqu : ∀ x, L x * U x = U (O x) * τ) (x w : E4) :
    let F := coordinateForm (fun k y => C.read (A k y))
    let B := gaugeTransformForm F (fun x => (U x)⁻¹)
    B (O x) (O w) = (τ : Matrix2) * B x w * (((τ⁻¹ : SU2) : Matrix2)) := by
  let F := coordinateForm (fun k y => C.read (A k y))
  let B := gaugeTransformForm F (fun x => (U x)⁻¹)
  let Uₘ : E4 → Matrix2 := fun x => (U x : Matrix2)
  let Lₘ : E4 → Matrix2 := fun x => (L x : Matrix2)
  let D := fderiv ℝ Uₘ
  have hEquₘ (z : E4) : Lₘ z * Uₘ z = Uₘ (O z) * (τ : Matrix2) :=
    congrArg (fun q : SU2 => (q : Matrix2)) (hEqu z)
  have hA := coordinateForm_lift_derivative C O Lₘ A hRow x w
  have hD : D (O x) (O w) * (τ : Matrix2) = fderiv ℝ Lₘ x w * Uₘ x + Lₘ x * D x w := by
    let O' := O.toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp := (hU.differentiable (by simp) (O x)).hasFDerivAt.comp x O'.hasFDerivAt
    have hR := matrix_fderiv_mul_apply (u := w) hcomp.differentiableAt
      (differentiableAt_const (c := (τ : Matrix2)))
    have hL' := matrix_fderiv_mul_apply (u := w)
      (hL.differentiable (by simp) x) (hU.differentiable (by simp) x)
    change fderiv ℝ (fun z => Uₘ (O z) * (τ : Matrix2)) x w = _ at hR
    rw [← funext hEquₘ] at hR
    rw [hcomp.fderiv, fderiv_const_apply] at hR
    dsimp [O'] at hR
    change fderiv ℝ (fun z => Lₘ z * Uₘ z) x w = _ at hR
    rw [_root_.zero_apply, mul_zero, add_zero] at hR
    exact hR.symm.trans hL'
  have hY : (F (O x) (O w) * Uₘ (O x) + D (O x) (O w)) * (τ : Matrix2) =
      Lₘ x * (F x w * Uₘ x + D x w) := by
    rw [add_mul, mul_assoc (F (O x) (O w)), ← hEquₘ x, hD, hA]
    noncomm_ring
  have hInv : ((U (O x))⁻¹ : SU2) * L x = τ * (U x)⁻¹ := by
    calc
      ((U (O x))⁻¹ : SU2) * L x =
          (((U (O x))⁻¹ : SU2) * (L x * U x)) * (U x)⁻¹ := by simp [mul_assoc]
      _ = τ * (U x)⁻¹ := by rw [hEqu x]; simp
  have hInvₘ : (((U (O x))⁻¹ : SU2) : Matrix2) * Lₘ x =
      (τ : Matrix2) * (((U x)⁻¹ : SU2) : Matrix2) :=
    congrArg (fun q : SU2 => (q : Matrix2)) hInv
  have hτₘ : (τ : Matrix2) * ((τ⁻¹ : SU2) : Matrix2) = 1 := by
    change (↑(τ * τ⁻¹) : Matrix2) = 1
    simp
  change B (O x) (O w) = (τ : Matrix2) * B x w * ((τ⁻¹ : SU2) : Matrix2)
  change gaugeTransformForm F (fun x => (U x)⁻¹) (O x) (O w) =
    (τ : Matrix2) * gaugeTransformForm F (fun x => (U x)⁻¹) x w * ((τ⁻¹ : SU2) : Matrix2)
  rw [radial_gauge_matrix_value F U hU, radial_gauge_matrix_value F U hU]
  let Y := F x w * Uₘ x + D x w
  let Y' := F (O x) (O w) * Uₘ (O x) + D (O x) (O w)
  let G : Matrix2 := ((U x)⁻¹ : SU2)
  let G' : Matrix2 := ((U (O x))⁻¹ : SU2)
  let τm : Matrix2 := τ
  let τi : Matrix2 := (τ⁻¹ : SU2)
  change G' * Y' = τm * (G * Y) * τi
  calc
    G' * Y' = G' * (Y' * τm) * τi := by
      rw [← mul_assoc G' Y' τm, mul_assoc (G' * Y') τm τi, show τm * τi = 1 from hτₘ, mul_one]
    _ = G' * (Lₘ x * Y) * τi := by rw [show Y' * τm = Lₘ x * Y from hY]
    _ = τm * (G * Y) * τi := by
      rw [← mul_assoc G' (Lₘ x) Y, show G' * Lₘ x = τm * G from hInvₘ, mul_assoc τm G Y]

private theorem actual_radial_gauge {ν : ℕ}
    (R : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (L : DeckGroup ν → E4 → SU2) (τ : DeckGroup ν → SU2)
    (A : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V) (density : E4 → ℝ)
    (hA : ∀ k, ContDiff ℝ ∞ (A k))
    (hL : ∀ d, ContDiff ℝ ∞ (fun x => (L d x : Matrix2)))
    (hRow : ∀ d k y, derivativeRow (fun x => (L d x : Matrix2)) k y =
      overlapRelativeRow (fun x => (L d x : Matrix2))
        (fun k y => ∑ l : Fin 4, (R d (e4Basis k)) l • A l (R d y)) A k y)
    (hF : ∀ x k l, matrixRead (F x k l) =
      nativeMatrixCurvature (fun k x => matrixRead (A k x))
        (fun j k => derivativeRow (fun x => matrixRead (A k x)) j) k l x)
    (hASD : ∀ x (q : Fin 6), F x (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q) +
      F x (ASDGeometry.pairFirst (ASDGeometry.complementaryPair q)) (ASDGeometry.pairSecond (ASDGeometry.complementaryPair q)) = 0)
    (hDensity : ∀ x, coordinateTwoSquare (F x) = density x)
    (U : E4 → SU2) (hU : ContDiff ℝ ∞ (fun x => (U x : Matrix2)))
    (hEqu : ∀ d x, L d x * U x = U (R d x) * τ d) :
    ∃ Arad : Fin 4 → E4 → V,
      let radRead := fun k x => matrixRead (Arad k x)
      let Frad := fun x k l => actualAd (U x)⁻¹ (F x k l)
      (∀ k, ContDiff ℝ ∞ (Arad k)) ∧
      (∀ k x, radRead k x = (((U x)⁻¹ : SU2) : Matrix2) *
        (matrixRead (A k x) * (U x : Matrix2) +
          derivativeRow (fun z => (U z : Matrix2)) k x)) ∧
      (∀ d k x, (∑ l : Fin 4, (R d (e4Basis k)) l • Arad l (R d x)) =
        actualAd (τ d) (Arad k x)) ∧
      (∀ x, (∀ k l, matrixRead (Frad x k l) =
          nativeMatrixCurvature radRead (fun j k => derivativeRow (radRead k) j) k l x ∧
        Frad x k l = -Frad x l k) ∧
        (∀ q : Fin 6, Frad x (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q) +
          Frad x (ASDGeometry.pairFirst (ASDGeometry.complementaryPair q)) (ASDGeometry.pairSecond (ASDGeometry.complementaryPair q)) = 0) ∧
        coordinateTwoSquare (Frad x) = density x) := by
  obtain ⟨C⟩ := the_actual_native_adjoint_matrix_read_has_its_same_linear_lift
  obtain ⟨hInj, _, _, _, hAd⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  let H := coordinateForm (fun k x => C.read (A k x))
  let G : E4 → SU2 := fun x => (U x)⁻¹
  let B := gaugeTransformForm H G
  have hHs : ContDiff ℝ ∞ H := contDiff_coordinateForm _ fun k => C.read.contDiff.fun_comp (hA k)
  have hGs : ContDiff ℝ ∞ (fun x => (G x : Matrix2)) := su2Inverse_contDiff U hU
  have hBs : ContDiff ℝ ∞ B := gaugeTransformForm_contDiff H G hHs hGs
  have hH (k : Fin 4) (x : E4) : matrixRead (A k x) = H x (e4Basis k) := by
    rw [coordinateForm_basis, C.read_exact]
  have hB (x w : E4) : B x w ∈ su2 := by
    apply gaugeTransformForm_mem_su2 _ G x w _ (hGs.differentiable (by simp) x)
    rw [coordinateForm_apply]
    exact su2.toSubmodule.sum_mem fun j _ => su2.toSubmodule.smul_mem _ (C.read_mem _)
  let Arad := fun k x => C.lift (B x (e4Basis k))
  let radRead := fun k x => matrixRead (Arad k x)
  let Frad := fun x k l => actualAd (U x)⁻¹ (F x k l)
  have hAr (k : Fin 4) (x : E4) : radRead k x = B x (e4Basis k) :=
    (C.read_exact _).symm.trans (C.read_lift_on_su2 _ (hB _ _))
  have contAr (k : Fin 4) : ContDiff ℝ ∞ (Arad k) :=
    C.lift.contDiff.fun_comp (hBs.clm_apply contDiff_const)
  refine ⟨Arad, contAr, ?_, ?_, ?_⟩
  · intro k x
    change radRead k x = _
    rw [hAr, radial_gauge_matrix_value H U hU, ← hH, derivativeRow, e4_basis_eq]
  · intro d k x
    apply hInj
    have hSum : matrixRead (∑ l : Fin 4, (R d (e4Basis k)) l • Arad l (R d x)) =
        B (R d x) (R d (e4Basis k)) := by
      have hexp := congrArg (B (R d x)) (e4_expand (R d (e4Basis k)))
      rw [map_sum] at hexp
      rw [← C.read_exact, map_sum, ← hexp]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_smul, map_smul, C.read_exact]
      change _ • radRead l (R d x) = _
      rw [hAr]
    rw [hSum, hAd]
    change _ = (τ d : Matrix2) * radRead k x * ((↑((τ d)⁻¹)) : Matrix2)
    rw [hAr]
    exact radial_gauge_equivariant_form C (R d) (L d) U (τ d) A
      (hL d) hU (hRow d) (hEqu d) x (e4Basis k)
  · intro x
    have hFC (k l : Fin 4) : matrixRead (Frad x k l) =
          nativeMatrixCurvature radRead (fun j k => derivativeRow (radRead k) j) k l x := by
      change matrixRead (actualAd (U x)⁻¹ (F x k l)) = _
      rw [hAd, hF, native_curvature_eq_form H hHs _ hH, native_curvature_eq_form B hBs _ hAr]
      exact (matrixFormCurvature_gaugeTransform H G hHs hGs x (e4Basis k) (e4Basis l)).symm
    exact ⟨fun k l => ⟨hFC k l, hInj (by
        rw [show matrixRead (-Frad x l k) = -matrixRead (Frad x l k) by
          rw [← C.read_exact, map_neg, C.read_exact],
          hFC, hFC]
        exact gauge_invariant_curvature_skew radRead k l x)⟩,
      fun q => by dsimp [Frad]; rw [← map_add, hASD, map_zero],
      by simpa only [Frad, coordinateTwoSquare, LinearIsometryEquiv.norm_map] using hDensity x⟩

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

end


noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf NativeCoulombStageBounds stageEnergy)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)

open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)

open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet onAmbient)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (IsActualOverlapCompactExhaustion)

open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit OverlapWindowLimitOf)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (ExhaustedOverlapRowsOf)

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitOrderedJet)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open ASDGeometry (pairFirst pairSecond complementaryPair)

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (actualFiniteDeckLift)

def ExpectedActualObservedCountableAtlasGivesItsSameConstantAxisLift : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (ν ell : ℕ) [NeZero ν] (K₀ O U : Set E4) (θ : E4 → ℝ) (g₀ : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (M E₀ : ℝ),
    let raw := fun n => nativeObservedEnergyDensity g₀ (A n) (J n)
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g₀ (A n) (J n)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
    let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
    let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (raw n x))
    let cutoffMeasure := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
    IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    Measurable g₀ →
    (∀ i j, ContinuousOn (fun x => g₀ x i j) K₀ ∧ ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
    (∀ x ∈ K₀, (g₀ x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, raw n x) ≤ E₀) →
    0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
      eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
    ∃ (XAtlas : Submodule ℝ (Jet 2)) (trAtlas : BoundaryTrace 2 XAtlas)
      (εAtlas δAtlas EAtlas QAtlas C₃Atlas C₆Atlas C_secAtlas : ℝ),
      actualTraceGraph XAtlas trAtlas ∧ IsClosed (XAtlas : Set (Jet 2)) ∧ CompleteSpace XAtlas ∧
      0 < εAtlas ∧ 0 < δAtlas ∧ 0 < EAtlas ∧ 0 ≤ QAtlas ∧ 0 < C₃Atlas ∧ 0 < C₆Atlas ∧ 0 < C_secAtlas ∧
    ∀ (x₀ : E4) (a₀ budget : ℝ) (z₀ : ℕ → E4) (r₀ : ℕ → ℝ),
      let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
      x₀ ∈ U → g₀ x₀ = 1 → 0 < a₀ → 0 < budget →
      (∀ (k : ℤ) x, x ∈ U → centered k x ∈ U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (centered k x))) →
      Tendsto z₀ atTop (𝓝 x₀) → Tendsto r₀ atTop (𝓝 0) →
      (∃ᶠ n in atTop, ENNReal.ofReal a₀ ≤ observed n (Metric.closedBall (z₀ n) (r₀ n))) →
    (∀ n, EqOn (e n) (raw n) U) ∧
    ∃ (s₀ : ℕ → ℕ) (mass : Measure E4) (N : ℕ)
      (cover : Finset E4) (α R : ℝ) (y : ℕ → E4) (ρ : ℕ → ℝ),
      let baseIndex := fun n => s₀ (n + N)
      let baseMap := fun n (x : E4) => y n + ρ n • x
      let baseEnergy := fun n x => (ρ n)^4 * e (baseIndex n) (baseMap n x)
      let window := Metric.closedBall (0 : E4) 8
      StrictMono s₀ ∧ IsFiniteMeasure mass ∧
      mass K₀ᶜ = 0 ∧ mass Set.univ ≤ ENNReal.ofReal E₀ ∧ ENNReal.ofReal a₀ ≤ mass {x₀} ∧
      (∀ φ : E4 →ᵇ ℝ, Tendsto (fun n => ∫ x, φ x ∂(cutoffMeasure (s₀ n)))
        atTop (𝓝 (∫ x, φ x ∂mass))) ∧
      0 < α ∧ α < εAtlas^2 ∧ α < (mass {x₀}).toReal ∧ 0 < R ∧ (cover.card : ℝ) * α < budget ∧
      (cover : Set E4) ⊆ window ∧ (∀ x ∈ window, ∃ z ∈ cover, x ∈ Metric.ball z 1) ∧
      Tendsto y atTop (𝓝 x₀) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, y n ∈ Metric.closedBall x₀ R ∧ 0 < ρ n ∧ ρ n ≤ R ∧
        Metric.closedBall (y n) (ρ n) ⊆ U ∧
        (∫ x in Metric.closedBall (y n) (ρ n), e (baseIndex n) x) = α ∧
        ∀ w ∈ Metric.closedBall x₀ R, ∀ h ≤ ρ n,
          cutoffMeasure (baseIndex n) (Metric.closedBall w h) ≤ ENNReal.ofReal α) ∧
      (∀ n, Integrable (baseEnergy n) (volume : Measure E4)) ∧
      (∀ n (Q : Set E4), MeasurableSet Q →
        (∫ x in Q, baseEnergy n x) = (∫ x in baseMap n '' Q, e (baseIndex n) x)) ∧
      (∀ᶠ n in atTop, ∀ x ∈ window, baseMap n x ∈ Metric.closedBall x₀ R) ∧
      (∀ᶠ n in atTop, ∀ z ∈ window, ∀ h : ℝ, h ≤ 1 →
        (∫ x in Metric.closedBall z h, baseEnergy n x) ≤ α) ∧
      (∀ᶠ n in atTop, (∫ x in window, baseEnergy n x) ≤ (cover.card : ℝ) * α) ∧
      (∀ (Cpt : Set E4) (radius : E4 → ℝ), IsCompact Cpt →
        (∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1 / 8) →
        let base := baseMap
        let l := fun n c => ρ n * radius c
        let ψ := fun n c (x : E4) => base n c + l n c • x
        let eChart := fun n c x => (l n c)^4 * e (baseIndex n) (ψ n c x)
        let plateauCoord := Metric.closedBall (0 : E4) 1
        let core := Metric.closedBall (0 : E4) (1 / 8)
        let chart := fun c (x : E4) => c + radius c • x
        let small := fun c => core ∩ chart c ⁻¹' plateauCoord
        ∃ (centers : Finset E4) (N : ℕ) (fAtlas : ℕ → E4 → E4 → ℝ)
          (sAtlas : (↑centers : Set E4) → ℕ → NativeCoulombStage XAtlas),
          let tail := fun n : ℕ => n + N
          (centers : Set E4) ⊆ Cpt ∧
          Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
          StrictMono tail ∧ (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
        (∀ c (hc : c ∈ centers),
          ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
            (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
            (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
            (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
            (Ain a : ℕ → Fin 4 → XAtlas) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
            let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
            let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
            let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
            (∀ n, sAtlas ⟨c, hc⟩ n =
              { a := a n
                a₄ := a₄ n
                aGauge := aGauge n
                rawCurvature := fun i j x => F n i j x
                ξ := fun x p => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p
                q := q n
                G := G n
                gm := gm n
                d := d n
                normal := normal n
                scale := l (tail n) c
                Γ := Γ n
                e := eChart (tail n) c }) ∧
            (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
            (∀ n k x, ψ (tail n) c (integerDeck localOrder k x) =
              x₀ + integerDeck localOrder k (ψ (tail n) c x - x₀)) ∧
            (∀ n, 0 < l (tail n) c ∧ l (tail n) c ≤ 1 ∧ ψ (tail n) c '' ClosedBall ⊆ U) ∧
            (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
            (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) c x) ∧
              q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
            (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
            (∀ n, Measurable (gm n)) ∧
            (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
            (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
            (∀ n x j i k, x ∈ Metric.closedBall (0 : E4) (3 / 16) →
              Γ n x j i k = OriginalMovedRescalingCombinesItsActualMetricAndForcing.nativeChristoffel (q n) x j i k) ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ‖gm n x - 1‖ ≤ εAtlas') ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ εAtlas') ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ∀ i j k, ‖Γ n x j i k‖ ≤ εAtlas') ∧
            (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
              l (tail n) c • A (baseIndex (tail n)) i (ψ (tail n) c x)) ∧
            (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
              (l (tail n) c)^2 • J (baseIndex (tail n)) j i (ψ (tail n) c x)) ∧
            (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x =>
              (l (tail n) c)^2 • F₀ (baseIndex (tail n)) (ψ (tail n) c x) i j) ∧
            (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
              ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
            (∀ n (k : ℤ), (fun x => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
              fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
            (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
              (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
                matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
            (∀ n, ‖a₄ n‖ ≤ δAtlas ∧ traceNormal trAtlas (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
              metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
              SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) EAtlas 8 QAtlas C₃Atlas C₆Atlas C_secAtlas M) ∧
            (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
            (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
            (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p)
              ⊤ (physicalVolume Ball (d n)) ∧
              eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p)
                ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
            (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
              let ξ := (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p
              ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
                positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ) ∧
            (∀ n, f n =ᵐ[μ] eChart (tail n) c) ∧
            (∀ n, Integrable (eChart (tail n) c) (volume : Measure E4) ∧
              (∫ x in Ball, eChart (tail n) c x) < εAtlas^2) ∧
            (∀ n, (∫ x in Metric.closedBall (0 : E4) (1 / 8), f n x) =
              (∫ x in Metric.closedBall (0 : E4) (1 / 8), eChart (tail n) c x)) ∧
            (∀ n (B : Set E4), MeasurableSet B →
              (∫ x in B, eChart (tail n) c x) =
                (∫ x in ψ (tail n) c '' B, e (baseIndex (tail n)) x)) ∧
            (∀ n x, fAtlas n c x = f n x)) ∧
        (plateauCoord ⊆ Cpt →
          ∃ (c : E4) (t : ℕ → ℕ) (β : ℝ) (hc : c ∈ centers),
            StrictMono t ∧
            0 < α / (centers.card : ℝ) ∧ α / (centers.card : ℝ) ≤ β ∧ β ≤ α ∧
            MeasurableSet (small c) ∧ small c ⊆ Ball ∧
            (∀ n, ψ (tail (t n)) c '' small c =
              Metric.closedBall (y (tail (t n))) (ρ (tail (t n))) ∩
                Metric.closedBall (base (tail (t n)) c) (ρ (tail (t n)) * radius c / 8)) ∧
            (∀ n, (∫ x in small c, fAtlas (t n) c x) =
              (∫ x in ψ (tail (t n)) c '' small c, e (baseIndex (tail (t n))) x)) ∧
            (∀ n, α / (centers.card : ℝ) ≤ (∫ x in small c, fAtlas (t n) c x)) ∧
            (∀ n, (∫ x in core, fAtlas (t n) c x) =
              (∫ x in ψ (tail (t n)) c '' core, e (baseIndex (tail (t n))) x)) ∧
            Tendsto (fun n => ∫ x in core, fAtlas (t n) c x) atTop (𝓝 β) ∧
            ∃ (r : ℕ → ℕ)
              (L : (↑centers : Set E4) → NativeCoulombLimit (Metric.closedBall (0 : E4) (3 / 16)) m),
              StrictMono r ∧
              (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) core basisColor
                (sAtlas i ∘ t ∘ r) (L i)) ∧
              (∀ i n x, stageEnergy (sAtlas i n) x = fAtlas n i.val x) ∧
              (∫ x in core, coordinateTwoSquare (actualCommonLimitCurvature basisColor (L ⟨c, hc⟩) x)) =
                β ∧
              ¬ (∀ᵐ x ∂((volume : Measure E4).restrict core), ∀ i j,
                actualCommonLimitCurvature basisColor (L ⟨c, hc⟩) x i j = 0))) ∧
       (∀ (r : ℝ), 0 < r → r ≤ 1 / 8 →
          let I := ℕ × DeckGroup ν
          let K := Metric.closedBall (0 : E4) (3 / 16)
          let P := Metric.closedBall (0 : E4) (1 / 8)
          ∃ (Odeck : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (z : I → E4)
            (N localOrder : I → ℕ) (_ : ∀ i, NeZero (localOrder i))
            (s : I → ℕ → NativeCoulombStage XAtlas) (v : I → ℕ → GaugeSecondJet)
            (Ain : I → ℕ → Fin 4 → XAtlas) (f : I → ℕ → E4 → ℝ),
            (∀ (k : ℤ) x, Odeck (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
            (∀ x : E4, Odeck 1 x = x) ∧
            (∀ γ δ x, Odeck (γ * δ) x = Odeck γ (Odeck δ x)) ∧
            (∀ n γ δ, z (n, γ * δ) = Odeck γ (z (n, δ))) ∧
            (∀ x : E4, ∃ i : I, x ∈ Metric.ball (z i) (r / 8)) ∧
            (∀ c : I,
              let l := fun n => ρ n * r
              let ψ := fun n (x : E4) => baseMap n (z c) + l n • x
              let eChart := fun n x => (l n)^4 * e (baseIndex n) (ψ n x)
              let fixed := ∀ n (k : ℤ), integerDeck ν k (baseMap n (z c) - x₀) = baseMap n (z c) - x₀
              let tail := fun n : ℕ => n + N c
              NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
                C_secAtlas δAtlas M (s c) ∧
              (fixed → localOrder c = ν) ∧ (¬ fixed → localOrder c = 1) ∧
              (∀ n, (s c n).scale = l (tail n) ∧ (s c n).e = eChart (tail n) ∧
                0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ (tail n) '' ClosedBall ⊆ U) ∧
              (∀ n x, x ∈ ClosedBall → (s c n).q x = g₀ (ψ (tail n) x)) ∧
              (∀ n k x, ψ (tail n) (integerDeck (localOrder c) k x) =
                x₀ + integerDeck (localOrder c) k (ψ (tail n) x - x₀)) ∧
              (∀ n i, (fun x => (Ain c n i).val.1 x) =ᵐ[μ] fun x =>
                l (tail n) • A (baseIndex (tail n)) i (ψ (tail n) x)) ∧
              (∀ n j i, (fun x => (Ain c n i).val.2 j x) =ᵐ[μ] fun x =>
                (l (tail n))^2 • J (baseIndex (tail n)) j i (ψ (tail n) x)) ∧
              (∀ n i j, (s c n).rawCurvature i j =ᵐ[μ] fun x =>
                (l (tail n))^2 • F₀ (baseIndex (tail n)) (ψ (tail n) x) i j) ∧
              (∀ n, weakMatrixSecond (v c n) ∧
                ((fun x : E4 => (v c n).1 x) =ᵐ[μ] fun x => ((s c n).aGauge x : Matrix2))) ∧
              (∀ n k, (fun x : E4 => (s c n).aGauge (integerDeck (localOrder c) k x)) =ᵐ[μ]
                fun x => integerLift (localOrder c) ell k * (s c n).aGauge x * (integerLift (localOrder c) ell k)⁻¹) ∧
              (∀ n, ∀ᵐ x ∂μ, ∀ i, (v c n).2.1 i x =
                ((s c n).aGauge x : Matrix2) * matrixRead ((Ain c n i).val.1 x) -
                  matrixRead (((s c n).a i).val.1 x) * ((s c n).aGauge x : Matrix2)) ∧
              (∀ n x, stageEnergy (s c n) x = f c n x) ∧
              (∀ n, Integrable (eChart (tail n)) (volume : Measure E4) ∧
                (∫ x in Ball, eChart (tail n) x) < εAtlas^2) ∧
              (∀ n, (∫ x in P, f c n x) = (∫ x in P, eChart (tail n) x)) ∧
              (∀ n (B : Set E4), MeasurableSet B →
                (∫ x in B, eChart (tail n) x) = (∫ x in ψ (tail n) '' B, e (baseIndex (tail n)) x))) ∧
            ∃ (centers : Finset E4) (offset : ℕ) (fAtlas : ℕ → E4 → E4 → ℝ)
              (sAtlas : (↑centers : Set E4) → ℕ → NativeCoulombStage XAtlas)
              (c₀ : E4) (hc₀ : c₀ ∈ centers) (t₀ r₀ : ℕ → ℕ) (β : ℝ)
              (L₀ : (↑centers : Set E4) → NativeCoulombLimit K m)
              (v₀ : ℕ → GaugeSecondJet) (Ain₀ : ℕ → Fin 4 → XAtlas)
              (localOrder₀ : ℕ) (_ : NeZero localOrder₀),
              let i₀ : (↑centers : Set E4) := ⟨c₀, hc₀⟩
              let tail := fun n : ℕ => n + offset
              let l := fun n => ρ n * r
              let ψ₀ := fun n (x : E4) => baseMap n c₀ + l n • x
              let eChart₀ := fun n x => (l n)^4 * e (baseIndex n) (ψ₀ n x)
              let fixed₀ := ∀ n (k : ℤ), integerDeck ν k (baseMap n c₀ - x₀) = baseMap n c₀ - x₀
              let startAll := fun i : Option I => i.elim offset N
              let stageAll := fun i : Option I => i.elim (sAtlas i₀) s
              let centerAll := fun i : Option I => i.elim c₀ z
              let t := fun n => t₀ (r₀ n) + offset
              (centers : Set E4) ⊆ Metric.closedBall (0 : E4) 1 ∧
              StrictMono t₀ ∧ StrictMono r₀ ∧
              0 < α / (centers.card : ℝ) ∧ α / (centers.card : ℝ) ≤ β ∧ β ≤ α ∧
              (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P
                basisColor (sAtlas i ∘ t₀ ∘ r₀) (L₀ i)) ∧
              (∀ i n x, stageEnergy (sAtlas i n) x = fAtlas n i.val x) ∧
              (∀ i, NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
                C_secAtlas δAtlas M (sAtlas i)) ∧
              (∀ n, (sAtlas i₀ n).scale = l (tail n) ∧ (sAtlas i₀ n).e = eChart₀ (tail n) ∧
                0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ₀ (tail n) '' ClosedBall ⊆ U) ∧
              (∀ n x, x ∈ ClosedBall → (sAtlas i₀ n).q x = g₀ (ψ₀ (tail n) x)) ∧
              (fixed₀ → localOrder₀ = ν) ∧ (¬ fixed₀ → localOrder₀ = 1) ∧
              (∀ n k x, ψ₀ (tail n) (integerDeck localOrder₀ k x) =
                x₀ + integerDeck localOrder₀ k (ψ₀ (tail n) x - x₀)) ∧
              (∀ n k, (fun x : E4 => (sAtlas i₀ n).aGauge (integerDeck localOrder₀ k x)) =ᵐ[μ]
                fun x => integerLift localOrder₀ ell k * (sAtlas i₀ n).aGauge x * (integerLift localOrder₀ ell k)⁻¹) ∧
              (∀ n i, (fun x => (Ain₀ n i).val.1 x) =ᵐ[μ] fun x =>
                l (tail n) • A (baseIndex (tail n)) i (ψ₀ (tail n) x)) ∧
              (∀ n j i, (fun x => (Ain₀ n i).val.2 j x) =ᵐ[μ] fun x =>
                (l (tail n))^2 • J (baseIndex (tail n)) j i (ψ₀ (tail n) x)) ∧
              (∀ n i j, (sAtlas i₀ n).rawCurvature i j =ᵐ[μ] fun x =>
                (l (tail n))^2 • F₀ (baseIndex (tail n)) (ψ₀ (tail n) x) i j) ∧
              (∀ n, weakMatrixSecond (v₀ n) ∧
                ((fun x : E4 => (v₀ n).1 x) =ᵐ[μ] fun x => ((sAtlas i₀ n).aGauge x : Matrix2))) ∧
              (∀ n, ∀ᵐ x ∂μ, ∀ i, (v₀ n).2.1 i x =
                ((sAtlas i₀ n).aGauge x : Matrix2) * matrixRead ((Ain₀ n i).val.1 x) -
                  matrixRead (((sAtlas i₀ n).a i).val.1 x) * ((sAtlas i₀ n).aGauge x : Matrix2)) ∧
              (∀ n B, MeasurableSet B →
                (∫ x in B, eChart₀ (tail n) x) = ∫ x in ψ₀ (tail n) '' B, e (baseIndex (tail n)) x) ∧
              (∀ x : E4, ∃ i : Option I, x ∈ Metric.ball (centerAll i) (r / 8)) ∧
              ∃ (r₁ : ℕ → ℕ) (start : Option I → ℕ) (L : Option I → NativeCoulombLimit K m),
                StrictMono r₁ ∧ start none = 0 ∧
                L none = ⟨(L₀ i₀).reps ∘ r₁, (L₀ i₀).value, (L₀ i₀).jet⟩ ∧
                (∀ i n, startAll i ≤ t (r₁ (start i + n))) ∧
                (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P basisColor
                  (fun n => stageAll i (t (r₁ (start i + n)) - startAll i)) (L i)) ∧
                NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P basisColor
                  (sAtlas i₀ ∘ t₀ ∘ r₀ ∘ r₁) (L none) ∧
                (∫ x in P, coordinateTwoSquare (actualCommonLimitCurvature basisColor (L none) x)) = β ∧
                ¬ (∀ᵐ x ∂((volume : Measure E4).restrict P), ∀ i j,
                  actualCommonLimitCurvature basisColor (L none) x i j = 0) ∧
                let g := t ∘ r₁
                let T := fun i j (x : E4) => r⁻¹ • (centerAll i - centerAll j) + x
                let Uloc := Metric.ball (0 : E4) (1 / 8)
                let W := fun ij : Option I × Option I => Uloc ∩ T ij.1 ij.2 ⁻¹' Uloc
                let stored := fun i n => stageAll i (g n - startAll i)
                let u := fun i n => (stored i n).aGauge
                let a := fun i n k (x : E4) => ((stored i n).a k).val.1 x
                let J := fun i n l k (x : E4) => ((stored i n).a k).val.2 l x
                let h := fun (ij : Option I × Option I) n =>
                  overlapGaugeValue (u ij.1 n) (u ij.2 n ∘ T ij.1 ij.2)
                let b := fun i j n k x => a j n k (T i j x)
                let jb := fun i j n l k x => J j n l k (T i j x)
                let H₁ := fun (ij : Option I × Option I) n =>
                  overlapRelativeRow (h ij n) (a ij.1 n) (b ij.1 ij.2 n)
                let H₂ := fun (ij : Option I × Option I) n =>
                  overlapRelativeSecondRow (h ij n) (a ij.1 n) (b ij.1 ij.2 n) (J ij.1 n) (jb ij.1 ij.2 n)
                let ψ := fun n i (x : E4) => baseMap n (centerAll i) + (ρ n * r) • x
                (∀ i j, IsOpen (W (i,j)) ∧ T i j '' W (i,j) = W (j,i)) ∧
                (∀ n i j x, ψ n j (T i j x) = ψ n i x) ∧
                (∀ i j k x, T j k (T i j x) = T i k x) ∧
                (∀ ij n x, h ij n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                (∀ i n x, h (i,i) n x = 1) ∧
                (∀ i j k n x, h (i,j) n x * h (j,k) n (T i j x) = h (i,k) n x) ∧
                ∃ (Kex : (Option I × Option I) → ℕ → Set E4)
                  (C : (Option I × Option I) → ℝ),
                  (∀ ij, IsActualOverlapCompactExhaustion (W ij) (Kex ij) ∧ 0 ≤ C ij) ∧
                  (∀ ij, ∀ᶠ n in atTop,
                    let ν := (volume : Measure E4).restrict (W ij)
                    MatrixOverlapJet (W ij) (h ij n) (H₁ ij n) (H₂ ij n) ∧
                    (eLpNorm (h ij n) 6 ν).toReal ≤ C ij ∧
                    (∀ k, (eLpNorm (H₁ ij n k) 6 ν).toReal ≤ C ij) ∧
                    ∀ l k, (eLpNorm (H₂ ij n l k) 6 ν).toReal ≤ C ij) ∧
                  ∃ (r₂ : ℕ → ℕ) (startH : (Option I × Option I) → ℕ)
                    (Lh : ∀ ij n, OverlapWindowLimit (Kex ij n))
                    (H : (Option I × Option I) → E4 → Matrix2)
                    (DH : (Option I × Option I) → Fin 4 → E4 → Matrix2),
                    let Lr (i : Option I) : NativeCoulombLimit K m :=
                      ⟨(L i).reps ∘ (fun n => r₂ (start i + n) - start i), (L i).value, (L i).jet⟩
                    let aLim := fun i => nativeLimitValue basisColor (L i)
                    let bLim := fun i j k x => aLim j k (T i j x)
                    StrictMono r₂ ∧
                    (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P basisColor
                      (fun n => stored i (r₂ (start i + n))) (Lr i)) ∧
                    ExhaustedOverlapRowsOf W Kex
                      (fun ij n => h ij (r₂ (startH ij + n)))
                      (fun ij n => H₁ ij (r₂ (startH ij + n))) Lh H DH ∧
                    (∀ ij x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                    (∀ i x, x ∈ W (i,i) → H (i,i) x = 1) ∧
                    (∀ i j k x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
                      H (i,j) x * H (j,k) (T i j x) = H (i,k) x) ∧
                    (∀ i k, ContDiffOn ℝ ∞ (aLim i k) (Metric.ball (0 : E4) (3 / 16))) ∧
                    (∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (W (i,j)) ∧
                      (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (W (i,j))) ∧
                      ∀ k x, x ∈ W (i,j) →
                        derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
                        derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j)) (aLim i) (bLim i j) k x) ∧
                    (∫ x in P, coordinateTwoSquare (actualCommonLimitCurvature basisColor (Lr none) x)) = β ∧
                    ¬ (∀ᵐ x ∂((volume : Measure E4).restrict P), ∀ i j,
                      actualCommonLimitCurvature basisColor (Lr none) x i j = 0) ∧
                    (let ι := Option I
                      let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
                      let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
                      let I := 𝓘(ℝ, E)
                      let s := fun (_ : ι) => r
                      let f := fun (i : ι) (x : E4) => centerAll i + s i • x
                      let p := fun (i : ι) (y : E4) => (s i)⁻¹ • (y - centerAll i)
                      let Uphys := fun i => f i '' Uloc
                      let h := fun (i j : ι) x => H (i, j) (p i x)
                      let C := aLim
                      let B := fun i k y => (s i)⁻¹ • C i k (p i y)
                      let coeff := fun i (a b : Fin 2) (y v : E4) =>
                        ∑ k : Fin 4, v k • (matrixRead (B i k y)) a b
                      (∀ i y, y ∈ Uphys i → ∀ k l : Fin 4,
                        KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
                          (fun k y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y))
                          (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y)) j) k l y =
                        (s i)⁻¹ ^ 2 • KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
                          (fun k x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x))
                          (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x)) j) k l (p i y)) ∧
                      (let μP := (volume : Measure E4).restrict P
                       let μW := (volume : Measure E4).restrict Uloc
                       let O := Metric.ball (0 : E4) (3 / 16)
                       let Jcl := fun i d k => derivativeRow (C i k) d
                       let Jweak := fun i => nativeLimitOrderedJet basisColor (Lr i)
                       let Fweak := fun i => actualCommonLimitCurvature basisColor (Lr i)
                       let Fcl := fun i x => curvatureRow (fun k => C i k x) (fun d k => Jcl i d k x)
                       let Bq := fun i k x => matrixRead (C i k x)
                       let Bp := fun i k y => matrixRead (B i k y)
                       let Fq := fun i => nativeMatrixCurvature (Bq i)
                         (fun d k => derivativeRow (Bq i k) d)
                       let Fp := fun i => nativeMatrixCurvature (Bp i)
                         (fun d k => derivativeRow (Bp i k) d)
                       μW = μP ∧
                       (∀ i,
                         (∀ᵐ x ∂μP, ∀ d k, Jcl i d k x = Jweak i d k x) ∧
                         (∀ᵐ x ∂μP, ∀ k l, Fcl i x k l = Fweak i x k l) ∧
                         (∀ x ∈ O, ∀ k l, Fq i k l x = matrixRead (Fcl i x k l)) ∧
                         (∀ k l, ContDiffOn ℝ ∞ (Fq i k l) O ∧
                           MemLp (fun x => Fcl i x k l) 2 μP) ∧
                         (∀ x ∈ Uloc, ∀ q,
                           Fq i (pairFirst q) (pairSecond q) x +
                             Fq i (pairFirst (complementaryPair q))
                               (pairSecond (complementaryPair q)) x = 0) ∧
                         (∀ k l, Tendsto (fun n =>
                           eLpNorm (fun x => stageCurvature (stored i (r₂ (start i + n))) x k l -
                             Fcl i x k l) 2 μP) atTop (𝓝 0)) ∧
                         (∫ x in Uloc, coordinateTwoSquare (Fcl i x)) =
                           (∫ x in P, coordinateTwoSquare (Fweak i x))) ∧
                       (∀ i y, y ∈ Uphys i → ∀ q,
                           Fp i (pairFirst q) (pairSecond q) y +
                             Fp i (pairFirst (complementaryPair q))
                               (pairSecond (complementaryPair q)) y = 0) ∧
                       (∫ x in Uloc, coordinateTwoSquare (Fcl none x)) = β ∧
                       (∃ y ∈ Uphys none, ∃ k l, Fp none k l y ≠ 0)) ∧
                      ∃ indexAt : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ι, (∀ x, x ∈ Uphys (indexAt x)) ∧
                      (let Jcl := fun i d k => derivativeRow (C i k) d
                       let Fcl := fun i x => curvatureRow (fun k => C i k x) (fun d k => Jcl i d k x)
                       let Fv := fun i y k l => (s i)⁻¹ ^ 2 • Fcl i (p i y) k l
                       let Bp := fun i k y => matrixRead (B i k y)
                       let Fp := fun i => nativeMatrixCurvature (Bp i)
                         (fun d k => derivativeRow (Bp i k) d)
                       let fEnergy := fun y => coordinateTwoSquare (Fv (indexAt y) y)
                       (∀ i, IsOpen (Uphys i)) ∧
                       (∀ i y, y ∈ Uphys i →
                         (∀ k l, matrixRead (Fv i y k l) = Fp i k l y ∧ Fv i y k l = -Fv i y l k) ∧
                         ∀ q, Fv i y (pairFirst q) (pairSecond q) +
                           Fv i y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                       (∀ i j y, y ∈ Uphys i → y ∈ Uphys j → ∀ k l,
                         matrixRead (Fv i y k l) = h i j y * matrixRead (Fv j y k l) * (h i j y)ᴴ) ∧
                       (∀ i y, y ∈ Uphys i → fEnergy y = coordinateTwoSquare (Fv i y)) ∧
                       Continuous fEnergy ∧ (∀ y, 0 ≤ fEnergy y) ∧
                       (∀ i, (fun x => coordinateTwoSquare (actualCommonLimitCurvature basisColor (Lr i) x))
                         =ᵐ[(volume : Measure E4).restrict P] fun x => (s i)^4 * fEnergy (f i x)) ∧
                       (∀ i (Q : Set E4), MeasurableSet Q → Q ⊆ P →
                         (∫ y in f i '' Q, fEnergy y) = (∫ x in Q, coordinateTwoSquare (Fcl i x))) ∧
                       (∫ y in Uphys none, fEnergy y) = β ∧
                       (let q := fun n => baseEnergy (g (r₂ n))
                        (∀ n, Integrable (q n) (volume : Measure E4) ∧
                          (∀ x, 0 ≤ q n x) ∧ (∫ x, q n x ∂(volume : Measure E4)) ≤ E₀) ∧
                        (∀ i n, startAll i ≤ g (r₂ (start i + n)) ∧
                          ∀ x, (stored i (r₂ (start i + n))).e x =
                            (s i)^4 * q (start i + n) (f i x)) ∧
                        (∀ i (Q : Set E4), MeasurableSet Q → Q ⊆ f i '' P →
                          Tendsto (fun n => ∫ y in Q, ‖q n y - fEnergy y‖ ∂(volume : Measure E4))
                            atTop (𝓝 0)) ∧
                        (∀ (Q : Set E4), IsCompact Q →
                          Tendsto (fun n => ∫ y in Q, ‖q n y - fEnergy y‖ ∂(volume : Measure E4))
                            atTop (𝓝 0)) ∧
                        Integrable fEnergy (volume : Measure E4) ∧
                        0 < β ∧ β ≤ (∫ y, fEnergy y ∂(volume : Measure E4)) ∧
                        (∫ y, fEnergy y ∂(volume : Measure E4)) ≤ E₀ ∧
                        (∀ n, (∫ x in Metric.closedBall (0 : E4) 1, q n x) = α) ∧
                        (∫ x in Metric.closedBall (0 : E4) 1, fEnergy x) = α ∧
                        (∀ (S : Set E4), IsCompact S →
                          (∀ᶠ n in atTop, ∀ z ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
                            (∫ x in Metric.closedBall z a, q n x) ≤ α) ∧
                          (∀ z ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
                            (∫ x in Metric.closedBall z a, fEnergy x) ≤ α)) ∧
                        0 < α ∧ α ≤ (∫ y, fEnergy y ∂(volume : Measure E4)) ∧
                        ∃ (Gu : ι → E4 → SU2) (Av : Fin 4 → E4 → V),
                         let Am := fun k x => matrixRead (Av k x)
                         let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
                         let Fglobal := fun y k l => actualAd ((Gu (indexAt y) y)⁻¹) (Fv (indexAt y) y k l)
                         Gu (indexAt 0) 0 = 1 ∧
                         (∀ i, ContDiffOn ℝ ∞ (fun x => (Gu i x : Matrix2)) (Uphys i)) ∧
                         (∀ i j x, x ∈ Uphys i → x ∈ Uphys j →
                           (Gu i x : Matrix2) = h i j x * (Gu j x : Matrix2)) ∧
                         (∀ k, ContDiff ℝ ∞ (Av k)) ∧
                         (∀ i y, y ∈ Uphys i → ∀ k,
                           Am k y = (((Gu i y)⁻¹ : SU2) : Matrix2) *
                             (Bp i k y * (Gu i y : Matrix2) +
                               derivativeRow (fun z => (Gu i z : Matrix2)) k y)) ∧
                         (∀ i y, y ∈ Uphys i → ∀ k l,
                           Fglobal y k l = actualAd ((Gu i y)⁻¹) (Fv i y k l)) ∧
                         (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧
                           Fglobal y k l = -Fglobal y l k) ∧
                           ∀ p : Fin 6, Fglobal y (pairFirst p) (pairSecond p) +
                           Fglobal y (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0) ∧
                         (∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y) ∧
                         Integrable (fun y => coordinateTwoSquare (Fglobal y)) (volume : Measure E4) ∧
                        (let seq := fun n => g (r₂ n)
                         let yseq := y ∘ seq
                         let rseq := ρ ∘ seq
                         let ψdeck := fun n (x : E4) => yseq n + rseq n • x
                         let zAxis := fun n => x₀ + ASDGeometry.tangentialProjection (yseq n - x₀)
                         let off := fun n => (rseq n)⁻¹ • (yseq n - zAxis n)
                         let normRatio := fun n => ‖ASDGeometry.normalProjection (yseq n - x₀)‖ / rseq n
                         let τdeck := actualFiniteDeckLift ν ell
                         ∃ Odeck : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4,
                           let Ddeck := fun h (x : E4) => x₀ + Odeck h (x - x₀)
                           let Tdeck := fun n h (x : E4) => Odeck h (x + off n) - off n
                           let orbit := fun (R : ℝ) n (h : DeckGroup ν) =>
                             Tdeck n h '' Metric.closedBall (0 : E4) R
                           (∀ k : ℤ, ∀ x : E4, Odeck (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
                           (∀ k : ℤ, τdeck (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) ∧
                           τdeck 1 = 1 ∧ (∀ h j, τdeck (h * j) = τdeck h * τdeck j) ∧
                           (∀ n h x, ψdeck n (Tdeck n h x) = Ddeck h (ψdeck n x)) ∧
                           (∀ n x, Tdeck n 1 x = x) ∧
                           (∀ n h j x, Tdeck n (h * j) x = Tdeck n h (Tdeck n j x)) ∧
                           (∀ n h, Isometry (Tdeck n h) ∧ Function.Surjective (Tdeck n h) ∧
                             MeasurePreserving (Tdeck n h) (volume : Measure E4) (volume : Measure E4)) ∧
                           (∀ h (K : Set E4), IsCompact K → ∀ᶠ n in atTop,
                             (fun x => q n (Tdeck n h x)) =ᵐ[(volume : Measure E4).restrict K] q n) ∧
                           ((∃ (sub : ℕ → ℕ) (b : E4),
                             let Tlim := fun (h : DeckGroup ν) (x : E4) => Odeck h (x + b) - b
                             StrictMono sub ∧ Tendsto (off ∘ sub) atTop (𝓝 b) ∧
                             (∀ x, Tlim 1 x = x) ∧
                             (∀ h j x, Tlim (h * j) x = Tlim h (Tlim j x)) ∧
                             (∀ h, TendstoUniformly (fun n => Tdeck (sub n) h) (Tlim h) atTop) ∧
                             (∀ h, MeasurePreserving (Tlim h) (volume : Measure E4) (volume : Measure E4)) ∧
                             (∀ h x, fEnergy (Tlim h x) = fEnergy x) ∧
                             (∀ h (S : Set E4), MeasurableSet S →
                               (∫ x in Tlim h '' S, fEnergy x) = (∫ x in S, fEnergy x)) ∧
                             (let axisMap := fun n (x : E4) => zAxis (sub n) + rseq (sub n) • x
                              let qAxis := fun n (x : E4) => q (sub n) (x - off (sub n))
                              let fAxis := fun (x : E4) => fEnergy (x - b)
                              (∀ n, ASDGeometry.normalProjection (zAxis n - x₀) = 0) ∧
                              (∀ n, ASDGeometry.tangentialProjection (off n) = 0) ∧
                              ASDGeometry.tangentialProjection b = 0 ∧
                              (∀ n x, axisMap n x = ψdeck (sub n) (x - off (sub n))) ∧
                              (∀ n h x, axisMap n (Odeck h x) = Ddeck h (axisMap n x)) ∧
                              (∀ n x, qAxis n x = (rseq (sub n)) ^ 4 *
                                e (baseIndex (seq (sub n))) (axisMap n x)) ∧
                              (∀ n, Integrable (qAxis n) (volume : Measure E4) ∧
                                (∫ x, qAxis n x ∂(volume : Measure E4)) =
                                  (∫ x, q (sub n) x ∂(volume : Measure E4))) ∧
                              (∀ (S : Set E4), IsCompact S →
                                Tendsto (fun n => ∫ x in S, ‖qAxis n x - fAxis x‖ ∂(volume : Measure E4))
                                  atTop (𝓝 0)) ∧
                              (∀ h (S : Set E4), IsCompact S → ∀ᶠ n in atTop,
                                (fun x => qAxis n (Odeck h x)) =ᵐ[(volume : Measure E4).restrict S] qAxis n) ∧
                              Continuous fAxis ∧ (∀ x, 0 ≤ fAxis x) ∧
                              Integrable fAxis (volume : Measure E4) ∧
                              (∀ h x, fAxis (Odeck h x) = fAxis x) ∧
                              (∀ h (S : Set E4), MeasurableSet S →
                                (∫ x in Odeck h '' S, fAxis x) = (∫ x in S, fAxis x)) ∧
                              (∀ n, (∫ x in Metric.closedBall (off (sub n)) 1, qAxis n x) = α) ∧
                              (∫ x in Metric.closedBall b 1, fAxis x) = α ∧
                              (∫ x, fAxis x ∂(volume : Measure E4)) =
                                (∫ x, fEnergy x ∂(volume : Measure E4))) ∧
                             (let idx := fun n => r₂ (sub n)
                              let move := fun n (d : DeckGroup ν) (i j : ι) (x : E4) =>
                                p j (Tdeck (sub n) d (f i x))
                              let moveLim := fun (d : DeckGroup ν) (i j : ι) (x : E4) =>
                                p j (Tlim d (f i x))
                              let Wlim := fun (d : DeckGroup ν) (i j : ι) =>
                                Uloc ∩ (moveLim d i j) ⁻¹' Uloc
                              let liftStage := fun n (d : DeckGroup ν) (i j : ι) (x : E4) =>
                                u j (idx n) (move n d i j x) * τdeck d * (u i (idx n) x)⁻¹
                              (∀ n d i j x, f j (move n d i j x) = Tdeck (sub n) d (f i x)) ∧
                              (∀ n d i j x, ψ (seq (sub n)) j (move n d i j x) =
                                Ddeck d (ψ (seq (sub n)) i x)) ∧
                              (∀ n i j x, move n 1 i j x = T i j x) ∧
                              (∀ n d d' i j k x, move n d' j k (move n d i j x) =
                                move n (d' * d) i k x) ∧
                              (∀ d i j, TendstoUniformly (fun n => move n d i j) (moveLim d i j) atTop) ∧
                              (∀ d i j, IsOpen (Wlim d i j)) ∧
                              (∀ d i j (S : Set E4), IsCompact S → S ⊆ Wlim d i j →
                                ∀ᶠ n in atTop, MapsTo (move n d i j) S Uloc) ∧
                              (∀ i j : ι, ∀ᶠ n in atTop,
                                startAll i ≤ seq (sub n) ∧ startAll j ≤ seq (sub n)) ∧
                              (∀ n i j x, (liftStage n 1 i j x : Matrix2) =
                                (overlapGaugeValue (u i (idx n)) (u j (idx n) ∘ T i j) x)ᴴ) ∧
                              (∀ n d d' i j k x,
                                liftStage n d' j k (move n d i j x) * liftStage n d i j x =
                                  liftStage n (d' * d) i k x) ∧
                              (let vAll := fun (i : ι) => i.elim v₀ v
                               let w := fun n (i : ι) => vAll i (seq (sub n) - startAll i)
                               let rows := fun (d : DeckGroup ν) (l k : Fin 4) =>
                                 (Odeck d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
                               let input := fun n (i : ι) (k : Fin 4) (x : E4) =>
                                 (rseq (sub n) * r) •
                                   A (baseIndex (seq (sub n))) k (ψ (seq (sub n)) i x)
                               let pulledGauge := fun n d i j x =>
                                 u j (idx n) (move n d i j x) * τdeck d
                               let pulledA := fun n d i j k (x : E4) =>
                                 ∑ l : Fin 4, rows d l k • a j (idx n) l (move n d i j x)
                               let pulledD := fun n d i j k (x : E4) =>
                                 (∑ l : Fin 4, rows d l k • (w n j).2.1 l (move n d i j x)) *
                                   (τdeck d : Matrix2)
                               (∀ n i, weakMatrixSecond (w n i)) ∧
                               (∀ d i j (S : Set E4), IsCompact S → S ⊆ Wlim d i j →
                                 ∀ᶠ n in atTop, ∀ᵐ x ∂((volume : Measure E4).restrict S),
                                   (w n i).1 x = (u i (idx n) x : Matrix2) ∧
                                   (w n j).1 (move n d i j x) = (u j (idx n) (move n d i j x) : Matrix2) ∧
                                   (∀ k, input n i k x =
                                     ∑ l : Fin 4, rows d l k •
                                       actualAd (τdeck d)⁻¹ (input n j l (move n d i j x))) ∧
                                   (∀ k, (w n i).2.1 k x =
                                     (u i (idx n) x : Matrix2) * matrixRead (input n i k x) -
                                     matrixRead (a i (idx n) k x) * (u i (idx n) x : Matrix2)) ∧
                                   (∀ k, pulledD n d i j k x =
                                     (pulledGauge n d i j x : Matrix2) * matrixRead (input n i k x) -
                                     matrixRead (pulledA n d i j k x) * (pulledGauge n d i j x : Matrix2))) ∧
                               (let fibreStage := fun n d i j x => (liftStage n d i j x : Matrix2)
                                let pulledJ := fun n d i j l k (x : E4) =>
                                  ∑ t : Fin 4, ∑ s : Fin 4, (rows d t l * rows d s k) •
                                    J j (idx n) t s (move n d i j x)
                                let D := fun n d i j =>
                                  overlapRelativeRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
                                let Q := fun n d i j =>
                                  overlapRelativeSecondRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
                                    (pulledJ n d i j) (J i (idx n))
                                (∀ d i j, ∃ C : ℝ, 0 ≤ C ∧
                                  ∀ W₀ : Set E4, IsOpen W₀ → IsCompact (closure W₀) →
                                    closure W₀ ⊆ Wlim d i j → ∀ᶠ n in atTop,
                                    let μ₀ := (volume : Measure E4).restrict W₀
                                    MatrixOverlapJet W₀ (fibreStage n d i j) (D n d i j) (Q n d i j) ∧
                                    (eLpNorm (fibreStage n d i j) 6 μ₀).toReal ≤ C ∧
                                    (∀ k, (eLpNorm (D n d i j k) 6 μ₀).toReal ≤ C) ∧
                                    (∀ l k, (eLpNorm (Q n d i j l k) 6 μ₀).toReal ≤ C)) ∧
                                ∃ (rDeck : ℕ → ℕ)
                                  (KDeck : DeckGroup ν → ι → ι → ℕ → Set E4)
                                  (startDeck : DeckGroup ν → ι → ι → ℕ → ℕ)
                                  (LDeck : ∀ d i j k, OverlapWindowLimit (KDeck d i j k))
                                  (liftLim : DeckGroup ν → ι → ι → E4 → Matrix2)
                                  (liftRows : DeckGroup ν → ι → ι → Fin 4 → E4 → Matrix2),
                                  StrictMono rDeck ∧
                                  (∀ d i j, IsActualOverlapCompactExhaustion (Wlim d i j) (KDeck d i j)) ∧
                                  (∀ d i j k,
                                    OverlapWindowLimitOf
                                      (fun n => fibreStage (rDeck (startDeck d i j k + n)) d i j)
                                      (fun n => D (rDeck (startDeck d i j k + n)) d i j) (LDeck d i j k)) ∧
                                  (∀ d i j, ContinuousOn (liftLim d i j) (Wlim d i j) ∧
                                    ∀ l, ContinuousOn (liftRows d i j l) (Wlim d i j)) ∧
                                  (∀ d i j k,
                                    EqOn (onAmbient (LDeck d i j k).value) (liftLim d i j)
                                      (interior (KDeck d i j k)) ∧
                                    ∀ l, EqOn (onAmbient ((LDeck d i j k).firstValue l)) (liftRows d i j l)
                                      (interior (KDeck d i j k))) ∧
                                  (∀ d i j x, x ∈ Wlim d i j →
                                    liftLim d i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                                  (∀ i j x, moveLim 1 i j x = T i j x) ∧
                                  (∀ d d' i j k x,
                                    moveLim d' j k (moveLim d i j x) = moveLim (d' * d) i k x) ∧
                                  (∀ i j x, x ∈ Wlim 1 i j → liftLim 1 i j x = (H (i,j) x)ᴴ) ∧
                                  (∀ i x, x ∈ Uloc → liftLim 1 i i x = 1) ∧
                                  (∀ d d' i j k x,
                                    x ∈ Wlim d i j → moveLim d i j x ∈ Wlim d' j k →
                                    liftLim d' j k (moveLim d i j x) * liftLim d i j x =
                                      liftLim (d' * d) i k x) ∧
                                  (let pulledLimit := fun d i j k x =>
                                     ∑ l : Fin 4, rows d l k • aLim j l (moveLim d i j x)
                                   ∀ d i j,
                                     ContDiffOn ℝ ∞ (liftLim d i j) (Wlim d i j) ∧
                                     (∀ k, ContDiffOn ℝ ∞ (liftRows d i j k) (Wlim d i j)) ∧
                                     ∀ k x, x ∈ Wlim d i j →
                                       derivativeRow (liftLim d i j) k x = liftRows d i j k x ∧
                                       liftRows d i j k x =
                                         overlapRelativeRow (liftLim d i j) (pulledLimit d i j) (aLim i) k x) ∧
                                  ∃ Λ : DeckGroup ν → E4 → SU2,
                                    let globalMatrix := fun d x => (Λ d x : Matrix2)
                                    let transformedA := fun d (k : Fin 4) y =>
                                      ∑ l : Fin 4, rows d l k • Av l (Tlim d y)
                                    (∀ d (y : E4) i j, y ∈ Uphys i → Tlim d y ∈ Uphys j →
                                      globalMatrix d y =
                                        ((Gu j (Tlim d y))⁻¹ : SU2).val *
                                          liftLim d i j (p i y) * (Gu i y : Matrix2)) ∧
                                    (∀ d, ContDiff ℝ ∞ (globalMatrix d)) ∧
                                    (∀ y, Λ 1 y = 1) ∧
                                    (∀ d d' y, Λ d' (Tlim d y) * Λ d y = Λ (d' * d) y) ∧
                                    (∀ d k y,
                                      derivativeRow (globalMatrix d) k y =
                                        overlapRelativeRow (globalMatrix d) (transformedA d) Av k y) ∧
                                    (let axisA := fun k x => Av k (x - b)
                                     let axisF := fun x k l => Fglobal (x - b) k l
                                     let axisLift := fun d x => Λ d (x - b)
                                     let axisMatrix := fun d x => (axisLift d x : Matrix2)
                                     let axisAread := fun k x => matrixRead (axisA k x)
                                     let axisPullA := fun d (k : Fin 4) x =>
                                       ∑ l : Fin 4, rows d l k • axisA l (Odeck d x)
                                     let axisPullF := fun d x (k l : Fin 4) =>
                                       ∑ i : Fin 4, ∑ j : Fin 4,
                                         (rows d i k * rows d j l) • axisF (Odeck d x) i j
                                     (∀ k, ContDiff ℝ ∞ (axisA k)) ∧
                                     (∀ d, ContDiff ℝ ∞ (axisMatrix d)) ∧
                                     (∀ x, axisLift 1 x = 1) ∧
                                     (∀ d d' x, axisLift d' (Odeck d x) * axisLift d x = axisLift (d' * d) x) ∧
                                     (∀ d k x, derivativeRow (axisMatrix d) k x =
                                       overlapRelativeRow (axisMatrix d) (axisPullA d) axisA k x) ∧
                                     (∀ x k l, matrixRead (axisF x k l) =
                                       nativeMatrixCurvature axisAread (fun j k => derivativeRow (axisAread k) j) k l x) ∧
                                     (∀ x (q : Fin 6), axisF x (pairFirst q) (pairSecond q) +
                                       axisF x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                     (∀ d x k l, axisPullF d x k l = actualAd (axisLift d x) (axisF x k l)) ∧
                                     (∀ x, coordinateTwoSquare (axisF x) = fEnergy (x - b)) ∧
                                     (∀ d x, ASDGeometry.normalProjection x = 0 →
                                       Matrix.trace (axisMatrix d x) =
                                         Matrix.trace (τdeck d : Matrix2)) ∧
                                     ∃ (Q : SU2) (P : E4 → ℝ → Matrix2) (Ru : E4 → SU2)
                                       (Arad : Fin 4 → E4 → V),
                                       let radRead := fun k x => matrixRead (Arad k x)
                                       let Frad := fun x k l => actualAd (Ru x)⁻¹ (axisF x k l)
                                       (∀ d, axisLift d 0 * Q = Q * τdeck d) ∧
                                       (∀ x, P x 0 = (Q : Matrix2) ∧
                                         ∀ t ∈ Icc (0 : ℝ) 1, P x t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                                           HasDerivWithinAt (P x)
                                             (-((∑ k : Fin 4, x k • matrixRead (axisA k (t • x))) * P x t))
                                             (Icc (0 : ℝ) 1) t) ∧
                                       (∀ x, (Ru x : Matrix2) = P x 1) ∧
                                       Ru 0 = Q ∧
                                       ContDiff ℝ ∞ (fun x => (Ru x : Matrix2)) ∧
                                       (∀ d x, axisLift d x * Ru x = Ru (Odeck d x) * τdeck d) ∧
                                       (∀ k, ContDiff ℝ ∞ (Arad k)) ∧
                                       (∀ k x, radRead k x = (((Ru x)⁻¹ : SU2) : Matrix2) *
                                         (matrixRead (axisA k x) * (Ru x : Matrix2) +
                                           derivativeRow (fun z => (Ru z : Matrix2)) k x)) ∧
                                       (∀ d k x, (∑ l : Fin 4, rows d l k • Arad l (Odeck d x)) =
                                         actualAd (τdeck d) (Arad k x)) ∧
                                       (∀ x, (∀ k l, matrixRead (Frad x k l) =
                                           nativeMatrixCurvature radRead (fun j k => derivativeRow (radRead k) j) k l x ∧
                                         Frad x k l = -Frad x l k) ∧
                                         (∀ q : Fin 6, Frad x (pairFirst q) (pairSecond q) +
                                           Frad x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                         coordinateTwoSquare (Frad x) = fEnergy (x - b))))))) ∨
                            (Tendsto normRatio atTop atTop ∧
                             (∀ R : ℝ, 0 ≤ R →
                               (∀ᶠ n in atTop,
                                 Pairwise (fun h j => Disjoint (orbit R n h) (orbit R n j)) ∧
                                 (∀ h, (∫ x in orbit R n h, q n x) = (∫ x in Metric.closedBall (0 : E4) R, q n x)) ∧
                                 (∫ x in ⋃ h, orbit R n h, q n x) =
                                   (ν : ℝ) * (∫ x in Metric.closedBall (0 : E4) R, q n x)) ∧
                               Tendsto (fun n => ∫ x in ⋃ h, orbit R n h, q n x) atTop
                                 (𝓝 ((ν : ℝ) * (∫ x in Metric.closedBall (0 : E4) R, fEnergy x)))) ∧
                             Tendsto (fun n => ∫ x in ⋃ h, orbit 1 n h, q n x) atTop (𝓝 ((ν : ℝ) * α)) ∧
                             (ν : ℝ) * (∫ x, fEnergy x ∂(volume : Measure E4)) ≤ E₀))))) ∧
                      ∃ aForm : ι → Fin 2 → Fin 2 → (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → TangentSpace I y →L[ℝ] ℂ,
                      let form := fun (i : ι) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I x) =>
                        Matrix.of (fun a b : Fin 2 => aForm i a b x v)
                      (∀ i a b (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I y), aForm i a b y v = coeff i a b y v) ∧ (∀ i a b, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
                        (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (⟨y, aForm i a b y⟩ :
                          Bundle.TotalSpace (E →L[ℝ] ℂ) (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => TangentSpace I y →L[ℝ] ℂ))) (Uphys i)) ∧ (∀ (i j : ι) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), x ∈ Uphys i → x ∈ Uphys j → ∀ v : TangentSpace I x,
                        Matrix.of (fun a b : Fin 2 =>
                          (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => h i j y a b) x v)) =
                            h i j x * form j x v - form i x v * h i j x) ∧
                      ∃ (Zℝ : VectorBundleCore ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 F ι) (Zℂ : VectorBundleCore ℂ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 F ι),
                      Zℝ.baseSet = Uphys ∧ Zℂ.baseSet = Uphys ∧
                      Zℝ.indexAt = indexAt ∧ Zℂ.indexAt = indexAt ∧
                      (∀ i j x (v : F), Zℂ.coordChange i j x v = Matrix.toEuclideanLin (h j i x) v) ∧
                      (∀ i j x (v : F), Zℝ.coordChange i j x v = Zℂ.coordChange i j x v) ∧
                      Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧
                      ∃ sm : Zℝ.IsContMDiff 𝓘(ℝ, E) ∞, ∃ Δ : F [⋀^Fin 2]→L[ℂ] ℂ,
                        (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
                        Δ ≠ 0 ∧
                        (∀ v w : F, ‖Δ ![v,w]‖ ^ 2 =
                          ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) ∧
                        (∀ i j x, x ∈ Uphys i → x ∈ Uphys j → ∀ v w : F,
                          inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = inner ℂ v w ∧
                          Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w])
                        ∧ ∃ N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4,
                          N.Fiber = Zℝ.Fiber ∧
                          HEq N.totalTopology Zℝ.toTopologicalSpace ∧
                          HEq N.fiberBundle Zℝ.fiberBundle ∧
                          HEq N.realVectorBundle Zℝ.vectorBundle ∧
                          HEq N.complexVectorBundle Zℂ.vectorBundle ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup F)) ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ F)) ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ F)) ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.determinant x) Δ) ∧
                          ∃ A : CovariantDerivative I F N.Fiber,
                            CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
                            (∀ (f : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℂ) (σ : (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → N.Fiber x),
                              ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
                              ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
                                (fun x => Bundle.TotalSpace.mk' F x (σ x)) →
                              ∀ (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I x),
                                A (fun y => f y • σ y) x v =
                                  f x • A σ x v + (mvfderiv I f x v) • σ x) ∧
                            (letI : Zℝ.IsContMDiff I ∞ := sm;
                             letI : ∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, NormedAddCommGroup (Zℝ.Fiber x) :=
                               fun _ => inferInstanceAs (NormedAddCommGroup F);
                             letI : ∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, NormedSpace ℝ (Zℝ.Fiber x) :=
                               fun _ => inferInstanceAs (NormedSpace ℝ F);
                             ∃ AZ : CovariantDerivative I F Zℝ.Fiber,
                               HEq A AZ ∧
                               CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
                               ∀ (i : ι) (σ : (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → Zℝ.Fiber x) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), x ∈ Uphys i →
                                 MDifferentiableAt I (I.prod 𝓘(ℝ, F))
                                   (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
                                 ∀ v : TangentSpace I x,
                                   ((Zℝ.localTriv i) (⟨x, AZ σ x v⟩ : Zℝ.TotalSpace)).2 =
                                     (show F from fderiv ℝ
                                       (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => ((Zℝ.localTriv i) (⟨y, σ y⟩ : Zℝ.TotalSpace)).2) x v) +
                                     Matrix.toEuclideanLin (form i x v)
                                       (((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2)))) ∧
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec βLower βLimit : ℝ)
      (localOrder : ℕ) (τ t : ℕ → ℕ) (Y : ℕ → E4) (r : ℕ → ℝ)
      (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
      (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (aLim : Fin 4 → E4 → V) (jLim : Fin 4 → Fin 4 → E4 → V),
      let sourceIndex := fun n => baseIndex (τ n)
      let ψ := fun n (x : E4) => Y n + r n • x
      let eStage := fun n x => (r n)^4 * e (sourceIndex n) (ψ n x)
      let ξ := fun n x p => (r n)^2 • ξ₀ (sourceIndex n) (ψ n x) p
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      let OLoc := Metric.ball (0 : E4) (3 / 16)
      let μK : Measure E4 := volume.restrict K
      let μP : Measure E4 := volume.restrict P
      let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      let orbit := fun n (γ : ZMod ν) => centered (Int.ofNat γ.val) (Y n)
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ (cover.card : ℝ) * α < ε^2 ∧
      0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
      0 < localOrder ∧ 0 < βLower ∧ βLower ≤ βLimit ∧ βLimit ≤ α ∧
      StrictMono τ ∧ StrictMono sourceIndex ∧ StrictMono t ∧
      Tendsto Y atTop (𝓝 x₀) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, 0 < r n ∧ r n ≤ 1 ∧ r n ≤ 8 * ρ (τ n) ∧ ψ n '' ClosedBall ⊆ U) ∧
      (∀ n (B : Set E4), MeasurableSet B →
        (∫ x in B, eStage n x) = (∫ x in ψ n '' B, e (sourceIndex n) x)) ∧
      (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
      (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ n x) ∧
        q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
      (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
      (∀ n, Measurable (gm n)) ∧
      (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
      (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
      (∀ n x j i k, x ∈ K → Γ n x j i k = nativeChristoffel (q n) x j i k) ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ‖gm n x - 1‖ ≤ ε') ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ i j,
        ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖Γ n x j i k‖ ≤ ε') ∧
      (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x => r n • A (sourceIndex n) i (ψ n x)) ∧
      (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ]
        fun x => (r n)^2 • J (sourceIndex n) j i (ψ n x)) ∧
      (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x => (r n)^2 • F₀ (sourceIndex n) (ψ n x) i j) ∧
      (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
        ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
      (∀ n (k : ℤ), (fun x : E4 => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
        fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
        (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
          matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
      (∀ n, ‖a₄ n‖ ≤ δ ∧ traceNormal tr (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
        metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
        SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
      (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
      (∀ n p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ∧
        eLpNorm (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((r n)^2 * M)) ∧
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        ‖ξ n x p‖ ≤ (r n)^2 * M ∧
        positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ n x p) ∧
      (∀ n, Integrable (eStage n) (volume : Measure E4) ∧ βLower ≤ (∫ x in P, eStage n x)) ∧
      (∀ n, f n =ᵐ[μ] eStage n) ∧
      OriginalNativeAffineWeakRows K OLoc aLim jLim ∧
      (∀ᵐ x ∂((volume : Measure E4).restrict OLoc), (∑ i : Fin 4, jLim i i x) = 0) ∧
      (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
        nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
      (∀ n i j, MemLp (fun x => Fg (t n) x i j) 2 μP) ∧
      (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
      (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (t n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ x, ‖f (t n) x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
      (∀ n, βLower ≤ (∫ x in P, f (t n) x)) ∧
      (∫ x in P, coordinateTwoSquare (FLim x)) = βLimit ∧
      ¬ (∀ᵐ x ∂μP, ∀ i j, FLim x i j = 0) ∧
      Tendsto (fun n => ∫ x in P, eStage (t n) x) atTop (𝓝 βLimit) ∧
      ((∃ (l k j : ℕ → ℕ) (C : ℝ) (centres : Finset E4)
          (radius : E4 → ℝ) (c uLim : E4),
          let z := fun p => x₀ + ASDGeometry.tangentialProjection (y (l p) - x₀)
          let L : ℝ := 8 * (C + 1)
          let scale := fun p => L * ρ (l p)
          let u := fun p => (scale p)⁻¹ • (y (l p) - z p)
          let axisMap := fun p (x : E4) => z p + scale p • x
          let axisEnergy := fun p x => (scale p)^4 * e (baseIndex (l p)) (axisMap p x)
          let axisP := fun p => Metric.closedBall (u p) L⁻¹
          let core := Metric.closedBall c (radius c / 8)
          StrictMono l ∧ StrictMono k ∧ StrictMono j ∧ 0 ≤ C ∧
          (∀ p, ‖y (l p) - z p‖ ≤ C * ρ (l p)) ∧
          Tendsto (u ∘ k) atTop (𝓝 uLim) ∧
          c ∈ centres ∧ 0 < radius c ∧ radius c ≤ L⁻¹ ∧
          βLower = α / (centres.card : ℝ) ∧
          (∀ n, τ n = l (k (j n)) ∧
            Y n = z (k (j n)) + scale (k (j n)) • c ∧ r n = scale (k (j n)) * radius c) ∧
          (∀ n, axisMap (k (j n)) '' axisP (k (j n)) = Metric.closedBall (y (τ n)) (ρ (τ n))) ∧
          (∀ n, βLower ≤ ∫ x in axisP (k (j n)) ∩ core, axisEnergy (k (j n)) x) ∧
          ((ASDGeometry.normalProjection c = 0 ∧ localOrder = ν ∧
            ∀ n (h : ℤ) x, ψ n (integerDeck ν h x) = centered h (ψ n x)) ∨
           (ASDGeometry.normalProjection c ≠ 0 ∧ localOrder = 1 ∧
            ∀ n,
              (∀ γ γ' : ZMod ν, γ ≠ γ' →
                Disjoint (Metric.closedBall (orbit n γ) (r n))
                  (Metric.closedBall (orbit n γ') (r n))) ∧
              ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbit n γ) (r n) →
                ASDGeometry.normalProjection (x - x₀) ≠ 0))) ∨
        (Tendsto (fun n => ‖ASDGeometry.normalProjection (y n - x₀)‖ / ρ n) atTop atTop ∧
          localOrder = 1 ∧ βLower = α ∧ βLimit = α ∧
          (∀ n, Y n = y (τ n) ∧ r n = 8 * ρ (τ n) ∧
            ψ n '' P = Metric.closedBall (y (τ n)) (ρ (τ n))) ∧
          (∀ n, (∫ x in P, eStage n x) = α) ∧
          (∀ H : ℝ, 0 ≤ H → ∀ᶠ n in atTop,
            (∀ γ γ' : ZMod ν, γ ≠ γ' →
              Disjoint (Metric.closedBall (orbit n γ) (H * ρ (τ n)))
                (Metric.closedBall (orbit n γ') (H * ρ (τ n)))) ∧
            ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbit n γ) (H * ρ (τ n)) →
              ASDGeometry.normalProjection (x - x₀) ≠ 0))) ∧
      (∀ (Cpt : Set E4) (radius : E4 → ℝ), IsCompact Cpt →
        (∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1 / 8) →
        ∃ centers : Finset E4, (centers : Set E4) ⊆ Cpt ∧
          (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) ∧
          Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
          (∀ᶠ n in atTop, ∀ c ∈ centers,
            ψ n '' Metric.closedBall c (radius c) ⊆ U ∩ Metric.closedBall x₀ R ∧
            (∫ x in Metric.closedBall c (radius c), eStage n x) =
              (∫ x in Metric.closedBall (ψ n c) (r n * radius c), e (sourceIndex n) x) ∧
            (∫ x in Metric.closedBall c (radius c), eStage n x) ≤ α) ∧
          (∀ᶠ n in atTop, (∫ x in Cpt, eStage n x) ≤ (centers.card : ℝ) * α))



theorem the_actual_observed_countable_atlas_gives_its_same_constant_axis_lift :
    ExpectedActualObservedCountableAtlasGivesItsSameConstantAxisLift := by
  classical
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ :=
    OriginalObservedCountableAtlasKeepsItsSameFixedAxisCharacter.the_actual_observed_countable_atlas_keeps_its_same_fixed_axis_character
      m basisColor ν ell K₀ O U θ g₀ A J M E₀
      hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
      hM hSource
  refine ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, ?_⟩
  intro x₀ a₀ budget z₀ radius₀ centered hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hradius₀ hObserved
  obtain ⟨heRaw, s₀, mass, Nbase, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, hWindows, hCountable, hCore⟩ :=
    hObservation x₀ a₀ budget z₀ radius₀ hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hradius₀ hObserved
  refine ⟨heRaw, s₀, mass, Nbase, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, hWindows, ?_, hCore⟩
  intro r hr hrUpper I K P
  obtain ⟨Odeck, z, offsets, localOrder, hLocalOrder, s, v, Ain, f,
    hDeckInteger, hDeckOne, hDeckMul, hCentersDeck, hCountCover, hEach, hAnchor⟩ :=
    hCountable r hr hrUpper
  refine ⟨Odeck, z, offsets, localOrder, hLocalOrder, s, v, Ain, f,
    hDeckInteger, hDeckOne, hDeckMul, hCentersDeck, hCountCover, hEach, ?_⟩
  obtain ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀, β, L₀, v₀, Ain₀,
    localOrder₀, hLocalOrder₀, hCenters, ht₀, hr₀, hLowerPos, hβLower, hβUpper, hLimits₀, hEnergy₀,
    hBounds₀, hScale₀, hMetric₀, hFixed₀, hMoving₀, hEquiv₀, hGaugeDeck₀, hAin₀, hJin₀, hRaw₀,
    hWeakGauge₀, hGaugeSource₀, hChange₀, hCoverAll,
    r₁, start, L, hr₁, hStart, hSame, hDelay, hLimits, hNoneLimit, hMass, hNonflat, hPairs⟩ := hAnchor
  refine ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀, β, L₀, v₀, Ain₀,
    localOrder₀, hLocalOrder₀, hCenters, ht₀, hr₀, hLowerPos, hβLower, hβUpper, hLimits₀, hEnergy₀,
    hBounds₀, hScale₀, hMetric₀, hFixed₀, hMoving₀, hEquiv₀, hGaugeDeck₀, hAin₀, hJin₀, hRaw₀,
    hWeakGauge₀, hGaugeSource₀, hChange₀, hCoverAll,
    r₁, start, L, hr₁, hStart, hSame, hDelay, hLimits, hNoneLimit, hMass, hNonflat, ?_⟩
  intro g T Uloc W stored u a Jdel h b jb H₁ H₂ ψ
  obtain ⟨hOpenReverse, hCoordinates, hCompose, hSU, hSelf, hTriple, Kex, C, hExhaust, hJets,
    r₂, startH, Lh, H, DH, hr₂, hNative, hOverlap, hHUnitary, hHSelf, hHTriple, hSmoothA, hSmoothH,
    hMassRefined, hNonflatRefined, hConnectionData⟩ := hPairs
  refine ⟨hOpenReverse, hCoordinates, hCompose, hSU, hSelf, hTriple, Kex, C, hExhaust, hJets,
    r₂, startH, Lh, H, DH, hr₂, hNative, hOverlap, hHUnitary, hHSelf, hHTriple, hSmoothA, hSmoothH,
    hMassRefined, hNonflatRefined, ?_⟩


  obtain ⟨hScale, hClassical, indexAt, hAt, hDensity, hConnection⟩ := hConnectionData
  refine ⟨hScale, hClassical, indexAt, hAt, ?_, hConnection⟩
  obtain ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, hGlobalFrame⟩ := hDensity
  refine ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, ?_⟩
  let centerAll : Option I → E4 := fun i => i.elim c₀ z
  let fChart (i : Option I) (x : E4) := centerAll i + r • x
  let p (i : Option I) (x : E4) := r⁻¹ • (x - centerAll i)
  let Uphys (i : Option I) := fChart i '' Uloc
  obtain ⟨Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal, hFrows, hFenergy, hFintegrable,
    hDeckEnergy⟩ := hGlobalFrame
  refine ⟨Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal, hFrows, hFenergy, hFintegrable, ?_⟩
  obtain ⟨Oaxis, hSpatial, hLift, hLiftOne, hLiftMul, hConj, hOne, hMul,
    hTransport, hStageInv, hCases⟩ := hDeckEnergy
  refine ⟨Oaxis, hSpatial, hLift, hLiftOne, hLiftMul, hConj, hOne, hMul, hTransport, hStageInv, ?_⟩
  rcases hCases with hBounded | hFar
  · obtain ⟨sub, b, hSub, hOffTendsto, hLimOne, hLimMul, hLimUniform, hLimPres,
      hLimInv, hLimIntegral, hAxis, hMoving⟩ := hBounded
    refine Or.inl ⟨sub, b, hSub, hOffTendsto, hLimOne, hLimMul, hLimUniform, hLimPres,
      hLimInv, hLimIntegral, hAxis, ?_⟩
    obtain ⟨hPhysical, hSourcePoint, hIdentity, hComposition, hUniformMove, hOpen, hMoves,
      hStarts, hGaugeIdentity, hGaugeProduct, hGaugeRows⟩ := hMoving
    refine ⟨hPhysical, hSourcePoint, hIdentity, hComposition, hUniformMove, hOpen, hMoves,
      hStarts, hGaugeIdentity, hGaugeProduct, ?_⟩
    obtain ⟨hWeakGauge, hCommonRows, hWindow, rDeck, KDeck, startDeck, LDeck, liftLim, liftRows,
      hrDeck, hKDeck, hLDeck, hContDeck, hEqDeck, hSUDeck, hMoveId, hMoveProd,
      hLimId, hLimDiag, hLimProduct, hSmoothRows, hGlobalLift⟩ := hGaugeRows
    refine ⟨hWeakGauge, hCommonRows, hWindow, rDeck, KDeck, startDeck, LDeck, liftLim, liftRows,
      hrDeck, hKDeck, hLDeck, hContDeck, hEqDeck, hSUDeck, hMoveId, hMoveProd,
      hLimId, hLimDiag, hLimProduct, hSmoothRows, ?_⟩
    obtain ⟨Λ, hLiftPhysical, hΛSmooth, hΛOne, hΛMul, hΛRows, hAxisLift⟩ := hGlobalLift
    refine ⟨Λ, hLiftPhysical, hΛSmooth, hΛOne, hΛMul, hΛRows, ?_⟩
    obtain ⟨hAxisA, hAxisMatrix, hAxisOne, hAxisMul, hAxisRows, hAxisCurv,
      hAxisASD, hAxisCov, hAxisEnergy, hAxisTrace⟩ := hAxisLift
    refine ⟨hAxisA, hAxisMatrix, hAxisOne, hAxisMul, hAxisRows, hAxisCurv,
      hAxisASD, hAxisCov, hAxisEnergy, hAxisTrace, ?_⟩
    let moveLift := fun d x => Λ d (x - b)
    let axisA := fun k x => Av k (x - b)
    let τdeck := actualFiniteDeckLift ν ell
    obtain ⟨Q, P, Ru, hQ, hP, hRu, hRu0, hRuS, hRuD⟩ :=
      actual_radial_transport Oaxis moveLift τdeck axisA hAxisA hAxisMatrix hAxisOne hAxisMul
        hLiftOne hLiftMul hAxisRows (fun d => hAxisTrace d 0 (by simp))
    obtain ⟨Arad, hArS, hAr, hArDeck, hFr⟩ :=
      actual_radial_gauge Oaxis moveLift τdeck axisA _ _ hAxisA hAxisMatrix hAxisRows
        hAxisCurv hAxisASD hAxisEnergy Ru hRuS hRuD
    exact ⟨Q, P, Ru, Arad, hQ, hP, hRu, hRu0, hRuS, hRuD, hArS, hAr, hArDeck, hFr⟩
  · exact Or.inr hFar

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameConstantAxisLift

-- Keep the registered whole-type check's existing limits for the appended audit.
set_option maxRecDepth 4096
set_option maxHeartbeats 26000000
