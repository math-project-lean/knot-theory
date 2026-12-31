import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityGaugeLimitKeepsItsActualEnergy

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

def ExpectedWholeB2575 : Prop :=
  ∀ (μ : Measure E4) (raw reg : E4 → Fin 4 → Fin 4 → V)
    (stage : ℕ → Fin 4 → Fin 4 → Lp V 2 μ)
    (g : ℕ → E4 → SU2) (gLim : E4 → SU2) (s : ℕ → ℕ),
    StrictMono s →
    (∀ i j, MemLp (fun x : E4 => raw x i j) 2 μ) →
    ∀ (hreg : ∀ i j, MemLp (fun x : E4 => reg x i j) 2 μ)
      (hstage : ∀ n i j, MemLp (fun x : E4 => actualAd (g n x) (raw x i j)) 2 μ)
      (hLim : ∀ i j, MemLp (fun x : E4 => actualAd (gLim x) (raw x i j)) 2 μ),
      let moved := fun n i j => (hstage n i j).toLp (fun x => actualAd (g n x) (raw x i j))
      let final := fun i j => (hLim i j).toLp (fun x => actualAd (gLim x) (raw x i j))
      let limit := fun i j => (hreg i j).toLp (fun x => reg x i j)
      (∀ i j, ∀ᵐ x ∂μ,
        Tendsto (fun n => actualAd (g (s n) x) (raw x i j)) atTop
          (𝓝 (actualAd (gLim x) (raw x i j)))) →
      (∀ i j, Tendsto (fun n => ‖stage n i j - moved n i j‖) atTop (𝓝 0)) →
      (∀ i j (test : Lp V 2 μ →L[ℝ] ℝ),
        Tendsto (fun n => test (stage n i j)) atTop (𝓝 (test (limit i j)))) →
      (∀ i j, Tendsto (fun n => stage (s n) i j) atTop (𝓝 (final i j))) ∧
      (∀ i j, limit i j = final i j) ∧
      (∀ᵐ x ∂μ, ∀ i j, reg x i j = actualAd (gLim x) (raw x i j)) ∧
      ((fun x => coordinateTwoSquare (reg x)) =ᵐ[μ] fun x => coordinateTwoSquare (raw x)) ∧
      Integrable (fun x => coordinateTwoSquare (reg x)) μ ∧
      ∀ B : Set E4,
        (∫ x in B, coordinateTwoSquare (reg x) ∂μ) =
          ∫ x in B, coordinateTwoSquare (raw x) ∂μ

end KnotHolonomy.ProofExecution20261113.OriginalInfinityGaugeLimitKeepsItsActualEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityGaugeLimitKeepsItsActualEnergy

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

set_option maxHeartbeats 1500000 in
private theorem norm_sq_toLp_sub (μ : Measure E4) {f h : E4 → V}
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    ‖hf.toLp f - hh.toLp h‖ ^ 2 = ∫ x, ‖f x - h x‖ ^ 2 ∂μ := by
  let d : Lp V 2 μ := hf.toLp f - hh.toLp h
  calc
    ‖d‖ ^ 2 = ⟪d, d⟫_ℝ := (real_inner_self_eq_norm_sq d).symm
    _ = ∫ x, ⟪d x, d x⟫_ℝ ∂μ := L2.inner_def d d
    _ = ∫ x, ‖f x - h x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (hf.toLp f) (hh.toLp h), hf.coeFn_toLp, hh.coeFn_toLp]
        with x hsub hfx hhx
      change d x = (hf.toLp f) x - (hh.toLp h) x at hsub
      calc
        ⟪d x, d x⟫_ℝ = ‖d x‖ ^ 2 := real_inner_self_eq_norm_sq (d x)
        _ = ‖f x - h x‖ ^ 2 := congrArg (fun q : V => ‖q‖ ^ 2)
          (hsub.trans (congrArg₂ Sub.sub hfx hhx))

set_option maxHeartbeats 2400000 in
private theorem actual_conjugates_tendsto_L2 (μ : Measure E4) (raw : E4 → V)
    (g : ℕ → E4 → SU2) (gLim : E4 → SU2) (hRaw : MemLp raw 2 μ)
    (hMoved : ∀ n, MemLp (fun x => actualAd (g n x) (raw x)) 2 μ)
    (hFinal : MemLp (fun x => actualAd (gLim x) (raw x)) 2 μ)
    (hPoint : ∀ᵐ x ∂μ,
      Tendsto (fun n => actualAd (g n x) (raw x)) atTop (𝓝 (actualAd (gLim x) (raw x)))) :
    Tendsto (fun n => (hMoved n).toLp (fun x => actualAd (g n x) (raw x))) atTop
      (𝓝 (hFinal.toLp (fun x => actualAd (gLim x) (raw x)))) := by
  let F (n : ℕ) (x : E4) := ‖actualAd (g n x) (raw x) - actualAd (gLim x) (raw x)‖ ^ 2
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((hMoved n).aestronglyMeasurable.sub hFinal.aestronglyMeasurable).norm).pow 2
  have hDom (n : ℕ) (x : E4) : ‖F n x‖ ≤ 4 * ‖raw x‖ ^ 2 := by
    have hNorm : ‖actualAd (g n x) (raw x) - actualAd (gLim x) (raw x)‖ ≤ 2 * ‖raw x‖ := by
      simpa only [LinearIsometryEquiv.norm_map, two_mul] using
        norm_sub_le (actualAd (g n x) (raw x)) (actualAd (gLim x) (raw x))
    change ‖‖actualAd (g n x) (raw x) - actualAd (gLim x) (raw x)‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖actualAd (g n x) (raw x) - actualAd (gLim x) (raw x)‖ ^ 2 ≤
          (2 * ‖raw x‖) ^ 2 := by gcongr
      _ = 4 * ‖raw x‖ ^ 2 := by ring
  have hZero : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hPoint] with x hx
    have hConst : Tendsto (fun _ : ℕ => actualAd (gLim x) (raw x)) atTop
        (𝓝 (actualAd (gLim x) (raw x))) := tendsto_const_nhds
    have hSub : Tendsto (fun n => actualAd (g n x) (raw x) - actualAd (gLim x) (raw x))
        atTop (𝓝 (0 : V)) := by
      simpa only [sub_self] using hx.sub hConst
    change Tendsto (fun n => ‖actualAd (g n x) (raw x) - actualAd (gLim x) (raw x)‖ ^ 2)
      atTop (𝓝 (0 : ℝ))
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hSub.norm.pow 2
  have hIntegral : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : E4, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0 : ℝ))
      (fun x : E4 => 4 * ‖raw x‖ ^ 2) hMeas
      ((hRaw.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul 4)
      (fun n => Eventually.of_forall (hDom n)) hZero
  rw [integral_zero] at hIntegral
  let M (n : ℕ) := (hMoved n).toLp (fun x => actualAd (g n x) (raw x))
  let L := hFinal.toLp (fun x => actualAd (gLim x) (raw x))
  have hSq : Tendsto (fun n => ‖M n - L‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
    Tendsto.congr (fun n => (norm_sq_toLp_sub μ (hMoved n) hFinal).symm) hIntegral
  have hSqrt : Tendsto (fun n => Real.sqrt (‖M n - L‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hSq
  rw [Real.sqrt_zero] at hSqrt
  apply tendsto_iff_norm_sub_tendsto_zero.2
  change Tendsto (fun n => ‖M n - L‖) atTop (𝓝 0)
  exact Tendsto.congr (fun n => Real.sqrt_sq (norm_nonneg (M n - L))) hSqrt

theorem the_same_original_infinity_gauge_limit_keeps_its_actual_energy :
    ExpectedWholeB2575 := by
  intro μ raw reg stage g gLim s hs hRaw hreg hstage hLim moved final limit
    hPoint hClose hWeak
  have hMoved (i j : Fin 4) :
      Tendsto (fun n => moved (s n) i j) atTop (𝓝 (final i j)) :=
    actual_conjugates_tendsto_L2 μ (fun x => raw x i j) (fun n => g (s n)) gLim
      (hRaw i j) (fun n => hstage (s n) i j) (hLim i j) (hPoint i j)
  have hStrong (i j : Fin 4) :
      Tendsto (fun n => stage (s n) i j) atTop (𝓝 (final i j)) := by
    have hNear : Tendsto (fun n => ‖stage (s n) i j - moved (s n) i j‖) atTop (𝓝 0) :=
      (hClose i j).comp hs.tendsto_atTop
    have hDiff : Tendsto (fun n => stage (s n) i j - moved (s n) i j) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [sub_zero] using hNear)
    simpa only [sub_add_cancel, zero_add] using hDiff.add (hMoved i j)
  have hLimit (i j : Fin 4) : limit i j = final i j := by
    let test : Lp V 2 μ →L[ℝ] ℝ := innerSL ℝ (limit i j - final i j)
    have hTestFinal : Tendsto (fun n => test (stage (s n) i j)) atTop
        (𝓝 (test (final i j))) :=
      (test.continuous.tendsto (final i j)).comp (hStrong i j)
    have hEq : test (limit i j) = test (final i j) :=
      tendsto_nhds_unique ((hWeak i j test).comp hs.tendsto_atTop) hTestFinal
    have hTestZero : test (limit i j - final i j) = 0 := by
      rw [map_sub, hEq, sub_self]
    have hInner : ⟪limit i j - final i j, limit i j - final i j⟫_ℝ = 0 := by
      simpa only [test, innerSL_apply_apply] using hTestZero
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hInner)
  have hEach (i j : Fin 4) :
      (fun x => reg x i j) =ᵐ[μ] fun x => actualAd (gLim x) (raw x i j) := by
    have heq := (hreg i j).coeFn_toLp
    change (⇑(limit i j)) =ᵐ[μ] (fun x => reg x i j) at heq
    rw [hLimit i j] at heq
    exact heq.symm.trans (hLim i j).coeFn_toLp
  have hCov : ∀ᵐ x ∂μ, ∀ i j, reg x i j = actualAd (gLim x) (raw x i j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hEach i)
  have hEnergy : (fun x => coordinateTwoSquare (reg x)) =ᵐ[μ]
      fun x => coordinateTwoSquare (raw x) := by
    filter_upwards [hCov] with x hx
    simp only [coordinateTwoSquare, hx, LinearIsometryEquiv.norm_map]
  have hRawEnergy : Integrable (fun x => coordinateTwoSquare (raw x)) μ := by
    unfold coordinateTwoSquare
    exact (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        (hRaw i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (1 / 2)
  refine ⟨hStrong, hLimit, hCov, hEnergy, hRawEnergy.congr hEnergy.symm, ?_⟩
  intro B
  exact integral_congr_ae (ae_restrict_of_ae (s := B) hEnergy)

end KnotHolonomy.ProofExecution20261113.OriginalInfinityGaugeLimitKeepsItsActualEnergy

