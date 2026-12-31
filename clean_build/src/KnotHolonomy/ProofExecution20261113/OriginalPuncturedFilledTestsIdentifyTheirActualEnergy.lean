import KnotHolonomy.ProofExecution20261113.OriginalInfinityGaugeLimitKeepsItsActualEnergy
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section

open Filter MeasureTheory Set
open scoped _root_.Topology ENNReal
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedFilledTestsIdentifyTheirActualEnergy

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

set_option linter.unusedVariables false in
def ExpectedWholeB2581 : Prop :=
  ∀ (ν : Measure E4) [IsFiniteMeasure ν] (raw reg : E4 → Fin 4 → Fin 4 → V)
    (stage : ℕ → Fin 4 → Fin 4 → Lp V 2 ν)
    (g : ℕ → E4 → SU2) (gLim : E4 → SU2) (s : ℕ → ℕ),
    StrictMono s →
    (∀ i j, MemLp (fun x => raw x i j) 2 ν) →
    ∀ (hReg : ∀ i j, MemLp (fun x => reg x i j) 2 ν)
      (hStage : ∀ n i j, MemLp (fun x => actualAd (g n x) (raw x i j)) 2 ν)
      (hLim : ∀ i j, MemLp (fun x => actualAd (gLim x) (raw x i j)) 2 ν),
      let moved := fun n i j => (hStage n i j).toLp (fun x => actualAd (g n x) (raw x i j))
      let phys := fun i j => (hLim i j).toLp (fun x => actualAd (gLim x) (raw x i j))
      (∀ᵐ x ∂ν, ∀ F : V, Tendsto (fun n => actualAd (g (s n) x) F) atTop (𝓝 (actualAd (gLim x) F))) →
      (∀ i j, Tendsto (fun n => ‖stage n i j - moved n i j‖) atTop (𝓝 0)) →
      (∀ i j (C : Set E4) (L : V →L[ℝ] ℝ), MeasurableSet C →
        Tendsto (fun n => ∫ x in C, L (stage n i j x) ∂ν) atTop
          (𝓝 (∫ x in C, L (reg x i j) ∂ν))) →
      (∀ i j, Tendsto (fun n => stage (s n) i j) atTop (𝓝 (phys i j))) ∧
      (∀ᵐ x ∂ν, ∀ i j, reg x i j = actualAd (gLim x) (raw x i j)) ∧
      ((fun x => coordinateTwoSquare (reg x)) =ᵐ[ν] fun x => coordinateTwoSquare (raw x)) ∧
      Integrable (fun x => coordinateTwoSquare (reg x)) ν ∧
      ∀ C : Set E4, (∫ x in C, coordinateTwoSquare (reg x) ∂ν) =
        ∫ x in C, coordinateTwoSquare (raw x) ∂ν

open scoped InnerProductSpace

open private actual_conjugates_tendsto_L2 from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityGaugeLimitKeepsItsActualEnergy

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- The given scalar test on a measurable set is a bounded functional on the original L². -/
private theorem scalar_set_test (ν : Measure E4) [IsFiniteMeasure ν]
    (C : Set E4) (hC : MeasurableSet C) (L : V →L[ℝ] ℝ) :
    ∃ test : Lp V 2 ν →L[ℝ] ℝ,
      ∀ f : Lp V 2 ν, test f = ∫ x in C, L (f x) ∂ν := by
  let indicator : Lp ℝ 2 ν := indicatorConstLp 2 hC (measure_ne_top ν C) (1 : ℝ)
  refine ⟨(innerSL ℝ indicator).comp (L.compLpL 2 ν), ?_⟩
  intro f
  change ⟪indicator, L.compLp f⟫_ℝ = ∫ x in C, L (f x) ∂ν
  exact (L2.inner_indicatorConstLp_one hC (measure_ne_top ν C) (L.compLp f)).trans
    (L.setIntegral_compLp f hC)

theorem the_same_punctured_filled_tests_identify_their_actual_energy :
    ExpectedWholeB2581 := by
  intro ν _ raw reg stage g gLim s hs hRaw hReg hStage hLim moved phys
    hPoint hClose hTests
  have hMoved (i j : Fin 4) :
      Tendsto (fun n => moved (s n) i j) atTop (𝓝 (phys i j)) :=
    actual_conjugates_tendsto_L2 ν (fun x => raw x i j) (fun n => g (s n)) gLim
      (hRaw i j) (fun n => hStage (s n) i j) (hLim i j)
      (hPoint.mono fun x hx => hx (raw x i j))
  have hStrong (i j : Fin 4) :
      Tendsto (fun n => stage (s n) i j) atTop (𝓝 (phys i j)) := by
    have hNear : Tendsto (fun n => ‖stage (s n) i j - moved (s n) i j‖) atTop (𝓝 0) :=
      (hClose i j).comp hs.tendsto_atTop
    have hDiff : Tendsto (fun n => stage (s n) i j - moved (s n) i j) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [sub_zero] using hNear)
    simpa only [sub_add_cancel, zero_add] using hDiff.add (hMoved i j)
  have hRegInt (i j : Fin 4) : Integrable (fun x => reg x i j) ν :=
    (hReg i j).integrable (by norm_num)
  have hPhysInt (i j : Fin 4) :
      Integrable (fun x => actualAd (gLim x) (raw x i j)) ν :=
    (hLim i j).integrable (by norm_num)
  have hScalar (i j : Fin 4) (C : Set E4) (hC : MeasurableSet C) (L : V →L[ℝ] ℝ) :
      (∫ x in C, L (reg x i j) ∂ν) = ∫ x in C, L (actualAd (gLim x) (raw x i j)) ∂ν := by
    obtain ⟨test, hRead⟩ := scalar_set_test ν C hC L
    have hFromStrong : Tendsto (fun n => ∫ x in C, L (stage (s n) i j x) ∂ν) atTop
        (𝓝 (∫ x in C, L (phys i j x) ∂ν)) := by
      have hEval : Tendsto (fun n => test (stage (s n) i j)) atTop (𝓝 (test (phys i j))) :=
        (test.continuous.tendsto (phys i j)).comp (hStrong i j)
      simpa only [hRead] using hEval
    have hFromTests : Tendsto (fun n => ∫ x in C, L (stage (s n) i j x) ∂ν) atTop
        (𝓝 (∫ x in C, L (reg x i j) ∂ν)) := (hTests i j C L hC).comp hs.tendsto_atTop
    have hReadFinal : (fun x => phys i j x) =ᵐ[ν]
        fun x => actualAd (gLim x) (raw x i j) := (hLim i j).coeFn_toLp
    exact (tendsto_nhds_unique hFromTests hFromStrong).trans
      (integral_congr_ae (ae_restrict_of_ae (hReadFinal.fun_comp L)))
  have hVector (i j : Fin 4) (C : Set E4) (hC : MeasurableSet C) :
      (∫ x in C, reg x i j ∂ν) = ∫ x in C, actualAd (gLim x) (raw x i j) ∂ν := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    rw [← L.integral_comp_comm (hRegInt i j).integrableOn,
      ← L.integral_comp_comm (hPhysInt i j).integrableOn]
    exact hScalar i j C hC L
  have hEach (i j : Fin 4) :
      (fun x => reg x i j) =ᵐ[ν] fun x => actualAd (gLim x) (raw x i j) :=
    ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => (hRegInt i j).integrableOn)
      (fun _ _ _ => (hPhysInt i j).integrableOn)
      (fun C hC _ => hVector i j C hC)
  have hCov : ∀ᵐ x ∂ν, ∀ i j, reg x i j = actualAd (gLim x) (raw x i j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hEach i)
  have hEnergy : (fun x => coordinateTwoSquare (reg x)) =ᵐ[ν]
      fun x => coordinateTwoSquare (raw x) := by
    filter_upwards [hCov] with x hx
    simp only [coordinateTwoSquare, hx, LinearIsometryEquiv.norm_map]
  have hRawEnergy : Integrable (fun x => coordinateTwoSquare (raw x)) ν := by
    unfold coordinateTwoSquare
    exact (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        (hRaw i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (1 / 2)
  exact ⟨hStrong, hCov, hEnergy, hRawEnergy.congr hEnergy.symm,
    fun C => integral_congr_ae (ae_restrict_of_ae (s := C) hEnergy)⟩

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedFilledTestsIdentifyTheirActualEnergy
