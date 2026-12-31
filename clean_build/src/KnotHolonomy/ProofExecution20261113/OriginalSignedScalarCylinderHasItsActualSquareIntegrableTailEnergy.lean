import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology InnerProductSpace ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedScalarCylinderHasItsActualSquareIntegrableTailEnergy

universe u

def ExpectedWholeB2476 : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] (νY : Measure Y),
    let H := Lp (EuclideanSpace ℝ (Fin 3)) 2 νY
    let L := Lp ℝ 2 νY
    ∀ (a aDt R RDt : ℝ → H) (div : ℝ → L) (entry gap : ℝ), 0 < gap →
      (∀ t, HasDerivAt a (aDt t) t) → (∀ t, HasDerivAt R (RDt t) t) →
      Continuous aDt → Continuous div →
      (∀ t ∈ Ici entry, ⟪a t, RDt t⟫_ℝ = ⟪aDt t, R t⟫_ℝ) →
      (∀ t ∈ Ioi entry, gap * ‖a t‖ ^ 2 ≤ ‖R t‖ ^ 2 + ‖div t‖ ^ 2) →
      let W := Ioi entry
      IntegrableOn (fun t => ‖a t‖ ^ 2) W →
      IntegrableOn (fun t => ‖aDt t‖ ^ 2) W →
      IntegrableOn (fun t => ‖R t‖ ^ 2) W →
      IntegrableOn (fun t => ‖div t‖ ^ 2) W →
      let trace := fun t => ⟪a t, R t⟫_ℝ
      let cross := fun t => ⟪aDt t, R t⟫_ℝ
      let e := fun t => 2 * ‖a t‖ ^ 2
      let q := fun t => ‖aDt t - R t‖ ^ 2 + ‖div t‖ ^ 2
      let spatialPlusTime := fun t => ‖aDt t‖ ^ 2 + ‖R t‖ ^ 2 + ‖div t‖ ^ 2
      IntegrableOn trace W ∧ IntegrableOn cross W ∧
      IntegrableOn e W ∧ IntegrableOn q W ∧ IntegrableOn spatialPlusTime W ∧
      Tendsto trace atTop (𝓝 0) ∧ (∫ t in W, cross t) = -(trace entry) / 2 ∧
      (∫ t in W, q t) = (∫ t in W, spatialPlusTime t) + trace entry ∧
      (gap / 2) * (∫ t in W, e t) ≤ (∫ t in W, q t) - trace entry ∧
      (trace entry = 0 →
        (∫ t in W, cross t) = 0 ∧
        (∫ t in W, q t) = (∫ t in W, spatialPlusTime t) ∧
        (gap / 2) * (∫ t in W, e t) ≤ ∫ t in W, q t)


private theorem integrableOn_real_inner_of_integrableOn_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : Set ℝ} {f g : ℝ → H}
    (hf : Continuous f) (hg : Continuous g)
    (hfSq : IntegrableOn (fun t => ‖f t‖ ^ 2) W)
    (hgSq : IntegrableOn (fun t => ‖g t‖ ^ 2) W) :
    IntegrableOn (fun t => ⟪f t, g t⟫_ℝ) W := by
  have hSum : Integrable (fun t => ‖f t‖ ^ 2 + ‖g t‖ ^ 2) (volume.restrict W) :=
    hfSq.add hgSq
  have hBound := hSum.const_mul (1 / 2 : ℝ)
  apply hBound.mono' (hf.inner (𝕜 := ℝ) hg).aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]
    calc
      |⟪f t, g t⟫_ℝ| ≤ ‖f t‖ * ‖g t‖ := abs_real_inner_le_norm _ _
      _ ≤ (1 / 2 : ℝ) * (‖f t‖ ^ 2 + ‖g t‖ ^ 2) := by
        nlinarith only [sq_nonneg (‖f t‖ - ‖g t‖)]

/-- The signed cylinder energy on the square-integrable half-line carries the entry trace. -/
theorem the_same_signed_scalar_cylinder_has_its_actual_square_integrable_tail_energy :
    ExpectedWholeB2476.{u} := by
  intro Y instY νY H L a aDt R RDt div entry gap _hPositive ha hR haDt hDiv hGreen hGap
    W haSq haDtSq hRSq hDivSq trace cross e q spatialPlusTime
  have haCont : Continuous a := continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt
  have hRCont : Continuous R := continuous_iff_continuousAt.mpr fun t => (hR t).continuousAt
  have hTraceInt : IntegrableOn trace W :=
    integrableOn_real_inner_of_integrableOn_norm_sq haCont hRCont haSq hRSq
  have hCrossInt : IntegrableOn cross W :=
    integrableOn_real_inner_of_integrableOn_norm_sq haDt hRCont haDtSq hRSq
  have hTwiceCrossInt : IntegrableOn (fun t => 2 * cross t) W := hCrossInt.const_mul 2
  have hTraceDeriv (t : ℝ) (ht : t ∈ Ici entry) : HasDerivAt trace (2 * cross t) t := by
    have hInner := (ha t).inner ℝ (hR t)
    rw [hGreen t ht, ← two_mul] at hInner
    exact hInner
  have hTraceLimit : Tendsto trace atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht => hTraceDeriv t (Ioi_subset_Ici_self ht)) hTwiceCrossInt hTraceInt
  have hFTC : (∫ t in W, 2 * cross t) = 0 - trace entry :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hTraceDeriv hTwiceCrossInt hTraceLimit
  have hCrossIntegral : (∫ t in W, cross t) = -(trace entry) / 2 := by
    rw [integral_const_mul] at hFTC
    linarith only [hFTC]

  have hEnergyInt : IntegrableOn e W := haSq.const_mul 2
  have hSpatialPlusTimeInt : IntegrableOn spatialPlusTime W := (haDtSq.add hRSq).add hDivSq
  have hQExpansion : q = fun t => spatialPlusTime t - 2 * cross t := by
    funext t
    dsimp [q, spatialPlusTime, cross]
    rw [norm_sub_sq_real]
    ring
  have hQInt : IntegrableOn q W := hQExpansion ▸ hSpatialPlusTimeInt.sub hTwiceCrossInt
  have hQIntegral : (∫ t in W, q t) = (∫ t in W, spatialPlusTime t) + trace entry := by
    rw [hQExpansion, integral_sub hSpatialPlusTimeInt hTwiceCrossInt, integral_const_mul,
      hCrossIntegral]
    ring

  have hGapInt : IntegrableOn (fun t => gap * ‖a t‖ ^ 2) W := haSq.const_mul gap
  have hIntegratedGap :
      (∫ t in W, gap * ‖a t‖ ^ 2) ≤ ∫ t in W, spatialPlusTime t := by
    apply setIntegral_mono_on hGapInt hSpatialPlusTimeInt measurableSet_Ioi
    intro t ht
    calc
      gap * ‖a t‖ ^ 2 ≤ ‖R t‖ ^ 2 + ‖div t‖ ^ 2 := hGap t ht
      _ ≤ spatialPlusTime t := by
        dsimp [spatialPlusTime]
        linarith only [sq_nonneg ‖aDt t‖]
  have hEnergyGap : (gap / 2) * (∫ t in W, e t) ≤ (∫ t in W, q t) - trace entry := by
    change (gap / 2) * (∫ t in W, 2 * ‖a t‖ ^ 2) ≤ _
    rw [integral_const_mul] at hIntegratedGap
    rw [integral_const_mul]
    rw [hQIntegral, add_sub_cancel_right]
    calc
      (gap / 2) * (2 * (∫ t in W, ‖a t‖ ^ 2)) =
          gap * (∫ t in W, ‖a t‖ ^ 2) := by ring
      _ ≤ _ := hIntegratedGap
  refine ⟨hTraceInt, hCrossInt, hEnergyInt, hQInt, hSpatialPlusTimeInt, hTraceLimit,
    hCrossIntegral, hQIntegral, hEnergyGap, ?_⟩
  intro hEntryZero
  exact ⟨by simpa only [hEntryZero, neg_zero, zero_div] using hCrossIntegral,
    by simpa only [hEntryZero, add_zero] using hQIntegral,
    by simpa only [hEntryZero, sub_zero] using hEnergyGap⟩





end KnotHolonomy.ProofExecution20261113.OriginalSignedScalarCylinderHasItsActualSquareIntegrableTailEnergy
