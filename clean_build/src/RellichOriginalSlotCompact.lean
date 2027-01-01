import RellichOriginalWeightedSlot
import RellichCompactTransport
import KnotHolonomy.ContractRevision20261020.NativeBesselLocalizedRellich

/-! The compact low/high-frequency synthesis is identified with every
literal original weak derivative slot, in arbitrary dimension and order.
It therefore applies unchanged in dimensions 3 and 4 and every finite m. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open KnotHolonomy.ContractRevision20261020.NativeRellich
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open P038.FourierWeakJetCharacterization
namespace P038.RellichOriginalWeightedSlot

/-- This is the actual local scalar readout of an original ordered weak slot. -/
def restrictedSlot {d r m : ℕ} (K : Set (NativeE d)) (hK : IsCompact K)
    (a : JetIndex d m) (j : Fin r) :
    SchwartzGraphCompletion d r (m+1) →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume K) :=
  (nativeLpSubsetRestriction K hK.measurableSet).comp
    (((coordinate j).compLpL 2 volume).comp (completedWeakSlot d r (m+1) (liftIndex a)))

theorem besselSymbol_weight_one (d : ℕ) (ξ : NativeE d) :
    nativeBesselInclusionSymbol 1 0 ξ * (positiveWeight d 1 ξ : ℂ) = 1 := by
  simp only [nativeBesselInclusionSymbol,positiveWeight,pow_one]
  rw [show ((0 : ℝ)-1)/2 = -(1/2 : ℝ) by ring,
    Real.rpow_neg (show (0 : ℝ) ≤ 1+‖ξ‖^2 by positivity),← Real.sqrt_eq_rpow]
  rw [← Complex.ofReal_mul,inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),Complex.ofReal_one]

/-- The compact native Bessel synthesis cancels exactly the original E10
positive weight; the result is the unchanged original scalar weak slot. -/
theorem localizedSynthesis_original_slot {d r m : ℕ} (K : Set (NativeE d)) (hK : IsCompact K)
    (a : JetIndex d m) (j : Fin r) (u : SchwartzGraphCompletion d r (m+1)) :
    nativeLocalizedBesselSynthesis K hK (weightedSlotCLM a j u) = restrictedSlot K hK a j u := by
  let g : NativeE d → ℂ := nativeBesselInclusionSymbol 1 0
  have hgc : Continuous g := by
    unfold g nativeBesselInclusionSymbol
    have hb : Continuous (fun ξ : NativeE d => (1:ℝ) + ‖ξ‖^2) := continuous_const.add (continuous_norm.pow 2)
    exact Complex.continuous_ofReal.comp (hb.rpow_const (fun ξ => Or.inl (ne_of_gt (by positivity))))
  have hgb : ∀ ξ, ‖g ξ‖ ≤ 1 := by
    intro ξ
    have hp : 0 < positiveWeight d 1 ξ := by unfold positiveWeight; positivity
    have he := besselSymbol_weight_one d ξ
    have hw : 1 ≤ positiveWeight d 1 ξ := by
      simp only [positiveWeight,pow_one]
      exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖ξ‖])
    have hwz : (positiveWeight d 1 ξ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hp
    have hz : g ξ = (positiveWeight d 1 ξ : ℂ)⁻¹ := by
      calc
        g ξ = g ξ * ((positiveWeight d 1 ξ : ℂ) * (positiveWeight d 1 ξ : ℂ)⁻¹) := by rw [mul_inv_cancel₀ hwz,mul_one]
        _ = (g ξ * (positiveWeight d 1 ξ : ℂ)) * (positiveWeight d 1 ξ : ℂ)⁻¹ := (mul_assoc _ _ _).symm
        _ = _ := by rw [he,one_mul]
    rw [hz,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact inv_le_one_of_one_le₀ hw
  have hm : MemLp g ⊤ (volume : Measure (NativeE d)) :=
    memLp_top_of_bound hgc.aestronglyMeasurable 1 (Eventually.of_forall hgb)
  have hmul : (hm.toLp g) • weightedSlotCLM a j u =
      coordinateFourier j (completedWeakSlot d r (m+1) (liftIndex a) u) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp g) (weightedSlotCLM a j u),
      hm.coeFn_toLp,weightedSlot_ae a j u] with ξ hMul hG hW
    change ((hm.toLp g) • weightedSlotCLM a j u : ScalarSpectrum d) ξ = _
    rw [hMul]
    change ((hm.toLp g : Lp ℂ ⊤ (volume : Measure (NativeE d))) ξ) * (weightedSlotCLM a j u ξ) = _
    rw [hG]
    change g ξ * weightedSlotRaw a j u ξ = _
    rw [hW,weightedCoordinate,← mul_assoc,besselSymbol_weight_one,one_mul]
  change nativeLpSubsetRestriction K hK.measurableSet
      ((Lp.fourierTransformₗᵢ (NativeE d) ℂ).symm ((hm.toLp g) • weightedSlotCLM a j u)) = _
  rw [hmul]
  change nativeLpSubsetRestriction K hK.measurableSet
      ((Lp.fourierTransformₗᵢ (NativeE d) ℂ).symm
        ((Lp.fourierTransformₗᵢ (NativeE d) ℂ)
          ((coordinate j).compLpL 2 volume (completedWeakSlot d r (m+1) (liftIndex a) u)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem restrictedSlot_isCompact {d r m : ℕ} (K : Set (NativeE d)) (hK : IsCompact K)
    (a : JetIndex d m) (j : Fin r) : IsCompactOperator (restrictedSlot K hK a j) := by
  have he : restrictedSlot K hK a j = (nativeLocalizedBesselSynthesis K hK).comp (weightedSlotCLM a j) := by
    apply ContinuousLinearMap.ext
    intro u
    exact (localizedSynthesis_original_slot K hK a j u).symm
  rw [he]
  exact (nativeLocalizedBesselSynthesis_isCompact K hK).comp_clm (weightedSlotCLM a j)

/-- All actual ordered slots are compact simultaneously, for every finite
order. This includes repeated derivative words without quotienting them. -/
def restrictedFiniteJet (d r m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K) :
    SchwartzGraphCompletion d r (m+1) →L[ℝ]
      ((JetIndex d m × Fin r) → Lp ℂ 2 (nativeCompactSubsetVolume K)) :=
  ContinuousLinearMap.pi fun p => restrictedSlot K hK p.1 p.2

theorem restrictedFiniteJet_isCompact (d r m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K) :
    IsCompactOperator (restrictedFiniteJet d r m K hK) :=
  RellichCompactTransport.compact_pi _ _ (fun p => restrictedSlot_isCompact K hK p.1 p.2)

#print axioms localizedSynthesis_original_slot
#print axioms restrictedFiniteJet_isCompact
end P038.RellichOriginalWeightedSlot
