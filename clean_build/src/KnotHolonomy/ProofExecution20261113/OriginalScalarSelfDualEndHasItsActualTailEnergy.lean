import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualRowsHaveTheirActualIMSEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Set MeasureTheory
open scoped _root_.Topology BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndHasItsActualTailEnergy

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
universe u

def ExpectedSameProductCodifferentialRows : Prop :=
  let Two := Fin 4 → Fin 4 → ℝ
  ∀ (ξ : Two) (J : Fin 4 → Two),
    (∀ i j, ξ j i = -ξ i j) →
    (∀ i : Fin 6, ξ (pairFirst i) (pairSecond i) =
      ξ (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i))) →
    (∀ k i j, J k j i = -J k i j) →
    (∀ (k : Fin 4) (i : Fin 6), J k (pairFirst i) (pairSecond i) =
      J k (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i))) →
    let a := fun i : Fin 3 => ξ 0 i.succ
    let aDt := fun i : Fin 3 => J 0 0 i.succ
    let yJet := fun j i : Fin 3 => J j.succ 0 i.succ
    let rot : Fin 3 → ℝ := ![yJet 1 2 - yJet 2 1, yJet 2 0 - yJet 0 2, yJet 0 1 - yJet 1 0]
    let div := -(∑ i : Fin 3, yJet i i)
    let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
    δ 0 = -div ∧
    (∀ i : Fin 3, δ i.succ = -(aDt i - rot i)) ∧
    (∑ i : Fin 6, (ξ (pairFirst i) (pairSecond i)) ^ 2) = 2 * (∑ i : Fin 3, (a i) ^ 2) ∧
    (∑ i : Fin 4, (δ i) ^ 2) = (∑ i : Fin 3, (aDt i - rot i) ^ 2) + div ^ 2

def ExpectedSameTailEnergyAndGap : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] (νY : Measure Y),
    let H := Lp (EuclideanSpace ℝ (Fin 3)) 2 νY
    let L := Lp ℝ 2 νY
    ∀ (a aDt rot rotDt : ℝ → H) (div : ℝ → L)
      (entry lo hi gap : ℝ), entry < lo → lo < hi → 0 < gap →
      (∀ t, HasDerivAt a (aDt t) t) → (∀ t, HasDerivAt rot (rotDt t) t) →
      Continuous aDt → Continuous div →
      (∀ t, ⟪a t, rotDt t⟫_ℝ = ⟪aDt t, rot t⟫_ℝ) →
      (∀ t, t ∉ Ioo lo hi → a t = 0 ∧ aDt t = 0 ∧ rot t = 0 ∧ div t = 0) →
      (∀ t, gap * ‖a t‖ ^ 2 ≤ ‖rot t‖ ^ 2 + ‖div t‖ ^ 2) →
      let endTimes := Ioi entry
      let e := fun t => 2 * ‖a t‖ ^ 2
      let q := fun t => ‖aDt t - rot t‖ ^ 2 + ‖div t‖ ^ 2
      let spatialPlusTime := fun t => ‖aDt t‖ ^ 2 + ‖rot t‖ ^ 2 + ‖div t‖ ^ 2
      IntegrableOn e endTimes ∧ IntegrableOn q endTimes ∧ IntegrableOn spatialPlusTime endTimes ∧
      (∫ t in endTimes, ⟪aDt t, rot t⟫_ℝ) = 0 ∧
      (∫ t in endTimes, q t) = (∫ t in endTimes, spatialPlusTime t) ∧
      (gap / 2) * (∫ t in endTimes, e t) ≤ ∫ t in endTimes, q t

set_option maxHeartbeats 1600000

open KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualRowsHaveTheirActualIMSEnergy
  (the_original_self_dual_coefficients_have_their_actual_contraction_norm)

theorem the_same_self_dual_product_jet_has_its_actual_codifferential_rows :
    ExpectedSameProductCodifferentialRows := by
  intro ξ J skew selfDual jetSkew jetSelfDual
  let a := fun i : Fin 3 => ξ 0 i.succ
  let aDt := fun i : Fin 3 => J 0 0 i.succ
  let yJet := fun j i : Fin 3 => J j.succ 0 i.succ
  let rot : Fin 3 → ℝ := ![yJet 1 2 - yJet 2 1, yJet 2 0 - yJet 0 2, yJet 0 1 - yJet 1 0]
  let div := -(∑ i : Fin 3, yJet i i)
  let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
  have diagonal (k i : Fin 4) : J k i i = 0 := by linarith [jetSkew k i i]
  have pair23 (k : Fin 4) : J k 2 3 = J k 0 1 := (jetSelfDual k 0).symm
  have pair31 (k : Fin 4) : J k 3 1 = J k 0 2 := (jetSelfDual k 1).symm
  have pair12 (k : Fin 4) : J k 1 2 = J k 0 3 := (jetSelfDual k 2).symm
  have normal : δ 0 = -div := by
    change -(∑ j : Fin 4, J j j 0) = -(-(∑ i : Fin 3, J i.succ 0 i.succ))
    rw [Fin.sum_univ_four, Fin.sum_univ_three, diagonal 0 0,
      jetSkew 1 0 1, jetSkew 2 0 2, jetSkew 3 0 3]
    simp only [show (0 : Fin 3).succ = 1 by rfl, show (1 : Fin 3).succ = 2 by rfl,
      show (2 : Fin 3).succ = 3 by rfl]
    ring
  have tangent (i : Fin 3) : δ i.succ = -(aDt i - rot i) := by
    fin_cases i
    · change -(∑ j : Fin 4, J j j 1) = -(J 0 0 1 - (J 2 0 3 - J 3 0 2))
      rw [Fin.sum_univ_four, diagonal 1 1, jetSkew 2 1 2, pair12 2, pair31 3]
      ring
    · change -(∑ j : Fin 4, J j j 2) = -(J 0 0 2 - (J 3 0 1 - J 1 0 3))
      rw [Fin.sum_univ_four, pair12 1, diagonal 2 2, jetSkew 3 2 3, pair23 3]
      ring
    · change -(∑ j : Fin 4, J j j 3) = -(J 0 0 3 - (J 1 0 2 - J 2 0 1))
      rw [Fin.sum_univ_four, jetSkew 1 3 1, pair31 1, pair23 2, diagonal 3 3]
      ring

  let e0 : Fin 4 → ℝ := fun j => if j = 0 then 1 else 0
  have contractTime (i : Fin 4) : (∑ j : Fin 4, e0 j * ξ j i) = ξ 0 i := by
    rw [Finset.sum_eq_single 0]
    · simp [e0]
    · intro j _ hj
      simp [e0, hj]
    · simp
  have unitTime : (∑ j : Fin 4, (e0 j) ^ 2) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [e0]
    · intro j _ hj
      simp [e0, hj]
    · simp
  have diagonalξ : ξ 0 0 = 0 := by linarith [skew 0 0]
  have timeNorm : (∑ i : Fin 4, (ξ 0 i) ^ 2) = ∑ i : Fin 3, (a i) ^ 2 := by
    rw [Fin.sum_univ_succ, diagonalξ]
    simp [a]
  have genuineContraction :=
    the_original_self_dual_coefficients_have_their_actual_contraction_norm ξ skew selfDual e0
  change (∑ i : Fin 4, (∑ j : Fin 4, e0 j * ξ j i) ^ 2) =
    (∑ j : Fin 4, (e0 j) ^ 2) * (∑ i : Fin 6, (ξ (pairFirst i) (pairSecond i)) ^ 2) / 2
    at genuineContraction
  simp_rw [contractTime] at genuineContraction
  rw [timeNorm, unitTime, one_mul] at genuineContraction
  have coefficientNorm :
      (∑ i : Fin 6, (ξ (pairFirst i) (pairSecond i)) ^ 2) = 2 * (∑ i : Fin 3, (a i) ^ 2) := by
    linarith
  have codifferentialNorm :
      (∑ i : Fin 4, (δ i) ^ 2) = (∑ i : Fin 3, (aDt i - rot i) ^ 2) + div ^ 2 := by
    rw [Fin.sum_univ_succ, normal]
    simp_rw [tangent, neg_sq]
    exact add_comm _ _
  exact ⟨normal, tangent, coefficientNorm, codifferentialNorm⟩

theorem the_same_scalar_self_dual_end_has_its_actual_tail_energy_and_gap :
    ExpectedSameTailEnergyAndGap.{u} := by
  intro Y _ νY H L a aDt rot rotDt div entry lo hi gap entryBefore lowBefore gapPositive
    hasDA hasDRot continuousADt continuousDiv symmetry bandSupport sliceGap
  let endTimes := Ioi entry
  let e := fun t => 2 * ‖a t‖ ^ 2
  let q := fun t => ‖aDt t - rot t‖ ^ 2 + ‖div t‖ ^ 2
  let spatialPlusTime := fun t => ‖aDt t‖ ^ 2 + ‖rot t‖ ^ 2 + ‖div t‖ ^ 2
  let cross := fun t => ⟪aDt t, rot t⟫_ℝ
  have continuousA : Continuous a :=
    continuous_iff_continuousAt.mpr fun t => (hasDA t).continuousAt
  have continuousRot : Continuous rot :=
    continuous_iff_continuousAt.mpr fun t => (hasDRot t).continuousAt
  have continuousCross : Continuous cross := continuousADt.inner continuousRot
  have continuousDoubleCross : Continuous (fun t => 2 * cross t) :=
    continuous_const.mul continuousCross
  have continuousEnergy : Continuous e := continuous_const.mul (continuousA.norm.pow 2)
  have continuousQ : Continuous q :=
    ((continuousADt.sub continuousRot).norm.pow 2).add (continuousDiv.norm.pow 2)
  have continuousSpatialPlusTime : Continuous spatialPlusTime :=
    ((continuousADt.norm.pow 2).add (continuousRot.norm.pow 2)).add (continuousDiv.norm.pow 2)

  have integrableOfBand (f : ℝ → ℝ) (hc : Continuous f)
      (zeroOutside : ∀ t, t ∉ Ioo lo hi → f t = 0) : Integrable f := by
    apply hc.integrable_of_hasCompactSupport
    change IsCompact (closure (Function.support f))
    have inClosedBand : Function.support f ⊆ Icc lo hi := by
      intro t ht
      change f t ≠ 0 at ht
      have htBand : t ∈ Ioo lo hi := by
        by_contra h
        exact ht (zeroOutside t h)
      exact ⟨htBand.1.le, htBand.2.le⟩
    exact (isCompact_Icc : IsCompact (Icc lo hi)).of_isClosed_subset isClosed_closure
      (closure_minimal inClosedBand isClosed_Icc)
  have energyIntegrable : IntegrableOn e endTimes :=
    (integrableOfBand e continuousEnergy fun t ht => by simp [e, (bandSupport t ht).1]).integrableOn
  have qIntegrable : IntegrableOn q endTimes :=
    (integrableOfBand q continuousQ fun t ht => by
      obtain ⟨_, haDt, hrot, hdiv⟩ := bandSupport t ht
      simp [q, haDt, hrot, hdiv]).integrableOn
  have spatialPlusTimeIntegrable : IntegrableOn spatialPlusTime endTimes :=
    (integrableOfBand spatialPlusTime continuousSpatialPlusTime fun t ht => by
      obtain ⟨_, haDt, hrot, hdiv⟩ := bandSupport t ht
      simp [spatialPlusTime, haDt, hrot, hdiv]).integrableOn
  have zeroWithRot (t : ℝ) {z : H} (hz : z = 0) : ⟪z, rot t⟫_ℝ = 0 := by
    subst z
    exact inner_zero_left (𝕜 := ℝ) (rot t)
  have doubleCrossZeroOutside (t : ℝ) (ht : t ∉ Ioo lo hi) : 2 * cross t = 0 := by
    change 2 * ⟪aDt t, rot t⟫_ℝ = 0
    rw [zeroWithRot t (bandSupport t ht).2.1, mul_zero]
  have doubleCrossIntegrable : IntegrableOn (fun t => 2 * cross t) endTimes :=
    (integrableOfBand _ continuousDoubleCross doubleCrossZeroOutside).integrableOn

  have crossDerivative (t : ℝ) :
      HasDerivAt (fun s => ⟪a s, rot s⟫_ℝ) (2 * cross t) t := by
    have derivative := (hasDA t).inner ℝ (hasDRot t)
    rwa [symmetry t, ← two_mul] at derivative
  have entryZero : a entry = 0 :=
    (bandSupport entry (fun h => (not_lt_of_ge entryBefore.le) h.1)).1
  have upperZero : a hi = 0 := (bandSupport hi (fun h => (lt_irrefl hi) h.2)).1
  have intervalCrossZero : (∫ t in entry..hi, 2 * cross t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => crossDerivative t)
      (continuousDoubleCross.intervalIntegrable entry hi)]
    rw [zeroWithRot hi upperZero, zeroWithRot entry entryZero, sub_self]
  have restrictCross :
      (∫ t in endTimes, 2 * cross t) = ∫ t in Ioc entry hi, 2 * cross t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun _ hx => hx.1
    · intro t ht
      exact doubleCrossZeroOutside t fun h => ht.2 ⟨entryBefore.trans h.1, h.2.le⟩
  have crossZero : (∫ t in endTimes, cross t) = 0 := by
    have doubleZero : (∫ t in endTimes, 2 * cross t) = 0 := by
      rw [restrictCross, ← intervalIntegral.integral_of_le (entryBefore.trans lowBefore).le]
      exact intervalCrossZero
    rw [integral_const_mul] at doubleZero
    linarith

  have squaredExpansion (t : ℝ) : q t = spatialPlusTime t - 2 * cross t := by
    dsimp [q, spatialPlusTime, cross]
    rw [norm_sub_sq_real]
    ring
  have integratedEnergy : (∫ t in endTimes, q t) = ∫ t in endTimes, spatialPlusTime t := by
    calc
      _ = ∫ t in endTimes, spatialPlusTime t - 2 * cross t :=
        integral_congr_ae (Filter.Eventually.of_forall squaredExpansion)
      _ = _ := by
        rw [integral_sub spatialPlusTimeIntegrable doubleCrossIntegrable,
          integral_const_mul, crossZero, mul_zero, sub_zero]
  have comparison (t : ℝ) : (gap / 2) * e t ≤ spatialPlusTime t := by
    have spatialGap := sliceGap t
    dsimp [e, spatialPlusTime]
    nlinarith [sq_nonneg ‖aDt t‖]
  have gapIntegrable : IntegrableOn (fun t => (gap / 2) * e t) endTimes :=
    energyIntegrable.const_mul (gap / 2)
  refine ⟨energyIntegrable, qIntegrable, spatialPlusTimeIntegrable, crossZero, integratedEnergy, ?_⟩
  calc
    _ = ∫ t in endTimes, (gap / 2) * e t := (integral_const_mul _ _).symm
    _ ≤ ∫ t in endTimes, spatialPlusTime t :=
      integral_mono gapIntegrable spatialPlusTimeIntegrable comparison
    _ = _ := integratedEnergy.symm

end KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndHasItsActualTailEnergy
