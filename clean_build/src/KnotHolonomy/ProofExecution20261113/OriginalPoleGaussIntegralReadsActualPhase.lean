import KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass
import KnotHolonomy.Family.DoubleTwistCanonicalPeripheral

noncomputable section
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Family
open DoubleTwistCutMeridians (positiveRepresentative)
open DoubleTwistCanonicalPeripheral
open DoubleTwistCutMeridianComparison (PuncturedClosedTube puncturedTubeMap basedHomotopyTransportOfEq)
open KnotExteriorPeripheralLoops (ComplementGroup complementMeridian torusDeckEquiv)
open KnotNormalTwoFrame (E2)
open KnotTubeMap (tubeMap tubeMap_zero tubeMap_contMDiff)
open KnotTubularNeighborhood (tubeRadius tubeRadius_pos)
open KnotBoundaryTorus (circleCoordinates circleCoordinates_norm circleCoordinates_contMDiff)
open KnotFramingCorrection
open KnotLongitudeKernel (integerMap_corrected_longitude)
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveClass)
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass

local notation "τ" => FundamentalGroup.fundamentalGroupMulEquivOfPath

namespace KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase

private theorem pole_omitted_by_small_actual_tube (K : Representative) (p : S3)
    (hK : ∀ z : Circle, K z ≠ p) :
    ∃ ε > (0 : ℝ), ∀ (z : Circle) (v : E2), ‖v‖ < ε → tubeMap K (z,v) ≠ p := by
  let U : Set (Circle × E2) := tubeMap K ⁻¹' ({p}ᶜ : Set S3)
  have hop : IsOpen U := isClosed_singleton.isOpen_compl.preimage (tubeMap_contMDiff K).continuous
  have hin : (univ : Set Circle) ×ˢ ({0} : Set E2) ⊆ U := by
    rintro ⟨z,v⟩ ⟨_,hv⟩
    change v = 0 at hv
    change tubeMap K (z,v) ≠ p
    rw [hv,tubeMap_zero]
    exact hK z
  obtain ⟨A,B,_,hB,hA,h0,hAB⟩ :=
    generalized_tube_lemma (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : E2))) hop hin
  obtain ⟨ε,hε,hsmall⟩ := Metric.isOpen_iff.mp hB 0 (h0 (by simp))
  exact ⟨ε,hε,fun z v hv =>
    hAB ⟨hA (mem_univ _), hsmall (by simpa [Metric.mem_ball,dist_zero_right] using hv)⟩⟩

private def phasePoint (K : Representative) (n : ℤ) (r : ℝ) (hr : 0 < r)
    (hR : r ≤ tubeRadius K) (z : Circle) : PuncturedClosedTube K :=
  ⟨⟨(z,r • circleCoordinates (z ^ (-n))), by
      change ‖r • circleCoordinates (z ^ (-n))‖ ≤ tubeRadius K
      simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hr] using hR⟩, by
    change r • circleCoordinates (z ^ (-n)) ≠ 0
    have hn : ‖r • circleCoordinates (z ^ (-n))‖ = r := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact norm_pos_iff.mp (hn.symm ▸ hr)⟩

private def phaseCurve (K : Representative) (n : ℤ) (r : ℝ) (hr : 0 < r)
    (hR : r ≤ tubeRadius K) : C(Circle, KnotComplement.Complement K) :=
  (puncturedTubeMap K).comp
    ⟨fun z => phasePoint K n r hr hR z, by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      have hz : Continuous (fun x : Circle => circleCoordinates (x ^ (-n))) :=
        circleCoordinates_contMDiff.continuous.comp (continuous_zpow (-n))
      exact continuous_id.prodMk ((continuous_const : Continuous (fun _ : Circle => r)).smul hz)⟩

private theorem phase_smooth (K : Representative) (n : ℤ) (r : ℝ) (hr : 0 < r)
    (hR : r ≤ tubeRadius K) :
    ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (phaseCurve K n r hr hR z : S3)) := by
  change ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z : Circle => tubeMap K (z,r • circleCoordinates (z ^ (-n))))
  have hz := circleCoordinates_contMDiff.comp (circle_zpow_contMDiff (-n))
  have hscale : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (fun v : E2 => r • v) :=
    (r • ContinuousLinearMap.id ℝ E2).contMDiff
  exact (tubeMap_contMDiff K).comp (contMDiff_id.prodMk (hscale.comp hz))

private abbrev radiusAt (K : Representative) (r : ℝ) (t : unitInterval) : ℝ :=
  r + (1 - (t : ℝ)) * (tubeRadius K - r)

private theorem radiusAt_pos (K : Representative) (r : ℝ) (hr : 0 < r)
    (hR : r ≤ tubeRadius K) (t : unitInterval) :
    0 < radiusAt K r t :=
  lt_of_lt_of_le hr (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hR)))

private theorem radiusAt_le (K : Representative) (r : ℝ)
    (hR : r ≤ tubeRadius K) (t : unitInterval) :
    radiusAt K r t ≤ tubeRadius K := by
  have h := mul_le_of_le_one_left (sub_nonneg.mpr hR) (sub_le_self (1:ℝ) t.2.1)
  change r + (1 - (t : ℝ)) * (tubeRadius K - r) ≤ tubeRadius K
  linarith

/-- The base track is the fixed normal ray from the original boundary point
to the smaller graph, not a new phase convention or a path in the chart. -/
private def shrinkPhase (K : Representative) (n : ℤ) (r : ℝ) (hr : 0 < r)
    (hR : r ≤ tubeRadius K) :
    (correctedComplementMap K n).Homotopy (phaseCurve K n r hr hR) where
  toFun x := puncturedTubeMap K
    (phasePoint K n (radiusAt K r x.1) (radiusAt_pos K r hr hR x.1) (radiusAt_le K r hR x.1) x.2)
  continuous_toFun := by
    apply (puncturedTubeMap K).continuous.comp
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have ht : Continuous (fun x : unitInterval × Circle => (x.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hrad : Continuous (fun x : unitInterval × Circle => radiusAt K r x.1) :=
      continuous_const.add ((continuous_const.sub ht).mul continuous_const)
    exact continuous_snd.prodMk (hrad.smul
      (circleCoordinates_contMDiff.continuous.comp ((continuous_zpow (-n)).comp continuous_snd)))
  map_zero_left z := by
    apply Subtype.ext
    change tubeMap K (z,radiusAt K r 0 • circleCoordinates (z ^ (-n))) =
      tubeMap K (z,tubeRadius K • circleCoordinates (z ^ (-n)))
    have he : radiusAt K r 0 = tubeRadius K := by simp [radiusAt]
    rw [he]
  map_one_left z := by
    apply Subtype.ext
    change tubeMap K (z,radiusAt K r 1 • circleCoordinates (z ^ (-n))) =
      tubeMap K (z,r • circleCoordinates (z ^ (-n)))
    have he : radiusAt K r 1 = r := by simp [radiusAt]
    rw [he]

/-- Every integer phase in the genuine positive tube has its exact period,
with one common nonzero scale. Zero detects the actual preferred boundary
class. No disk-normal phase or analytic zero from another chart is assumed. -/
theorem actual_integer_phase_graph_gauss_integral_detects_preferred_class :
  ∀ (m : ℕ) (p : S3) (_hp : ∀ z : Circle, positiveRepresentative m z ≠ p),
    let K := positiveRepresentative m
    let X := KnotComplement.Complement K
    let a : X := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    ∃ k : ℝ, k ≠ 0 ∧ ∃ ε > 0, ε ≤ tubeRadius K ∧
    ∀ (n : ℤ) (r : ℝ), 0 < r → r < ε →
      ∃ (J : C(Circle, X)) (w : Path a (J 1)),
        ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (J z : S3)) ∧
        (∀ z : Circle, (J z : S3) = tubeMap K (z,r • circleCoordinates (z ^ (-n)))) ∧
        (∀ z : Circle, (J z : S3) ≠ p) ∧
        (∀ t : unitInterval, (w t : S3) =
          tubeMap K (1,(r+(1-(t : ℝ))*(tubeRadius K-r)) • circleCoordinates 1)) ∧
        (τ w).symm (FundamentalGroup.map J 1 positiveClass) = correctedComplementLongitude K n ∧
        let val := orderedPoleGaussIntegral K p (fun z => (J z : S3))
        val = k * ((correctionInteger m - n : ℤ) : ℝ) ∧
        (val = 0 ↔ correctedTorusClass n = preferredBoundaryClass m) := by
  intro m p hp
  let K := positiveRepresentative m
  let X := KnotComplement.Complement K
  let a : X := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
  obtain ⟨A,hnz,hfactor,hread⟩ := actual_positive_double_twist_gauss_integral_reads_its_integer_class m p hp
  let k := (A (complementMeridian K)).toAdd
  obtain ⟨δ,hδ,havoid⟩ := pole_omitted_by_small_actual_tube K p hp
  let ε := min δ (tubeRadius K)
  refine ⟨k,hnz,ε,lt_min hδ (tubeRadius_pos K),min_le_right _ _,?_⟩
  intro n r hr hrε
  have hR : r ≤ tubeRadius K := hrε.le.trans (min_le_right _ _)
  let J := phaseCurve K n r hr hR
  have hJ := phase_smooth K n r hr hR
  have hJp (z : Circle) : (J z : S3) ≠ p := by
    change tubeMap K (z,r • circleCoordinates (z ^ (-n))) ≠ p
    apply havoid
    have hd : r < δ := hrε.trans_le (min_le_left _ _)
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hr] using hd
  let H := shrinkPhase K n r hr hR
  let w : Path a (J 1) := (H.evalAt 1).cast (correctedComplementMap_base K n).symm rfl
  have htransport : τ w (correctedComplementLongitude K n) = FundamentalGroup.map J 1 positiveClass := by
    have hh := basedHomotopyTransportOfEq H 1 (correctedComplementMap_base K n) (rfl : J 1 = J 1) positiveClass
    rw [correctedComplementMap_class, FundamentalGroup.mapOfEq_apply,
      Path.Homotopic.Quotient.cast_rfl_rfl] at hh
    exact hh
  have hclass : (τ w).symm (FundamentalGroup.map J 1 positiveClass) = correctedComplementLongitude K n :=
    (MulEquiv.symm_apply_eq (τ w)).2 htransport.symm
  refine ⟨J,w,hJ,fun _ => rfl,hJp,?_,hclass,?_⟩
  · intro t
    change tubeMap K (1,radiusAt K r t • circleCoordinates ((1 : Circle) ^ (-n))) = _
    rw [one_zpow]
  let g := correctedComplementLongitude K n
  let val := orderedPoleGaussIntegral K p (fun z => (J z : S3))
  have hInt : ((actualIntegerMap m g).toAdd : ℝ) = ((correctionInteger m - n : ℤ) : ℝ) := by
    have hh := congrArg Multiplicative.toAdd
      (integerMap_corrected_longitude K (actualIntegerMap m) (actualIntegerMap_meridian m) n)
    change (actualIntegerMap m g).toAdd = -n + correctionInteger m at hh
    rw [hh, sub_eq_add_neg, add_comm]
  have hval : val = k * ((correctionInteger m - n : ℤ) : ℝ) := by
    have e := hread J hJ hJp w
    rw [hclass] at e
    exact e.trans ((hfactor g).trans (congrArg (k * ·) hInt))
  refine ⟨hval,?_⟩
  change val = 0 ↔ correctedTorusClass n = preferredBoundaryClass m
  rw [hval]
  constructor
  · intro hz
    have hcast := (mul_eq_zero.mp hz).resolve_left hnz
    have hi : correctionInteger m - n = 0 := by exact_mod_cast hcast
    rw [show n = correctionInteger m from (sub_eq_zero.mp hi).symm]
    rfl
  · intro he
    have hd := congrArg (fun c => (torusDeckEquiv c).toAdd.1) he
    change (torusDeckEquiv (correctedTorusClass n)).toAdd.1 =
      (torusDeckEquiv (preferredBoundaryClass m)).toAdd.1 at hd
    rw [correctedTorusClass_deck, preferredBoundaryClass_deck] at hd
    change -n = -correctionInteger m at hd
    rw [neg_inj.mp hd, sub_self]
    simp

end KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase
