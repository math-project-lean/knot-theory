import KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFiniteDeck
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakAxisValuesKeepTheirActualDeckCovariance

def ExpectedWholeB2424 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    ∀ (c : Circle) (r : ℝ), 0 < r → r ≤ innerRadius K →
      let A := tubeArclengthSpatialChart K c
      let W := tubeArclengthSpatialRegion K c r
      let O := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.axisCoordinateRegion K (r / 2) c
      let ν := (volume : Measure E).restrict O
      let Φ := fun z : E => tubeMap K (tubeSourceCover n (A.symm z))
      IsOpen O → closure O ⊆ W →
      ∃ deck : CompatibleCover.deckSubgroup n → (E ≃ₗᵢ[ℝ] E),
        (∀ d z, deck d z = arclengthSpatialCoordinates
          ((arclengthSpatialCoordinates.symm z).1,
           CompatibleCover.normalRotation d.val (arclengthSpatialCoordinates.symm z).2)) ∧
        (∀ d, (deck d) ⁻¹' O = O ∧ MeasurePreserving (deck d) ν ν) ∧
        (∀ d z, Φ (deck d z) = Φ z) ∧
        (∀ d z, (A.symm z).2 = 0 → deck d z = z) ∧
        ∀ (off : ∀ z ∈ O, (A.symm z).2 ≠ 0 → Φ z ∉ range K)
          (v : Lp E 2 μ) (u : Lp E 2 ν),
          (∀ᵐ z ∂ν, ∀ (hz : z ∈ O) (hnz : (A.symm z).2 ≠ 0),
            let q : P := ⟨Φ z,off z hz hnz⟩
            let J := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse.comp
              ((mfderiv 𝓘(ℝ,E) (𝓡 3) Φ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
            ∀ i : Fin 3, u z i = ∑ j : Fin 3, v q j * g.tensor q (J (basis i)) (e q j)) →
          ∀ d, ∀ᵐ z ∂ν, ∀ w : E,
            (∑ i : Fin 3, u (deck d z) i * (deck d w) i) = ∑ i : Fin 3, u z i * w i

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
  (the_original_end_axis_cover_has_its_actual_flat_arclength_geometry)
open OriginalEndConeHasItsActualFiniteRegularAndAxisCover (axisCoordinateRegion)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev NormalPlane := KnotHolonomy.Dots.SharedGeometry.E2
private abbrev P3 (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ

private def productRotation (c : Circle) : (ℝ × NormalPlane) ≃L[ℝ] (ℝ × NormalPlane) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (CompatibleCover.normalRotation c).toContinuousLinearEquiv

private def axisDeck (c : Circle) : E3 ≃ₗᵢ[ℝ] E3 := by
  let C := arclengthSpatialCoordinates
  let D := C.symm.trans ((productRotation c).trans C)
  refine ⟨D.toLinearEquiv, fun z => ?_⟩
  change ‖C (productRotation c (C.symm z))‖ = ‖z‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = (C.symm z).1 ^ 2 + ‖CompatibleCover.normalRotation c (C.symm z).2‖ ^ 2 :=
      arclengthSpatialCoordinates_norm_sq ((C.symm z).1,
        CompatibleCover.normalRotation c (C.symm z).2)
    _ = (C.symm z).1 ^ 2 + ‖(C.symm z).2‖ ^ 2 := by rw [CompatibleCover.normalRotation_norm]
    _ = ‖C (C.symm z)‖ ^ 2 := (arclengthSpatialCoordinates_norm_sq (C.symm z)).symm
    _ = _ := by rw [C.apply_symm_apply]

private theorem axis_deck_apply (c : Circle) (z : E3) :
    axisDeck c z = arclengthSpatialCoordinates ((arclengthSpatialCoordinates.symm z).1,
      CompatibleCover.normalRotation c (arclengthSpatialCoordinates.symm z).2) := rfl

private theorem deck_source_coordinates (d : Circle) (z : E3) :
    arclengthSpatialCoordinates.symm (axisDeck d z) =
      ((arclengthSpatialCoordinates.symm z).1,
        CompatibleCover.normalRotation d (arclengthSpatialCoordinates.symm z).2) := by
  rw [axis_deck_apply, ContinuousLinearEquiv.symm_apply_apply]

private theorem chart_inverse_coordinates (K : Representative) (c : Circle) (z : E3) :
    (tubeArclengthSpatialChart K c).symm z =
      ((tubeArclengthChart K c).symm (arclengthSpatialCoordinates.symm z).1,
        (arclengthSpatialCoordinates.symm z).2) := by
  rw [tubeArclengthSpatialChart_symm_apply, arclengthSpatialCoordinates_symm_apply]

private theorem chart_inverse_deck (K : Representative) (c d : Circle) (z : E3) :
    (tubeArclengthSpatialChart K c).symm (axisDeck d z) =
      (((tubeArclengthSpatialChart K c).symm z).1,
        CompatibleCover.normalRotation d ((tubeArclengthSpatialChart K c).symm z).2) := by
  nth_rw 1 [chart_inverse_coordinates]
  rw [deck_source_coordinates, chart_inverse_coordinates]

private theorem axis_coordinate_region_preimage (K : Representative) (c d : Circle) (r : ℝ) :
    axisDeck d ⁻¹' axisCoordinateRegion K r c = axisCoordinateRegion K r c := by
  ext z
  simp only [mem_preimage, axisCoordinateRegion, tubeArclengthSpatialRegion, mem_inter_iff,
    Set.mem_prod, deck_source_coordinates, Metric.mem_ball, dist_zero_right,
    CompatibleCover.normalRotation_norm]
  have hFirst := congrArg Prod.fst (chart_inverse_deck K c d z)
  rw [hFirst]

private theorem axis_deck_preserves_restrict (K : Representative) (c d : Circle) (r : ℝ)
    (hO : IsOpen (axisCoordinateRegion K r c)) :
    MeasurePreserving (axisDeck d) ((volume : Measure E3).restrict (axisCoordinateRegion K r c))
      ((volume : Measure E3).restrict (axisCoordinateRegion K r c)) := by
  let O := axisCoordinateRegion K r c
  let D := axisDeck d
  have hRestrict : D ⁻¹' O = O := axis_coordinate_region_preimage K c d r
  have hVol : MeasurePreserving D (volume : Measure E3) volume := D.measurePreserving
  refine ⟨hVol.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hVol.measurable hs, Measure.restrict_apply (hVol.measurable hs),
    Measure.restrict_apply hs]
  calc
    _ = (volume : Measure E3) (D ⁻¹' (s ∩ O)) := by rw [preimage_inter, hRestrict]
    _ = _ := by rw [← Measure.map_apply hVol.measurable (hs.inter hO.measurableSet), hVol.map_eq]

private abbrev axisCover (K : Representative) (n : ℕ) (c : Circle) (z : E3) : S3 :=
  tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm z))

private theorem axis_cover_deck (K : Representative) (n : ℕ) (c : Circle)
    (d : CompatibleCover.deckSubgroup n) (z : E3) :
    axisCover K n c (axisDeck d.val z) = axisCover K n c z := by
  change tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm (axisDeck d.val z))) =
    tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm z))
  rw [chart_inverse_deck]
  apply congrArg (tubeMap K)
  apply Prod.ext
  · rfl
  · exact CompatibleCover.coverMap_deck n d.val d.property _

private theorem axis_deck_fixes_axis (K : Representative) (c d : Circle) (z : E3)
    (hz : ((tubeArclengthSpatialChart K c).symm z).2 = 0) : axisDeck d z = z := by
  have hz' : (arclengthSpatialCoordinates.symm z).2 = 0 := by
    rw [chart_inverse_coordinates] at hz
    exact hz
  calc
    _ = arclengthSpatialCoordinates (arclengthSpatialCoordinates.symm z) := by
      rw [axis_deck_apply]
      apply congrArg arclengthSpatialCoordinates
      exact Prod.ext rfl (by rw [hz', map_zero])
    _ = _ := arclengthSpatialCoordinates.apply_symm_apply z

private def coordinateDerivative (K : Representative) (Φ : E3 → S3) (z : E3)
    (hz : Φ z ∉ range K) : E3 →L[ℝ] TangentSpace (𝓡 3) (⟨Φ z,hz⟩ : P3 K) :=
  (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P3 K → S3) ⟨Φ z,hz⟩).inverse.comp
    ((mfderiv 𝓘(ℝ,E3) (𝓡 3) Φ z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

private theorem cover_derivative_deck {Φ : E3 → S3} {D : E3 ≃ₗᵢ[ℝ] E3}
    (hΦ : Φ ∘ D = Φ) {z : E3}
    (hSmooth : ContMDiffAt 𝓘(ℝ,E3) (𝓡 3) ∞ Φ (D z)) (w : E3) :
    @Eq E3
      (mfderiv 𝓘(ℝ,E3) (𝓡 3) Φ (D z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (D z)).symm (D w)))
      (mfderiv 𝓘(ℝ,E3) (𝓡 3) Φ z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)) := by
  let L := D.toContinuousLinearEquiv.toContinuousLinearMap
  have hF : HasFDerivAt D L z := L.hasFDerivAt
  have hD : MDifferentiableAt 𝓘(ℝ,E3) 𝓘(ℝ,E3) D z :=
    hF.differentiableAt.mdifferentiableAt
  have hMD : mfderiv 𝓘(ℝ,E3) 𝓘(ℝ,E3) D z =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (D z)).symm ∘L L ∘L
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z) := by
    rw [mfderiv_eq_fderiv, hF.fderiv]
  have hChain := mfderiv_comp z (hSmooth.mdifferentiableAt (by simp)) hD
  rw [hΦ, hMD] at hChain
  have hAt := DFunLike.congr_fun hChain ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)
  change (mfderiv 𝓘(ℝ,E3) (𝓡 3) Φ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) : E3) =
    mfderiv 𝓘(ℝ,E3) (𝓡 3) Φ (D z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (D z)).symm
      (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)))) at hAt
  rw [ContinuousLinearEquiv.apply_symm_apply] at hAt
  exact hAt.symm

private def inclusionInverseApply (K : Representative) (q : P3 K) (w : E3) : E3 :=
  (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P3 K → S3) q).inverse w

private theorem coordinate_derivative_deck (K : Representative) {Φ : E3 → S3}
    {D : E3 ≃ₗᵢ[ℝ] E3} (hΦ : Φ ∘ D = Φ) {z : E3}
    (hSmooth : ContMDiffAt 𝓘(ℝ,E3) (𝓡 3) ∞ Φ (D z))
    (hz : Φ z ∉ range K) (hDz : Φ (D z) ∉ range K) (w : E3) :
    @Eq E3 (coordinateDerivative K Φ (D z) hDz (D w)) (coordinateDerivative K Φ z hz w) := by
  let q : P3 K := ⟨Φ z,hz⟩
  let q' : P3 K := ⟨Φ (D z),hDz⟩
  have hQ : q' = q := Subtype.ext (congrFun hΦ z)
  change inclusionInverseApply K q'
      (mfderiv 𝓘(ℝ,E3) (𝓡 3) Φ (D z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (D z)).symm (D w))) =
    inclusionInverseApply K q
      (mfderiv 𝓘(ℝ,E3) (𝓡 3) Φ z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w))
  rw [hQ, cover_derivative_deck hΦ hSmooth]

private def physicalCovector (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (v : P3 K → E3) (q : P3 K) : TangentSpace (𝓡 3) q →L[ℝ] ℝ :=
  ∑ j : Fin 3, v q j • (BoundaryConeMetric.metric K (n : ℝ) hn).tensor q
    (patchedConeFrame K (n : ℝ) 1 q j)

private theorem physical_covector_apply (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (v : P3 K → E3) (q : P3 K) (w : TangentSpace (𝓡 3) q) :
    physicalCovector K n hn v q w = ∑ j : Fin 3, v q j *
      (BoundaryConeMetric.metric K (n : ℝ) hn).tensor q w (patchedConeFrame K (n : ℝ) 1 q j) := by
  simp only [physicalCovector, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => v q j * t)
    ((BoundaryConeMetric.metric K (n : ℝ) hn).symmetric q (patchedConeFrame K (n : ℝ) 1 q j) w))

private theorem covector_eval_basis (a : E3 →L[ℝ] ℝ) (w : E3) :
    (∑ i : Fin 3, a (basis3 i) * w i) = a w := by
  have h : (∑ i : Fin 3, w i • basis3 i) = w := by
    simpa only [EuclideanSpace.basisFun_repr] using basis3.sum_repr w
  calc
    _ = ∑ i : Fin 3, w i * a (basis3 i) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = a (∑ i : Fin 3, w i • basis3 i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := congrArg a h

set_option maxHeartbeats 11000000 in
theorem original_weak_axis_values_keep_their_actual_deck_covariance :
    ExpectedWholeB2424 := by
  intro K n hn hnR P E μ g e basis c r hr hInner A W O ν Φ hO hOW
  let D (d : CompatibleCover.deckSubgroup n) : E ≃ₗᵢ[ℝ] E := axisDeck d.val
  have hPres (d : CompatibleCover.deckSubgroup n) :
      D d ⁻¹' O = O ∧ MeasurePreserving (D d) ν ν :=
    ⟨axis_coordinate_region_preimage K c d.val (r / 2),
      axis_deck_preserves_restrict K c d.val (r / 2) hO⟩
  have hCover (d : CompatibleCover.deckSubgroup n) (z : E) : Φ (D d z) = Φ z :=
    axis_cover_deck K n c d z
  refine ⟨D, fun d z => axis_deck_apply d.val z, hPres, hCover,
    fun d z hz => axis_deck_fixes_axis K c d.val z hz, ?_⟩
  intro off v u hRead d
  let Up := W ∩ {z : E | (A.symm z).2 ≠ 0}
  obtain ⟨_, hUp, _, hSmooth, _, _, hOffAxis, _⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry K n hn hnR c r hr hInner
  have hOW' : O ⊆ W := subset_closure.trans hOW
  have hUpAeW : ∀ᵐ z ∂((volume : Measure E).restrict W), z ∈ Up := by
    rw [hOffAxis]
    exact ae_restrict_mem hUp.measurableSet
  have hUpAe : ∀ᵐ z ∂ν, z ∈ Up :=
    ae_mono (Measure.restrict_mono hOW' le_rfl) hUpAeW
  have hOae : ∀ᵐ z ∂ν, z ∈ O := ae_restrict_mem hO.measurableSet
  have hReadLinear : ∀ᵐ z ∂ν, ∀ (hz : z ∈ O) (hnz : (A.symm z).2 ≠ 0) (w : E),
      (∑ i : Fin 3, u z i * w i) =
        physicalCovector K n hnR v ⟨Φ z,off z hz hnz⟩
          (coordinateDerivative K Φ z (off z hz hnz) w) := by
    filter_upwards [hRead] with z hReadAt
    intro hz hnz w
    let q : P := ⟨Φ z,off z hz hnz⟩
    let J := coordinateDerivative K Φ z (off z hz hnz)
    let L := (physicalCovector K n hnR v q).comp J
    have hL (i : Fin 3) : u z i = L (basis i) := by
      change u z i = physicalCovector K n hnR v q (J (basis i))
      rw [physical_covector_apply]
      exact hReadAt hz hnz i
    calc
      _ = ∑ i : Fin 3, L (basis i) * w i :=
        Finset.sum_congr rfl (fun i _ => congrArg (fun t : ℝ => t * w i) (hL i))
      _ = _ := covector_eval_basis L w
  have hReadDeck := (hPres d).2.quasiMeasurePreserving.ae hReadLinear
  filter_upwards [hOae, hUpAe, hReadLinear, hReadDeck] with z hzO hzUp hzRead hDzRead
  intro w
  have hDzO : D d z ∈ O := by
    change z ∈ (D d) ⁻¹' O
    rw [(hPres d).1]
    exact hzO
  have hDzNormal : (A.symm (D d z)).2 ≠ 0 := by
    have hNormal := congrArg Prod.snd (chart_inverse_deck K c d.val z)
    change (A.symm (D d z)).2 = CompatibleCover.normalRotation d.val (A.symm z).2 at hNormal
    rw [hNormal]
    exact CompatibleCover.normalRotation_ne_zero d.val hzUp.2
  have hDzSmooth : ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ Φ (D d z) :=
    hSmooth (D d z) ⟨hOW' hDzO,hDzNormal⟩
  let hz := off z hzO hzUp.2
  let hDz := off (D d z) hDzO hDzNormal
  let q : P := ⟨Φ z,hz⟩
  let q' : P := ⟨Φ (D d z),hDz⟩
  have hQ : q' = q := Subtype.ext (hCover d z)
  have hEq : Φ ∘ D d = Φ := funext (hCover d)
  have hJ := coordinate_derivative_deck K hEq hDzSmooth hz hDz w
  calc
    _ = physicalCovector K n hnR v q' (coordinateDerivative K Φ (D d z) hDz (D d w)) :=
      hDzRead hDzO hDzNormal (D d w)
    _ = physicalCovector K n hnR v q' (coordinateDerivative K Φ z hz w) :=
      congrArg (fun t : E3 => physicalCovector K n hnR v q' t) hJ
    _ = physicalCovector K n hnR v q (coordinateDerivative K Φ z hz w) :=
      congrArg (fun p : P => physicalCovector K n hnR v p (coordinateDerivative K Φ z hz w)) hQ
    _ = _ := (hzRead hzO hzUp.2 w).symm

end KnotHolonomy.ProofExecution20261113.OriginalWeakAxisValuesKeepTheirActualDeckCovariance
