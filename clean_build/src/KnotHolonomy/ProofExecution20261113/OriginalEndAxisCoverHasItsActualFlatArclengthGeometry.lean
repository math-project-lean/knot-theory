import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredMetric
import KnotHolonomy.Dots.Development.SphereIntegration.RegularTubeCoverDegree
import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSpatialChart
import KnotHolonomy.FullContracts20261013.BoundaryConeMetric

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry

def ExpectedWholeB2363 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    ∀ (c : Circle) (R : ℝ), 0 < R → R ≤ innerRadius K →
      let A := tubeArclengthSpatialChart K c
      let W := tubeArclengthSpatialRegion K c R
      let V := complementTubeBall K R ∩ {q : P | (tubeInverse K q).1 ∈ tubeLongitudeArc c}
      let Φ : E → S3 := fun x => tubeMap K (tubeSourceCover n (A.symm x))
      let U := W ∩ {x : E | (A.symm x).2 ≠ 0}
      IsOpen W ∧ IsOpen U ∧
      (∀ x ∈ U, Φ x ∉ range K) ∧
      (∀ x ∈ U, ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ Φ x) ∧
      (∀ x ∈ U, ∀ hx : Φ x ∉ range K,
        let q : P := ⟨Φ x,hx⟩
        let incl := mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q
        let J := incl.inverse.comp ((mfderiv 𝓘(ℝ,E) (𝓡 3) Φ x).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
        Function.Bijective J ∧ ∀ u v : E, g.tensor q (J u) (J v) = ⟪u,v⟫_ℝ) ∧
      AEMeasurable Φ ((volume : Measure E).restrict W) ∧
      (volume : Measure E).restrict W = volume.restrict U ∧
      Measure.map Φ ((volume : Measure E).restrict W) =
        (n : ℝ≥0∞) • Measure.map (Subtype.val : P → S3) (μ.restrict V)

open KnotHolonomy.Family.KnotComplement
open Metric Module

set_option backward.isDefEq.respectTransparency false

attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

local notation "Spatial" => EuclideanSpace ℝ (Fin 3)

private theorem inner_radius_le_tube (K : Representative) :
    innerRadius K ≤ tubeRadius K :=
  (innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le

private theorem spatial_region_data (K : Representative) (c : Circle) {R : ℝ}
    {x : Spatial} (hx : x ∈ tubeArclengthSpatialRegion K c R) :
    x ∈ (tubeArclengthSpatialChart K c).target ∧
      ‖((tubeArclengthSpatialChart K c).symm x).2‖ < R := by
  change arclengthSpatialCoordinates.symm x ∈
    (tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R at hx
  rw [arclengthSpatialCoordinates_symm_apply] at hx
  rw [tubeArclengthSpatialChart_target, tubeArclengthSpatialChart_symm_apply]
  exact ⟨hx.1, mem_ball_zero_iff.mp hx.2⟩

private theorem actual_chart_inverse_isometry (K : Representative) (c : Circle) (x : Spatial)
    (hx : x ∈ (tubeArclengthSpatialChart K c).target)
    (hz : ((tubeArclengthSpatialChart K c).symm x).2 ≠ 0) :
    let A := tubeArclengthSpatialChart K c
    let z := A.symm x
    let L := (mfderiv 𝓘(ℝ, Spatial) sourceModel A.symm x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap
    ∀ u v : Spatial, tubeProductConeTensor K 1 z (L u) (L v) = ⟪u, v⟫_ℝ := by
  intro A z L
  have hs : z ∈ A.source := A.map_target hx
  have ha := (tubeArclengthSpatialChart_contMDiffAt K c hs).mdifferentiableAt (by simp)
  have hb := (tubeArclengthSpatialChart_symm_contMDiff K c).mdifferentiable (by simp)
  have he : (A.symm ∘ A) =ᶠ[𝓝 z] (id : Source → Source) :=
    by
      filter_upwards [A.open_source.mem_nhds hs] with y hy
      exact A.left_inv hy
  have hcomp := he.mfderiv_eq (I := sourceModel) (I' := sourceModel)
  rw [mfderiv_comp z (hb (A z)) ha, mfderiv_id] at hcomp
  have hframe (i : Fin 3) :
      L (EuclideanSpace.single i 1) = tubeCartesianSourceFrame K z i := by
    have hchart := tubeArclengthSpatialChart_frame K c hs i
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A z))
      (mfderiv sourceModel 𝓘(ℝ, Spatial) A z (tubeCartesianSourceFrame K z i)) = _ at hchart
    have hpoint : A z = x := A.right_inv hx
    have hc : mfderiv sourceModel 𝓘(ℝ, Spatial) A z (tubeCartesianSourceFrame K z i) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A z)).symm
          (EuclideanSpace.single i 1) :=
      (ContinuousLinearEquiv.eq_symm_apply _).mpr hchart
    have h := congrArg (fun f => f (tubeCartesianSourceFrame K z i)) hcomp
    change mfderiv 𝓘(ℝ, Spatial) sourceModel A.symm (A z)
      (mfderiv sourceModel 𝓘(ℝ, Spatial) A z (tubeCartesianSourceFrame K z i)) = _ at h
    rw [hc, hpoint] at h
    exact h
  have hpair (i j : Fin 3) :
      tubeProductConeTensor K 1 z (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1)) =
        ⟪(EuclideanSpace.single i 1 : Spatial), EuclideanSpace.single j 1⟫_ℝ := by
    rw [hframe, hframe]
    have hspeed := (tubeLongitudinalSpeed_pos K z.1).ne'
    change z.2 ≠ 0 at hz
    have hnormal (a b : E2) : NormalCone.metric 1 z.2 a b = ⟪a, b⟫_ℝ :=
      NormalCone.metric_one hz a b
    fin_cases i <;> fin_cases j <;>
      simp [tubeCartesianSourceFrame, tubeProductConeTensor_apply, hnormal,
        tubeLongitudeForm_angularDirection, EuclideanSpace.inner_single_left]
    field_simp [hspeed]
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let tensor := tubeProductConeTensor K 1 z
  have hrow (i : Fin 3) : (tensor (L (b i))).toLinearMap.comp L.toLinearMap =
      innerₗ Spatial (b i) := by
    apply b.ext
    intro j
    change tubeProductConeTensor K 1 z (L (b i)) (L (b j)) = ⟪b i, b j⟫_ℝ
    simpa only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using hpair i j
  intro u v
  let left : Spatial →ₗ[ℝ] ℝ :=
    { toFun := fun a => tensor (L a) (L v)
      map_add' := by
        intro a b
        simp only [map_add, add_apply]
      map_smul' := by
        intro a b
        simp only [map_smul, smul_apply, RingHom.id_apply] }
  let right : Spatial →ₗ[ℝ] ℝ := (innerₗ Spatial).flip v
  have hcol : left = right := by
    apply b.ext
    intro i
    exact DFunLike.congr_fun (hrow i) v
  exact DFunLike.congr_fun hcol u

private theorem actual_inclusion_invertible (K : Representative) (q : Complement K) :
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q).IsInvertible := by
  let L := mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q
  have hi : Injective L :=
    (TauCeti.SmoothEmbedding.ofOpens (I := 𝓡 3) (n := ∞) (complementOpen K)).isImmersion.mfderiv_injective
      (by simp) q
  exact ⟨(LinearMap.linearEquivOfInjective L.toLinearMap hi rfl).toContinuousLinearEquiv, rfl⟩

set_option maxHeartbeats 1200000 in
private theorem actual_cover_differential
    (K : Representative) (n : ℕ) (c : Circle) (x : Spatial)
    (y : nativeTubeSourceOpen K) (hy : (y : Source) = (tubeArclengthSpatialChart K c).symm x)
    (hΦ : tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm x)) ∉ range K) :
    let A := tubeArclengthSpatialChart K c
    let Φ : Spatial → S3 := fun a => tubeMap K (tubeSourceCover n (A.symm a))
    let q : Complement K := ⟨Φ x, hΦ⟩
    let incl := mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q
    let J := incl.inverse.comp ((mfderiv 𝓘(ℝ, Spatial) (𝓡 3) Φ x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let L := (mfderiv 𝓘(ℝ, Spatial) sourceModel A.symm x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap
    q = nativeTubeCoveredParam K n y ∧ ∀ u : Spatial,
      J u = mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) y
        ((nativeTubeSourceDerivativeEquiv K y).symm (L u)) := by
  intro A Φ q incl J L
  let G : Source → S3 := tubeMap K ∘ tubeSourceCover n
  let incS : nativeTubeSourceOpen K → Source := Subtype.val
  let incP : Complement K → S3 := Subtype.val
  have hq : q = nativeTubeCoveredParam K n y := by
    apply Subtype.ext
    change G (A.symm x) = G (y : Source)
    rw [hy]
  refine ⟨hq, ?_⟩
  have hG : MDifferentiableAt sourceModel (𝓡 3) G (y : Source) :=
    ((tubeMap_contMDiff K).contMDiffAt.comp (y : Source)
      (tubeSourceCover_contMDiffAt n y.property.2)).mdifferentiableAt (by simp)
  have hA := (tubeArclengthSpatialChart_symm_contMDiff K c).mdifferentiable (by simp)
  have hS : MDifferentiable sourceModel sourceModel incS :=
    (show ContMDiff sourceModel sourceModel ∞ incS from contMDiff_subtype_val).mdifferentiable (by simp)
  have hP : MDifferentiable (𝓡 3) (𝓡 3) incP :=
    (show ContMDiff (𝓡 3) (𝓡 3) ∞ incP from contMDiff_subtype_val).mdifferentiable (by simp)
  have hT := (nativeTubeCoveredParam_contMDiff K n).mdifferentiable (by simp)
  have he : G ∘ incS = incP ∘ nativeTubeCoveredParam K n := rfl
  have hd := mfderiv_congr (I := sourceModel) (I' := 𝓡 3) (x := y) he
  rw [mfderiv_comp y hG (hS y), mfderiv_comp y (hP _) (hT y)] at hd
  have hG' : MDifferentiableAt sourceModel (𝓡 3) G (A.symm x) := hy ▸ hG
  have hΦ' := mfderiv_comp x hG' (hA x)
  change mfderiv 𝓘(ℝ, Spatial) (𝓡 3) Φ x = _ at hΦ'
  intro u
  change incl.inverse (mfderiv 𝓘(ℝ, Spatial) (𝓡 3) Φ x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) = _
  apply (actual_inclusion_invertible K q).inverse_apply_eq.mpr
  have hw := congrArg (fun f => f ((nativeTubeSourceDerivativeEquiv K y).symm (L u))) hd
  change mfderiv sourceModel (𝓡 3) G (y : Source)
    (nativeTubeSourceDerivativeEquiv K y ((nativeTubeSourceDerivativeEquiv K y).symm (L u))) =
      mfderiv (𝓡 3) (𝓡 3) incP (nativeTubeCoveredParam K n y)
        (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) y
          ((nativeTubeSourceDerivativeEquiv K y).symm (L u))) at hw
  rw [ContinuousLinearEquiv.apply_symm_apply, hy, ← hq] at hw
  rw [hΦ']
  change mfderiv sourceModel (𝓡 3) G (A.symm x) (L u) =
    mfderiv (𝓡 3) (𝓡 3) incP q
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) y
        ((nativeTubeSourceDerivativeEquiv K y).symm (L u)))
  exact hw

private theorem regular_measure_axis_null (K : Representative) (R : ℝ) :
    regularTubeSourceMeasure K R {z : Source | z.2 = 0} = 0 := by
  let axis : Set Source := {z : Source | z.2 = 0}
  have ha : MeasurableSet axis := (isClosed_eq continuous_snd continuous_const).measurableSet
  let f : Source → ENNReal := axis.indicator 1
  have hf : Measurable f := measurable_const.indicator ha
  have hn : (volume.restrict (Metric.ball (0 : E2) R) : Measure E2) {0} = 0 := by
    exact le_antisymm ((Measure.restrict_le_self (μ := volume) (s := Metric.ball (0 : E2) R) {0}).trans_eq
      (measure_singleton (0 : E2))) bot_le
  change regularTubeSourceMeasure K R axis = 0
  rw [← lintegral_indicator_one ha]
  change (∫⁻ z, f z ∂regularTubeSourceMeasure K R) = 0
  rw [regularTubeSourceMeasure_lintegral K R f hf]
  have hz (s : TubeAngle) :
      (∫⁻ z in Metric.ball (0 : E2) R, f (AddCircle.homeomorphCircle' s, z)) = 0 := by
    change (∫⁻ z in Metric.ball (0 : E2) R, ({0} : Set E2).indicator (1 : E2 → ENNReal) z) = 0
    rw [lintegral_indicator_one (measurableSet_singleton (0 : E2)), hn]
  simp only [hz, mul_zero, lintegral_zero]

private theorem spatial_volume_off_axis (K : Representative) (c : Circle) (R : ℝ) :
    let A := tubeArclengthSpatialChart K c
    let W := tubeArclengthSpatialRegion K c R
    let U := W ∩ {x : Spatial | (A.symm x).2 ≠ 0}
    (volume : Measure Spatial).restrict W = volume.restrict U := by
  intro A W U
  let axis : Set Source := {z : Source | z.2 = 0}
  have ha : MeasurableSet axis := (isClosed_eq continuous_snd continuous_const).measurableSet
  have hmp := tubeArclengthSpatialChart_measurePreserving K c R
  have hnull : (volume.restrict W : Measure Spatial) (A.symm ⁻¹' axis) = 0 := by
    rw [← Measure.map_apply hmp.measurable ha, hmp.map_eq]
    have hle := Measure.restrict_le_self (μ := regularTubeSourceMeasure K R)
      (s := {z : Source | z.1 ∈ tubeLongitudeArc c}) axis
    exact le_antisymm (hle.trans_eq (regular_measure_axis_null K R)) bot_le
  have hm : ∀ᵐ x ∂(volume.restrict W : Measure Spatial), x ∈ (A.symm ⁻¹' axis)ᶜ :=
    ae_iff.mpr (by
      rw [show {x | x ∉ (A.symm ⁻¹' axis)ᶜ} = A.symm ⁻¹' axis from compl_compl _]
      exact hnull)
  have hr := Measure.restrict_eq_self_of_ae_mem hm
  rw [Measure.restrict_restrict ((hmp.measurable ha).compl), inter_comm] at hr
  exact hr.symm

private theorem spatial_cover_degree (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (c : Circle) (R : ℝ) (hR : R ≤ innerRadius K) :
    let A := tubeArclengthSpatialChart K c
    let W := tubeArclengthSpatialRegion K c R
    let Φ : Spatial → S3 := fun x => tubeMap K (tubeSourceCover n (A.symm x))
    let V := complementTubeBall K R ∩ {q : Complement K | (tubeInverse K q).1 ∈ tubeLongitudeArc c}
    Measure.map Φ (volume.restrict W) = (n : ENNReal) •
      Measure.map (Subtype.val : Complement K → S3) ((patchedConeMeasure K (n : ℝ)).restrict V) := by
  intro A W Φ V
  let G : Source → S3 := tubeMap K ∘ tubeSourceCover n
  have hG : Measurable G := (tubeMap_contMDiff K).continuous.measurable.comp
    (tubeSourceCover_continuous n).measurable
  have hmp := tubeArclengthSpatialChart_measurePreserving K c R
  have hΦ : Measurable Φ := hG.comp hmp.measurable
  let Arc : Set Source := {z : Source | z.1 ∈ tubeLongitudeArc c}
  have ha : MeasurableSet Arc := ((tubeLongitudeArc_isOpen c).preimage continuous_fst).measurableSet
  let B := complementTubeBall K R
  have hRt := hR.trans (inner_radius_le_tube K)
  have hB : MeasurableSet B := (complementTubeBall_isOpen K hRt).measurableSet
  let ArcP : Set (Complement K) := (nativeTubeSourceCoordinates K) ⁻¹' Arc
  have hArcP : MeasurableSet ArcP := nativeTubeSourceCoordinates_measurable K ha
  have hV : V = B ∩ ArcP := by
    ext q
    constructor <;> rintro ⟨hq, hq'⟩ <;> refine ⟨hq, ?_⟩
    · change (nativeTubeSourceCoordinates K q).1 ∈ tubeLongitudeArc c
      rw [nativeTubeSourceCoordinates_eq K (complementTubeBall_subset K hRt hq)]
      exact hq'
    · change (nativeTubeSourceCoordinates K q).1 ∈ tubeLongitudeArc c at hq'
      rw [nativeTubeSourceCoordinates_eq K (complementTubeBall_subset K hRt hq)] at hq'
      exact hq'
  apply Measure.ext_of_lintegral
  intro f hf
  let Q : Source → ENNReal := Arc.indicator (f ∘ tubeMap K)
  have hQ : Measurable Q := (hf.comp (tubeMap_contMDiff K).continuous.measurable).indicator ha
  rw [lintegral_map hf hΦ, lintegral_smul_measure,
    lintegral_map hf continuous_subtype_val.measurable]
  change (∫⁻ x, (f ∘ G) (A.symm x) ∂(volume.restrict W)) = _
  rw [← lintegral_map (hf.comp hG) hmp.measurable, hmp.map_eq]
  have hind : Arc.indicator (f ∘ G) = Q ∘ tubeSourceCover n := by
    funext z
    by_cases hz : z ∈ Arc
    · have hz' : tubeSourceCover n z ∈ Arc := hz
      simp only [Q, Function.comp_apply, indicator_of_mem hz, indicator_of_mem hz']
      rfl
    · have hz' : tubeSourceCover n z ∉ Arc := hz
      simp only [Q, Function.comp_apply, indicator_of_notMem hz, indicator_of_notMem hz']
  change (∫⁻ z in Arc, (f ∘ G) z ∂regularTubeSourceMeasure K R) = _
  rw [← lintegral_indicator ha, hind]
  change (∫⁻ z, Q (tubeSourceCover n z) ∂regularTubeSourceMeasure K R) = _
  rw [regularTubeSourceMeasure_lintegral_cover_degree K hn hR Q hQ, smul_eq_mul]
  congr 1
  rw [hV, inter_comm B, ← Measure.restrict_restrict hArcP, ← lintegral_indicator hArcP]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := patchedConeMeasure K (n : ℝ)) hB] with q hq
  have hp := complementTubeBall_subset K hRt hq
  have hqArc : q ∈ ArcP ↔ tubeInverse K q ∈ Arc := by
    change nativeTubeSourceCoordinates K q ∈ Arc ↔ _
    rw [nativeTubeSourceCoordinates_eq K hp]
  by_cases hcq : q ∈ ArcP
  · simp only [Q, indicator_of_mem hcq, indicator_of_mem (hqArc.mp hcq), Function.comp_apply,
      tubeInverse_right_inv K hp]
  · simp only [Q, indicator_of_notMem hcq, indicator_of_notMem (mt hqArc.mpr hcq)]

/-- The actual inner-axis cover supplies its Euclidean metric and the native degree-weighted measure. -/
theorem the_original_end_axis_cover_has_its_actual_flat_arclength_geometry : ExpectedWholeB2363 := by
  intro K n hn hnR P E μ g c R hR hInner A W V Φ U
  have hRt := hInner.trans (inner_radius_le_tube K)
  have hW : IsOpen W := tubeArclengthSpatialRegion_isOpen K c R
  have hA := tubeArclengthSpatialChart_symm_contMDiff K c
  have hU : IsOpen U := hW.inter ((isClosed_eq continuous_snd continuous_const).isOpen_compl.preimage hA.continuous)
  let y (x : E) (hx : x ∈ U) : nativeTubeSourceOpen K :=
    ⟨A.symm x, (spatial_region_data K c hx.1).2.trans_le hRt, hx.2⟩
  have hnΦ (x : E) (hx : x ∈ U) : Φ x ∉ range K :=
    (nativeTubeCoveredParam K n (y x hx)).property
  have hsΦ (x : E) (hx : x ∈ U) : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ Φ x :=
    ((tubeMap_contMDiff K).contMDiffAt.comp (A.symm x)
      (tubeSourceCover_contMDiffAt n hx.2)).comp x hA.contMDiffAt
  have hmΦ : Measurable Φ := (tubeMap_contMDiff K).continuous.measurable.comp
    ((tubeSourceCover_continuous n).comp hA.continuous).measurable
  refine ⟨hW, hU, hnΦ, hsΦ, ?_, hmΦ.aemeasurable,
    spatial_volume_off_axis K c R, spatial_cover_degree K n hn.ne' c R hInner⟩
  intro x hx hΦ q incl J
  have hj := actual_cover_differential K n c x (y x hx) rfl hΦ
  have hi := actual_chart_inverse_isometry K c x (spatial_region_data K c hx.1).1 hx.2
  have hr : ‖(y x hx).1.2‖ ≤ innerRadius K :=
    (spatial_region_data K c hx.1).2.le.trans hInner
  have hmetric (u v : E) : g.tensor q (J u) (J v) = ⟪u, v⟫_ℝ := by
    rw [BoundaryConeMetric.metric_tensor_apply]
    calc
      _ = patchedConeInner K (n : ℝ) (nativeTubeCoveredParam K n (y x hx)) (J u) (J v) :=
        congrArg (fun p : Complement K => patchedConeInner K (n : ℝ) p (J u) (J v)) hj.1
      _ = _ := by
        rw [hj.2 u, hj.2 v, patchedConeInner_coveredParam K hn.ne' _ hr,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
        exact hi u v
  have hinj : Injective J := by
    intro u v huv
    apply sub_eq_zero.mp
    have hzero : J (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hz := hmetric (u - v) (u - v)
    rw [hzero] at hz
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [← hz]; simp)
  have hsur : Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := J.toLinearMap) rfl).mp hinj
  exact ⟨⟨hinj, hsur⟩, hmetric⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
