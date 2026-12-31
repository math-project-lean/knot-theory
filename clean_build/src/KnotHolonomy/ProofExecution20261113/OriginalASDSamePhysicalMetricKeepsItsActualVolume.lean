import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsActualVolume

open Set Function Filter Module
open scoped _root_.Topology BigOperators Matrix ENNReal

open private chartMeasure chartMeasure_spec chart_pullback_pushforward exists_chart_centers
  gram_matrix_of_frame_change gram_sqrt_covariance from
  KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

private def coordinate_test {P : Type} (c : PartialEquiv P (Model 4)) (t : Set P) :
    Set (Model 4) := c.target ∩ c.symm ⁻¹' t

private theorem coordinate_test_measurable {P : Type} [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P] (c : PartialEquiv P (Model 4)) (a : P)
    (hTarget : IsOpen c.target) (hContinuous : ContinuousOn c.symm c.target)
    {t : Set P} (ht : MeasurableSet t) :
    MeasurableSet (coordinate_test c t) := by
  classical
  let f : Model 4 → P := c.target.piecewise c.symm (fun _ => a)
  have hMeas : Measurable f :=
    hContinuous.measurable_piecewise continuous_const.continuousOn hTarget.measurableSet
  have hEq : coordinate_test c t = c.target ∩ f ⁻¹' t := by
    ext z
    change z ∈ c.target ∧ c.symm z ∈ t ↔ z ∈ c.target ∧ f z ∈ t
    exact and_congr_right (fun hz => by
      rw [show f z = c.symm z from Set.piecewise_eq_of_mem _ _ _ hz])
  rw [hEq]
  exact hTarget.measurableSet.inter (hMeas ht)

private theorem chart_inverse_density_apply {P : Type} [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P] (c : PartialEquiv P (Model 4)) (a : P)
    (hTarget : IsOpen c.target) (hContinuous : ContinuousOn c.symm c.target)
    (ρ : Model 4 → ℝ≥0∞) {t : Set P} (ht : MeasurableSet t) :
    (Measure.map c.symm (((volume : Measure (Model 4)).withDensity ρ).restrict c.target)) t =
      ∫⁻ z in coordinate_test c t, ρ z ∂(volume : Measure (Model 4)) := by
  have hMap : AEMeasurable c.symm (((volume : Measure (Model 4)).withDensity ρ).restrict c.target) :=
    hContinuous.aemeasurable hTarget.measurableSet
  rw [Measure.map_apply_of_aemeasurable hMap ht, Measure.restrict_apply' hTarget.measurableSet,
    Set.inter_comm]
  exact withDensity_apply _ (coordinate_test_measurable c a hTarget hContinuous ht)

/-- The two coordinate images represent exactly the same Borel test set on the overlap. -/
private theorem mixed_chart_test_image {P : Type} (c c' : PartialEquiv P (Model 4)) (t : Set P) :
    (c ∘ c'.symm) '' coordinate_test c' (t ∩ c.source) =
      coordinate_test c (t ∩ c'.source) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ c'.target ∧ c'.symm x ∈ t ∩ c.source := hx
    refine ⟨c.map_source hx'.2.2, ?_⟩
    change c.symm (c (c'.symm x)) ∈ t ∩ c'.source
    rw [c.left_inv hx'.2.2]
    exact ⟨hx'.2.1, c'.map_target hx'.1⟩
  · intro hy
    have hy' : y ∈ c.target ∧ c.symm y ∈ t ∩ c'.source := hy
    refine ⟨c' (c.symm y), ⟨c'.map_source hy'.2.2, ?_⟩, ?_⟩
    · change c'.symm (c' (c.symm y)) ∈ t ∩ c.source
      rw [c'.left_inv hy'.2.2]
      exact ⟨hy'.2.1, c.map_target hy'.1⟩
    · change c (c'.symm (c' (c.symm y))) = y
      rw [c'.left_inv hy'.2.2, c.right_inv hy'.1]

/-- The original measure retains its coordinate volume formula for the pulled-back metric. -/
theorem the_same_physical_metric_keeps_its_actual_volume :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (g : ASDGeometry.Metric G) (g' : ASDGeometry.Metric G')
      (μ : ASDGeometry.VolumeMeasure G),
      let E := Model 4
      let P := ASDGeometry.Complement G
      let P' := ASDGeometry.Complement G'
      let D := fun q : P' =>
        @mfderiv ℝ _ E _ _ E _ (𝓡 4) P' (ASDGeometry.complementTopology G')
          (ASDGeometry.complementCharts G') E _ _ E _ (𝓡 4) P
          (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
      G'.ambientCharts.atlas = G.ambientCharts.atlas →
      (∀ (q : P') (v w : E),
        @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') g' q v w =
        @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) g q (D q v) (D q w)) →
      ASDGeometry.MetricVolumeCondition G g μ →
      ASDGeometry.MetricVolumeCondition G' g' μ := by
  classical
  intro K d G G' g g' μ E P P' D hAtlas hMetric hVolume
  let Aopen := ASDGeometry.complementCharts G
  let Bopen := ASDGeometry.complementCharts G'
  let hAO := ASDGeometry.complementManifold G
  let hBO := ASDGeometry.complementManifold G'
  let I := 𝓡 4
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  let _ : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
  obtain ⟨e, he, _⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      (Completion.Ambient d) G.ambientCharts G'.ambientCharts G.complementOpen
      G.ambientManifold G'.ambientManifold hAtlas
  let e0 := @Diffeomorph.toEquiv ℝ _ E _ _ E _ _ E _ E _ I I P _ Bopen P _ Aopen ∞ e
  have heId : (e0 : P → P) = id := congrArg (fun k : P ≃ P => (k : P → P)) he
  have hId : @ContMDiff ℝ _ E _ _ E _ I P _ Bopen E _ _ E _ I P _ Aopen ∞ id := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ E _ _ E _ _ E _ E _ I I P _ Bopen P _ Aopen ∞ e
    change @ContMDiff ℝ _ E _ _ E _ I P _ Bopen E _ _ E _ I P _ Aopen ∞ e0 at h
    rwa [heId] at h
  let oldChart (a : P) := @extChartAt ℝ E P E _ _ _ _ _ I Aopen a
  let newChart (b : P) := @extChartAt ℝ E P E _ _ _ _ _ I Bopen b
  have hOldSource (a : P) : IsOpen (oldChart a).source := by
    let _ := Aopen
    exact isOpen_extChartAt_source (I := I) a
  have hOldCenter (a : P) : a ∈ (oldChart a).source := by
    let _ := Aopen
    exact mem_extChartAt_source (I := I) a
  have hOldRestriction (a : P) : μ.restrict (oldChart a).source = chartMeasure G g a := by
    calc
      _ = Measure.map (oldChart a).symm
          (Measure.map (oldChart a) (μ.restrict (oldChart a).source)) :=
        (chart_pullback_pushforward (G := G) a μ).symm
      _ = _ := congrArg (Measure.map (oldChart a).symm) (hVolume a)
  intro b
  let c' := newChart b
  have hNewSource : IsOpen c'.source := by
    let _ := Bopen
    exact isOpen_extChartAt_source (I := I) b
  have hNewTarget : IsOpen c'.target := by
    let _ := Bopen
    exact isOpen_extChartAt_target (I := I) b
  have hNewContinuous : ContinuousOn c'.symm c'.target := by
    let _ := Bopen
    exact continuousOn_extChartAt_symm (I := I) b
  have hNewInv : @ContMDiffOn ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Bopen ∞ c'.symm c'.target :=
    @contMDiffOn_extChartAt_symm ℝ _ E _ _ E _ I P _ Bopen ∞ hBO b
  have hLocal (a : P) : (μ.restrict c'.source).restrict (oldChart a).source =
        (chartMeasure G' g' b).restrict (oldChart a).source := by
    let c := oldChart a
    have hTarget : IsOpen c.target := by
      let _ := Aopen
      exact isOpen_extChartAt_target (I := I) a
    have hContinuous : ContinuousOn c.symm c.target := by
      let _ := Aopen
      exact continuousOn_extChartAt_symm (I := I) a
    let W := c'.target ∩ c'.symm ⁻¹' c.source
    have hW : IsOpen W :=
      hNewContinuous.isOpen_inter_preimage hNewTarget (hOldSource a)
    let τ : E → E := c ∘ c'.symm
    have hOldInv : @ContMDiffOn ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Aopen ∞ c.symm c.target :=
      @contMDiffOn_extChartAt_symm ℝ _ E _ _ E _ I P _ Aopen ∞ hAO a
    have hOldChart : @ContMDiffOn ℝ _ E _ _ E _ I P _ Aopen E _ _ E _ I E _ _ ∞ c c.source := by
      let _ := Aopen
      change ContMDiffOn I I ∞ (extChartAt I a) (extChartAt I a).source
      rw [extChartAt_source]
      exact @contMDiffOn_extChartAt ℝ _ E _ _ E _ I P _ Aopen ∞ a hAO
    have hOldOnNew : @ContMDiffOn ℝ _ E _ _ E _ I P _ Bopen E _ _ E _ I E _ _ ∞ c c.source := by
      have hOn := @ContMDiff.contMDiffOn ℝ _ E _ _ E _ I P _ Bopen E _ _ E _ I P _ Aopen
        id c.source ∞ hId
      simpa only [Function.comp_id] using
        (@ContMDiffOn.comp ℝ _ E _ _ E _ I P _ E _ _ E _ I P _ E _ _ E _ I E _
          Bopen Aopen _ id c.source ∞ c.source c hOldChart hOn (fun _ h => h))
    have hNewOnOverlap :
        @ContMDiffOn ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Bopen ∞ c'.symm W :=
      @ContMDiffOn.mono ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Bopen
        c'.symm c'.target W ∞ hNewInv inter_subset_left
    have hτ : ContDiffOn ℝ ∞ τ W := by
      have h := @ContMDiffOn.comp ℝ _ E _ _ E _ I E _ E _ _ E _ I P _ E _ _ E _ I E _
        _ Bopen _ c'.symm W ∞ c.source c hOldOnNew hNewOnOverlap (fun _ hz => hz.2)
      exact h.contDiffOn
    have hInj : Set.InjOn τ W := by
      intro x hx y hy hxy
      have h := c.injOn hx.2 hy.2 hxy
      exact c'.symm.injOn hx.1 hy.1 h
    have hDensity (z : E) (hz : z ∈ W) :
        AdjointCoordinateDensity.density G' g' b z =
        |(fderiv ℝ τ z).det| * AdjointCoordinateDensity.density G g a (τ z) := by
      let q := c'.symm z
      have hzT : τ z ∈ c.target := c.map_source hz.2
      have hBack : c.symm (τ z) = q := c.left_inv hz.2
      have hDiffOld : @MDifferentiableAt ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Aopen
          c.symm (τ z) := by
        let _ := Aopen
        exact ((hOldInv (τ z) hzT).contMDiffAt (hTarget.mem_nhds hzT)).mdifferentiableAt (by simp)
      have hDiffNew : @MDifferentiableAt ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Bopen c'.symm z := by
        have hAt := @ContMDiffOn.contMDiffAt ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Bopen
          c'.symm c'.target z ∞ hNewInv (hNewTarget.mem_nhds hz.1)
        exact @ContMDiffAt.mdifferentiableAt ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Bopen
          c'.symm z ∞ hAt (by simp)
      have hDiffτ : MDifferentiableAt I I τ z :=
        ((hτ z hz).contDiffAt (hW.mem_nhds hz)).contMDiffAt.mdifferentiableAt (by simp)
      have hDiffId := @ContMDiffAt.mdifferentiableAt ℝ _ E _ _ E _ I P _ Bopen E _ _ E _ I P _ Aopen
        id q ∞ (hId q) (by simp)
      have hGerm : (c.symm ∘ τ) =ᶠ[𝓝 z] ((id : P → P) ∘ c'.symm) := by
        filter_upwards [hW.mem_nhds hz] with y hy
        exact c.left_inv hy.2
      have hD := @Filter.EventuallyEq.mfderiv_eq ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Aopen
        (id ∘ c'.symm) (c.symm ∘ τ) z hGerm
      have hCompOld := @mfderiv_comp ℝ _ E _ _ E _ I E _ _ E _ _ E _ I E _ _
        E _ _ E _ I P _ Aopen τ z c.symm hDiffOld hDiffτ
      have hCompNew := @mfderiv_comp ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Bopen
        E _ _ E _ I P _ Aopen c'.symm z id hDiffId hDiffNew
      rw [hCompOld, hCompNew, mfderiv_eq_fderiv] at hD
      let basis : Basis (Fin 4) ℝ E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let C := LinearMap.toMatrix basis basis (fderiv ℝ τ z).toLinearMap
      let L := @mfderiv ℝ _ E _ _ E _ I E _ _ E _ _ E _ I P _ Aopen c.symm (τ z)
      let oldFrame (i : Fin 4) := @chartFrame 4 P _ Aopen a (τ z) i
      let newFrame (i : Fin 4) := D q (@chartFrame 4 P _ Bopen b z i)
      have hFrame (i : Fin 4) : L (fderiv ℝ τ z (basis i)) = newFrame i :=
        DFunLike.congr_fun hD ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (basis i))
      have hExpand (i : Fin 4) : newFrame i = ∑ j : Fin 4, C j i • oldFrame j := by
        rw [← hFrame i]
        have hBasis : fderiv ℝ τ z (basis i) = ∑ j : Fin 4, C j i • basis j := by
          simp only [C, LinearMap.toMatrix_apply]
          exact (basis.sum_repr (fderiv ℝ τ z (basis i))).symm
        rw [hBasis, map_sum]
        simp only [map_smul]
        rfl
      let tensor := @SmoothMetric.tensor 4 P _ Aopen g q
      have hNewGram : ASDGeometry.chartMetricGram G' g' b z =
          Matrix.of (fun i j => tensor (newFrame i) (newFrame j)) := by
        ext i j
        exact hMetric q (@chartFrame 4 P _ Bopen b z i) (@chartFrame 4 P _ Bopen b z j)
      have hOldGram : ASDGeometry.chartMetricGram G g a (τ z) =
          Matrix.of (fun i j => tensor (oldFrame i) (oldFrame j)) := by
        ext i j
        change @SmoothMetric.tensor 4 P _ Aopen g (c.symm (τ z)) (oldFrame i) (oldFrame j) = _
        rw [hBack]
        rfl
      have hGram : ASDGeometry.chartMetricGram G' g' b z =
          C.transpose * ASDGeometry.chartMetricGram G g a (τ z) * C := by
        rw [hNewGram, hOldGram]
        exact gram_matrix_of_frame_change tensor oldFrame newFrame C hExpand
      change Real.sqrt (ASDGeometry.chartMetricGram G' g' b z).det =
        |(fderiv ℝ τ z).det| * Real.sqrt (ASDGeometry.chartMetricGram G g a (τ z)).det
      rw [hGram, gram_sqrt_covariance]
      simp only [C, LinearMap.det_toMatrix]
    have hCompat : (chartMeasure G g a).restrict c'.source =
        (chartMeasure G' g' b).restrict c.source := by
      ext t ht
      let ρ := fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z)
      let ρ' := fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G' g' b z)
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
      change Measure.map c.symm (((volume : Measure E).withDensity ρ).restrict c.target) (t ∩ c'.source) =
        Measure.map c'.symm (((volume : Measure E).withDensity ρ').restrict c'.target) (t ∩ c.source)
      rw [chart_inverse_density_apply c a hTarget hContinuous ρ (ht.inter hNewSource.measurableSet),
        chart_inverse_density_apply c' b hNewTarget hNewContinuous ρ' (ht.inter (hOldSource a).measurableSet)]
      let s := coordinate_test c' (t ∩ c.source)
      have hs : MeasurableSet s :=
        coordinate_test_measurable c' b hNewTarget hNewContinuous (ht.inter (hOldSource a).measurableSet)
      have hsub : s ⊆ W := fun _ hx => ⟨hx.1, hx.2.2⟩
      have hDeriv (z : E) (hz : z ∈ s) : HasFDerivWithinAt τ (fderiv ℝ τ z) s z :=
        ((((hτ z (hsub hz)).contDiffAt (hW.mem_nhds (hsub hz))).differentiableAt
          (by simp)).hasFDerivAt).hasFDerivWithinAt
      rw [← mixed_chart_test_image c c' t]
      change (∫⁻ z in τ '' s, ρ z ∂(volume : Measure E)) = ∫⁻ z in s, ρ' z ∂(volume : Measure E)
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E) hs hDeriv
        (hInj.mono hsub) ρ]
      apply setLIntegral_congr_fun hs
      intro z hz
      change ENNReal.ofReal |(fderiv ℝ τ z).det| * ρ (τ z) = ρ' z
      simp only [ρ, ρ', hDensity z (hsub hz), ENNReal.ofReal_mul (abs_nonneg _)]
    calc
      _ = (chartMeasure G g a).restrict c'.source := by
        rw [Measure.restrict_restrict (hOldSource a).measurableSet, Set.inter_comm,
          ← Measure.restrict_restrict hNewSource.measurableSet, hOldRestriction a]
      _ = _ := hCompat
  obtain ⟨s, hs, hCover⟩ := exists_chart_centers
    (fun a : P => (oldChart a).source) hOldSource hOldCenter
  have hUnion : (⋃ a ∈ s, (oldChart a).source) = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) hCover
  have hRes : μ.restrict c'.source = chartMeasure G' g' b :=
    Measure.ext_of_biUnion_eq_univ hs hUnion (fun a _ => hLocal a)
  have hRes' := congrArg (fun m : Measure P => m.restrict c'.source) hRes
  rw [Measure.restrict_restrict_of_subset Set.Subset.rfl] at hRes'
  change Measure.map c' (μ.restrict c'.source) = _
  rw [hRes']
  exact chartMeasure_spec (G := G') g' b

#print axioms the_same_physical_metric_keeps_its_actual_volume

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsActualVolume
