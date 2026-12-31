import KnotHolonomy.ProofExecution20261113.OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
import KnotHolonomy.ProofExecution20261113.PhysicalChartL2Comparison
import KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

noncomputable section
open Set MeasureTheory Manifold Module
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
universe u
local notation "RankE4" => Model 4
local notation "I4" => 𝓘(ℝ, RankE4)

open private gram_sqrt_covariance gram_matrix_of_frame_change from
  KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction

theorem rank_signed_sqrt_product {o J : ℝ} (s : ℝ) (h : 0 < o * J) :
    (if 0 < o then 1 else -1) * s * J = |J| * s := by
  rcases mul_pos_iff.mp h with h | h
  · rw [ite_eq_left h.1, one_mul, abs_of_pos h.2, mul_comm]
  · rw [ite_eq_right (not_lt_of_gt h.1), abs_of_neg h.2]
    ring

theorem actual_rank_chart_volume_factor {knot : Representative}
    {disk : ImmersedDisk knot} (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : RankE4),
      let x := (extChartAt I4 a).symm z
      let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
          (ASDGeometry.tangentCoordinates G x).symm.toLinearEquiv
      let v := chartFrame a z
      0 < ASDGeometry.orientationForm G x v →
      ASDGeometry.volumeCoefficient G g x * b.det v =
        AdjointCoordinateDensity.density G g a z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a z x b v hOrient
  let w := ASDGeometry.tangentFrame G x
  let Q := b.toMatrix v
  let H := ASDGeometry.metricGram G g x
  let o := ASDGeometry.orientationForm G x
  have hb : (b : Fin 4 → TangentSpace I4 x) = w := rfl
  have hv (i : Fin 4) : v i = ∑ k, Q k i • w k := by
    rw [← hb]
    exact (b.sum_repr (v i)).symm
  have hQ : b.det v = Q.det := b.det_apply v
  have hg : ASDGeometry.chartMetricGram G g a z = Q.transpose * H * Q := by
    exact gram_matrix_of_frame_change (g.tensor x) w v Q hv
  have ho : o v = o w * Q.det := by
    have h := congrArg (fun t : TangentSpace I4 x [⋀^Fin 4]→ₗ[ℝ] ℝ => t v)
      (o.toAlternatingMap.eq_smul_basis_det b)
    change o v = o b * b.det v at h
    rw [hb, hQ] at h
    exact h
  change 0 < o v at hOrient
  rw [ho] at hOrient
  change ASDGeometry.volumeCoefficient G g x * b.det v =
    Real.sqrt (ASDGeometry.chartMetricGram G g a z).det
  rw [hQ, hg, gram_sqrt_covariance]
  exact rank_signed_sqrt_product (Real.sqrt H.det) hOrient

theorem actual_rank_chart_compact_measure {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (hS : S.GeometryConditions) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let g := S.metricData.metric
    S.measure = ASDMetricVolumeConstruction.metricVolume G g ∧
    ∀ (a : ASDGeometry.Complement G) (C : Set RankE4),
      IsCompact C → C ⊆ (extChartAt I4 a).target →
      Measure.map (extChartAt I4 a)
        (S.measure.restrict ((extChartAt I4 a).source ∩ (extChartAt I4 a) ⁻¹' C)) =
        PhysicalChartL2Comparison.chartWeighted G g a C := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let g := S.metricData.metric
  change S.measure = ASDMetricVolumeConstruction.metricVolume G g ∧ _
  refine ⟨ASDMetricVolumeConstruction.metricVolume_unique g S.measure
    (ASDMetricVolumeConstruction.metricVolume G g) hS.volume
    (ASDMetricVolumeConstruction.metricVolume_spec g), ?_⟩
  intro a C hC hTarget
  exact PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a S.measure hS.volume C hC hTarget

open ASDSectors
open private pairedWedge pairedWedge_eq_sum tracePair tracePair_symmetric tracePair_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

theorem actual_rank_chart_kappa_read {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (g : ASDGeometry.Metric G) (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (E.Fiber q) :=
      FramedSU2Bundle.normedFiber E
    letI : (q : ASDGeometry.Complement G) → InnerProductSpace ℂ (E.Fiber q) :=
      FramedSU2Bundle.hermitianFiber E
    letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (E.Fiber q) :=
      FramedSU2Bundle.realNormedFiber E
    letI : (q : ASDGeometry.Complement G) → IsScalarTower ℝ ℂ (E.Fiber q) :=
      FramedSU2Bundle.scalarTower E
    letI : (q : ASDGeometry.Complement G) → FiniteDimensional ℂ (E.Fiber q) :=
      ASDAdjoint.fiberFiniteDimensional E
    letI : (q : ASDGeometry.Complement G) → CompleteSpace (E.Fiber q) :=
      ASDAdjoint.fiberCompleteSpace E
    letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    ∀ (a : ASDGeometry.Complement G) (z : RankE4),
      z ∈ (extChartAt I4 a).target →
      let x := (extChartAt I4 a).symm z
      let v := chartFrame a z
      0 < ASDGeometry.orientationForm G x v →
      let T := fun l : Fin 6 => ASDAdjoint.AdjointFiber.toEnd _
        (F x ![v (ASDGeometry.pairFirst l), v (ASDGeometry.pairSecond l)])
      ASDClosedGraph.curvatureKappaDensity E g F x * AdjointCoordinateDensity.density G g a z =
        (∑ l : Fin 6, LinearMap.trace ℂ (E.Fiber x)
          ((T l).toLinearMap.comp (T (ASDGeometry.complementaryPair l)).toLinearMap)).re /
            (8 * Real.pi ^ 2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (E.Fiber q) :=
    FramedSU2Bundle.normedFiber E
  letI : (q : ASDGeometry.Complement G) → InnerProductSpace ℂ (E.Fiber q) :=
    FramedSU2Bundle.hermitianFiber E
  letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (E.Fiber q) :=
    FramedSU2Bundle.realNormedFiber E
  letI : (q : ASDGeometry.Complement G) → IsScalarTower ℝ ℂ (E.Fiber q) :=
    FramedSU2Bundle.scalarTower E
  letI : (q : ASDGeometry.Complement G) → FiniteDimensional ℂ (E.Fiber q) :=
    ASDAdjoint.fiberFiniteDimensional E
  letI : (q : ASDGeometry.Complement G) → CompleteSpace (E.Fiber q) :=
    ASDAdjoint.fiberCompleteSpace E
  letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  intro a z hz x v hOrient T
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (ASDGeometry.tangentCoordinates G x).symm.toLinearEquiv
  let W := pairedWedge tracePair tracePair_symmetric (F x).toAlternatingMap
  have hTraceBasis : ASDClosedGraph.traceWedgeCoefficient E F x = W b := by
    rw [show W b = _ from pairedWedge_eq_sum tracePair tracePair_symmetric
      (F x).toAlternatingMap b]
    unfold ASDClosedGraph.traceWedgeCoefficient
    simp only [tracePair_value]
    rfl
  have hTraceChart : W v =
      (∑ l : Fin 6, LinearMap.trace ℂ (E.Fiber x)
          ((T l).toLinearMap.comp (T (ASDGeometry.complementaryPair l)).toLinearMap)).re := by
    rw [show W v = _ from pairedWedge_eq_sum tracePair tracePair_symmetric
      (F x).toAlternatingMap v]
    simp only [tracePair_value]
    rfl
  have hAlt : W v = W b * b.det v := by
    exact congrArg (fun omega : TangentSpace I4 x [⋀^Fin 4]→ₗ[ℝ] ℝ => omega v)
      (W.eq_smul_basis_det b)
  have hVolume : ASDGeometry.volumeCoefficient G g x * b.det v =
      AdjointCoordinateDensity.density G g a z :=
    actual_rank_chart_volume_factor G g a z hOrient
  have hVolNe : ASDGeometry.volumeCoefficient G g x ≠ 0 := by
    intro h
    rw [h, zero_mul] at hVolume
    exact (ne_of_gt (AdjointCoordinateDensity.density_pos g a z hz)) hVolume.symm
  rw [ASDClosedGraph.curvatureKappaDensity, hTraceBasis, ← hVolume, ← hTraceChart, hAlt]
  field_simp [hVolNe, Real.pi_ne_zero]

open private chart_inverse_aemeasurable from
  KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction

def nativeRankRegion {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk}
    (a : ASDGeometry.Complement G) (C : Set RankE4) : Set (ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (extChartAt I4 a).source ∩ (extChartAt I4 a) ⁻¹' C

theorem nativeRankRegion_compact {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk} :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (C : Set RankE4), IsCompact C →
      C ⊆ (extChartAt I4 a).target → IsCompact (nativeRankRegion a C) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a C hC hTarget
  let e := extChartAt I4 a
  have hEq : nativeRankRegion a C = e.symm '' C := by
    change (e.source ∩ e ⁻¹' C) = e.symm '' C
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx.2, e.left_inv hx.1⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.map_target (hTarget hy), by
        change e (e.symm y) ∈ C
        rw [e.right_inv (hTarget hy)]
        exact hy⟩
  rw [hEq]
  exact hC.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I4) a).mono hTarget)

theorem original_rank_integral_of_nonnegative_chart_density
    (C : Set RankE4) (f d : RankE4 → ℝ)
    (hd : AEMeasurable d ((volume : Measure RankE4).restrict C))
    (hp : ∀ᵐ x ∂((volume : Measure RankE4).restrict C), 0 ≤ d x) :
    (∫ x, f x ∂(((volume : Measure RankE4).restrict C).withDensity
      (fun x => ENNReal.ofReal (d x)))) = ∫ x in C, d x * f x := by
  let μ := (volume : Measure RankE4).restrict C
  let d' := hd.mk d
  have hEq : d =ᵐ[μ] d' := hd.ae_eq_mk
  have hMeasure : μ.withDensity (fun x => ENNReal.ofReal (d x)) =
      μ.withDensity (fun x => ENNReal.ofReal (d' x)) :=
    withDensity_congr_ae (hEq.fun_comp ENNReal.ofReal)
  calc
    _ = ∫ x, f x ∂(μ.withDensity (fun x => ENNReal.ofReal (d' x))) :=
      congrArg (fun m : Measure RankE4 => ∫ x, f x ∂m) hMeasure
    _ = ∫ x in C, d' x * f x := by
      simp only [ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul]
      · apply integral_congr_ae
        filter_upwards [hp, hEq] with x hx he
        have hpos : 0 ≤ d' x := he ▸ hx
        simp only [NNReal.smul_def, Real.coe_toNNReal _ hpos, smul_eq_mul]
      · exact hd.measurable_mk.real_toNNReal
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hEq] with x hx
      rw [hx]

theorem actual_native_rank_restricted_integral {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (hS : S.GeometryConditions) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (a : ASDGeometry.Complement G) (C : Set RankE4) (f : ASDGeometry.Complement G → ℝ),
      IsCompact C → C ⊆ (extChartAt I4 a).target → Integrable f S.measure →
      (∫ x in nativeRankRegion a C, f x ∂S.measure) =
        ∫ z in C, AdjointCoordinateDensity.density G S.metricData.metric a z *
          f ((extChartAt I4 a).symm z) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  intro _ a C f hC hTarget hf
  let e := extChartAt I4 a
  let W := nativeRankRegion a C
  let μ := S.measure.restrict W
  let ρ := AdjointCoordinateDensity.density G S.metricData.metric a
  have hM : MeasurableSet W := (nativeRankRegion_compact a C hC hTarget).measurableSet
  have he : AEMeasurable e μ :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
      (Measure.restrict_mono_set _ inter_subset_left)
  have hC' : ∀ᵐ z ∂(Measure.map e μ), z ∈ C := by
    apply (ae_map_iff he (p := fun z => z ∈ C) hC.measurableSet).2
    filter_upwards [ae_restrict_mem hM] with x hx
    exact (show x ∈ e.source ∩ e ⁻¹' C from hx).2
  have hs : AEMeasurable e.symm (Measure.map e μ) := by
    have h := chart_inverse_aemeasurable a (Measure.map e μ)
    have hT : ∀ᵐ z ∂(Measure.map e μ), z ∈ e.target := hC'.mono (fun z hz => hTarget hz)
    rw [Measure.restrict_eq_self_of_ae_mem hT] at h
    exact h
  have hBack : Measure.map e.symm (Measure.map e μ) = μ := by
    rw [AEMeasurable.map_map_of_aemeasurable hs he]
    calc
      Measure.map (e.symm ∘ e) μ = Measure.map id μ := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem hM] with x hx
        exact e.left_inv (show x ∈ e.source ∩ e ⁻¹' C from hx).1
      _ = μ := Measure.map_id
  have hf₀ : AEStronglyMeasurable f (Measure.map e.symm (Measure.map e μ)) := by
    rw [hBack]
    exact (hf.integrableOn (s := W)).aestronglyMeasurable
  have hfc : AEStronglyMeasurable (fun z => f (e.symm z)) (Measure.map e μ) :=
    hf₀.comp_aemeasurable hs
  have hρ : AEMeasurable ρ ((volume : Measure RankE4).restrict C) :=
    ((AdjointCoordinateDensity.density_contDiffOn S.metricData.metric a).continuousOn.mono
      hTarget).aemeasurable hC.measurableSet
  calc
    (∫ x in W, f x ∂S.measure) = ∫ x, f (e.symm (e x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hM] with x hx
      rw [e.left_inv (show x ∈ e.source ∩ e ⁻¹' C from hx).1]
    _ = ∫ z, f (e.symm z) ∂(Measure.map e μ) := (integral_map he hfc).symm
    _ = ∫ z in C, ρ z * f (e.symm z) := by
      have hMap : Measure.map e μ = PhysicalChartL2Comparison.chartWeighted G S.metricData.metric a C := by
        change Measure.map (extChartAt I4 a)
          (S.measure.restrict ((extChartAt I4 a).source ∩ (extChartAt I4 a) ⁻¹' C)) = _
        exact (actual_rank_chart_compact_measure S hS).2 a C hC hTarget
      calc
        _ = ∫ z, f (e.symm z) ∂(PhysicalChartL2Comparison.chartWeighted G S.metricData.metric a C) :=
          congrArg (fun m : Measure RankE4 => ∫ z, f (e.symm z) ∂m) hMap
        _ = _ := by
          rw [PhysicalChartL2Comparison.chartWeighted_full_value]
          exact original_rank_integral_of_nonnegative_chart_density C (fun z => f (e.symm z)) ρ hρ
            (by
              filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
              exact (AdjointCoordinateDensity.density_pos S.metricData.metric a z (hTarget hz)).le)

open Function


open Function OriginalProductCollarBoxesSupplyTheirActualCommonFaceRefinement

abbrev RankMatrix := Matrix (Fin 2) (Fin 2) ℂ

abbrev RankForm := Fin 4 → RankE4 → RankMatrix

def rbasis (i : Fin 4) : RankE4 := EuclideanSpace.single i 1

def rank_curv (A : RankForm) (i j : Fin 4) (x : RankE4) : RankMatrix :=
  (fderiv ℝ (A j) x (rbasis i) - fderiv ℝ (A i) x (rbasis j)) +
  A i x * A j x - A j x * A i x

def rank_wedge (A : RankForm) (x : RankE4) : ℂ :=
  (2 : ℂ) * Matrix.trace
    (rank_curv A 0 1 x * rank_curv A 2 3 x -
      rank_curv A 0 2 x * rank_curv A 1 3 x +
      rank_curv A 0 3 x * rank_curv A 1 2 x)

def rank_read (A : RankForm) (x : RankE4) : ℝ :=
  (rank_wedge A x).re / (8 * Real.pi ^ 2)

set_option linter.unusedVariables false in

def ActualLocatedRankBulkWithPair (O : Set (EuclideanSpace ℝ (Fin 4)))
    (bulk : ℝ) (faceValue : Fin 4 → Bool → ℝ) (marked : Fin 4 → Bool → Prop)
    (domain : Fin 4 → Bool → Set (Fin 3 → ℝ))
    (trace : Fin 4 → Bool → (Fin 3 → ℝ) → ℝ) (lower upper : Fin 4 → ℝ) (A B : RankForm) : Prop :=
  let E4 := EuclideanSpace ℝ (Fin 4);
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let OneForm := Fin 4 → E4 → K;
  let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
  let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
  let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
  let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
  let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
    da A i j x + A i x * A j x - A j x * A i x;
  let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
    C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
  let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
    A i x * A j x - A j x * A i x;
  let CS := fun (A : OneForm) (i j k : Fin 4) (x : E4) =>
    Matrix.trace (cyc A (da A) i j k x + (2 / 3 : ℂ) • cyc A (sq A) i j k x);
  let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
  let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
    da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
      - B j x * a A B i x + a A B i x * B j x;
  let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
    Matrix.trace (2 • cyc (a A B) (F B) i j k x +
      cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
  let Q := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
    Matrix.trace (B i x * a A B j x - B j x * a A B i x);
  let dQ := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
    dc i (Q A B j k) x - dc j (Q A B i k) x + dc k (Q A B i j) x;
  let dT := fun (A B : OneForm) (x : E4) =>
    dc 0 (T A B 1 2 3) x - dc 1 (T A B 0 2 3) x + dc 2 (T A B 0 1 3) x - dc 3 (T A B 0 1 2) x;
  let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
    (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
  let coord : E4 ≃L[ℝ] (Fin 4 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ);
  let flux := fun (A B : OneForm) (i : Fin 4) (x : E4) =>
    (![T A B 1 2 3 x, -T A B 0 2 3 x, T A B 0 1 3 x, -T A B 0 1 2 x] : Fin 4 → ℂ) i;
  let normChar := fun z : ℂ => z.re / (8 * Real.pi ^ 2);
  let c4 := fun (A : OneForm) (x : E4) => normChar (wedge A x);
  let weightedFace := fun (A B : OneForm) (χ : E4 → ℝ)
      (a b : Fin 4 → ℝ) (i : Fin 4) (r : ℝ) =>
    ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (χ (coord.symm (i.insertNth r z))) *
        normChar (flux A B i (coord.symm (i.insertNth r z)));
  let correction := fun (A B : OneForm) (χ : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderiv ℝ χ x (b i) * normChar (flux A B i x);
  (∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) ∧
  lower ≤ upper ∧ coord.symm '' Icc lower upper ⊆ O ∧
  bulk = (∫ z in Icc lower upper, (fun x => c4 A x - c4 B x) (coord.symm z)) ∧
  (∀ i t, faceValue i t =
     ∫ z in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
      (fun x => normChar (flux A B i x)) (coord.symm (i.insertNth (if t then upper i else lower i) z))) ∧
  (∀ i t, domain i t = Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove)) ∧
  (∀ i t, EqOn (trace i t) (fun z => normChar (flux A B i (coord.symm (i.insertNth (if t then upper i else lower i) z)))) (domain i t)) ∧
  ∀ i t, marked i t → ∀ z ∈ Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
      ∀ j, A j (coord.symm (i.insertNth (if t then upper i else lower i) z)) =
        B j (coord.symm (i.insertNth (if t then upper i else lower i) z))

abbrev rankPack : (Fin 4 → ℝ) ≃L[ℝ] RankE4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

abbrev rankBox (lo hi : Fin 4 → ℝ) : Set RankE4 :=
  rankPack '' Icc lo hi

theorem actual_rank_box_coordinate_value_and_old_read
    (O : Set RankE4) (bulk : ℝ) (face : Fin 4 → Bool → ℝ) (marked : Fin 4 → Bool → Prop)
    (domain : Fin 4 → Bool → Set (Fin 3 → ℝ))
    (trace : Fin 4 → Bool → (Fin 3 → ℝ) → ℝ) (lo hi : Fin 4 → ℝ)
    (A B : RankForm)
    (hRead : ActualLocatedRankBulkWithPair O bulk face marked domain trace lo hi A B) :
    ActualLocatedRankTwoBoxReadWithTrace O bulk face marked domain trace lo hi ∧
      IsCompact (rankBox lo hi) ∧ rankBox lo hi ⊆ O ∧
      (bulk = ∫ x in rankBox lo hi, rank_read A x - rank_read B x) := by
  delta ActualLocatedRankBulkWithPair at hRead
  obtain ⟨hSmooth, hOrder, hBox, hBulk, hFace, hDomain, hTrace, hAgree⟩ := hRead
  have hPres : MeasurePreserving rankPack volume volume := PiLp.volume_preserving_toLp (Fin 4)
  exact ⟨⟨A, B, hSmooth, hOrder, hBox, hBulk, hFace, hDomain, hTrace, hAgree⟩,
    isCompact_Icc.image rankPack.continuous, hBox,
    hBulk.trans (hPres.setIntegral_image_emb (rankPack.toHomeomorph.measurableEmbedding)
      (fun x => rank_read A x - rank_read B x) (Icc lo hi)).symm⟩

theorem actual_rank_box_pair_has_the_B2661_face_sum
    (O : Set RankE4) (bulk : ℝ) (face : Fin 4 → Bool → ℝ) (marked : Fin 4 → Bool → Prop)
    (domain : Fin 4 → Bool → Set (Fin 3 → ℝ))
    (trace : Fin 4 → Bool → (Fin 3 → ℝ) → ℝ) (lo hi : Fin 4 → ℝ)
    (A B : RankForm) (hO : IsOpen O)
    (hRead : ActualLocatedRankBulkWithPair O bulk face marked domain trace lo hi A B) :
    bulk = ∑ i : Fin 4, (face i true - face i false) := by
  delta ActualLocatedRankBulkWithPair at hRead
  obtain ⟨hSmooth, hOrder, hBox, hBulk, hFace, _, _, _⟩ := hRead
  have hStokes :=
    (OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes.the_same_relative_curvature_supplies_its_actual_oriented_box_stokes
      O A B hO hSmooth lo hi hOrder hBox).1
  refine hBulk.trans (hStokes.trans ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (fun x y : ℝ => x - y) (hFace i true).symm (hFace i false).symm

theorem actual_rank_box_from_matching_pair
    (O : Set RankE4) (bulk : ℝ) (face : Fin 4 → Bool → ℝ) (marked : Fin 4 → Bool → Prop)
    (domain : Fin 4 → Bool → Set (Fin 3 → ℝ))
    (trace : Fin 4 → Bool → (Fin 3 → ℝ) → ℝ) (lo hi : Fin 4 → ℝ)
    (A B : RankForm) (hO : IsOpen O)
    (hRead : ActualLocatedRankBulkWithPair O bulk face marked domain trace lo hi A B) :
    ActualLocatedRankTwoBoxReadWithTrace O bulk face marked domain trace lo hi ∧
      IsCompact (rankBox lo hi) ∧ rankBox lo hi ⊆ O ∧
      (bulk = ∫ x in rankBox lo hi, rank_read A x - rank_read B x) ∧
      (bulk = ∑ i : Fin 4, (face i true - face i false)) := by
  obtain ⟨hOld, hCompact, hSub, hInt⟩ :=
    actual_rank_box_coordinate_value_and_old_read O bulk face marked domain trace lo hi A B hRead
  exact ⟨hOld, hCompact, hSub, hInt,
    actual_rank_box_pair_has_the_B2661_face_sum O bulk face marked domain trace lo hi A B hO hRead⟩


def ExpectedActualNativeRestrictedIntegral : Prop :=
  ∀ {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (hS : S.GeometryConditions),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (a : ASDGeometry.Complement G) (C : Set RankE4) (f : ASDGeometry.Complement G → ℝ),
      IsCompact C → C ⊆ (extChartAt I4 a).target → Integrable f S.measure →
      (∫ x in nativeRankRegion a C, f x ∂S.measure) =
        ∫ z in C, AdjointCoordinateDensity.density G S.metricData.metric a z *
          f ((extChartAt I4 a).symm z)

def ExpectedOriginalRankBoxCoordinateValue : Prop :=
  ∀
    (O : Set RankE4) (bulk : ℝ) (face : Fin 4 → Bool → ℝ) (marked : Fin 4 → Bool → Prop)
    (domain : Fin 4 → Bool → Set (Fin 3 → ℝ))
    (trace : Fin 4 → Bool → (Fin 3 → ℝ) → ℝ) (lo hi : Fin 4 → ℝ)
    (A B : RankForm)
    (hRead : ActualLocatedRankBulkWithPair O bulk face marked domain trace lo hi A B),
    ActualLocatedRankTwoBoxReadWithTrace O bulk face marked domain trace lo hi ∧
      IsCompact (rankBox lo hi) ∧ rankBox lo hi ⊆ O ∧
      (bulk = ∫ x in rankBox lo hi, rank_read A x - rank_read B x)

def ExpectedActualB2661RankFaceSum : Prop :=
  ∀
    (O : Set RankE4) (bulk : ℝ) (face : Fin 4 → Bool → ℝ) (marked : Fin 4 → Bool → Prop)
    (domain : Fin 4 → Bool → Set (Fin 3 → ℝ))
    (trace : Fin 4 → Bool → (Fin 3 → ℝ) → ℝ) (lo hi : Fin 4 → ℝ)
    (A B : RankForm) (hO : IsOpen O)
    (hRead : ActualLocatedRankBulkWithPair O bulk face marked domain trace lo hi A B),
    bulk = ∑ i : Fin 4, (face i true - face i false)

def ExpectedAuxiliaryNativeRankWitnesses : Prop :=
  ExpectedActualNativeRestrictedIntegral.{u} ∧ ExpectedOriginalRankBoxCoordinateValue ∧ ExpectedActualB2661RankFaceSum

theorem actual_auxiliary_native_rank_witnesses :
    ExpectedAuxiliaryNativeRankWitnesses.{u} := by
  exact ⟨ @actual_native_rank_restricted_integral,
    actual_rank_box_coordinate_value_and_old_read, actual_rank_box_pair_has_the_B2661_face_sum ⟩

end KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
