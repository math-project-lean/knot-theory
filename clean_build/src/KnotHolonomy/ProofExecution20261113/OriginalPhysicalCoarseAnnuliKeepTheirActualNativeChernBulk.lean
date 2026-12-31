import KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk
import KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped _root_.Topology ContDiff Manifold Matrix.Norms.Elementwise BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeCurvatureChartAuxiliary
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk

universe u

local notation "I4" => 𝓘(ℝ, Model 4)
local notation "N4" => Model 4

open private OriginalNativeRankChartPairRead actual_relative_native_rank_chart_integral
  actual_rank_rechart_bulk_positive rank_pull_gauge nativeRankRegion_original_physical_image from
  KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk

/-- The actual complement preimage of this adapted chart image. No new metric
or measure is assigned to the complement. -/
def actualRegularRegion {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G) (D : Set N4) :
    Set (ASDGeometry.Complement G) :=
  (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ⁻¹' (C.chart '' D)

def originalCoordinateTube (lo hi : Z2) (r : ℝ) : Set N4 :=
  bulkCoord₄.symm '' closedCoordinateTube lo hi r

def originalCoordinateAnnulus (lo hi : Z2) (r δ : ℝ) : Set N4 :=
  bulkCoord₄.symm '' (closedCoordinateTube lo hi r \ closedCoordinateTube lo hi δ)

def actualPuncturedTube {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G)
    (lo hi : Z2) (r : ℝ) : Set (ASDGeometry.Complement G) :=
  actualRegularRegion C (originalCoordinateTube lo hi r)

def actualPuncturedAnnulus {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G)
    (lo hi : Z2) (r δ : ℝ) : Set (ASDGeometry.Complement G) :=
  actualRegularRegion C (originalCoordinateAnnulus lo hi r δ)

/-- Original chart compatibility on an open regular neighborhood. The
physical identity in the ext-chart target determines q uniquely, hence it is
the actual ext-chart of the adapted chart point (not an arbitrary reparametrization).
The supplied sign concerns the ambient chart derivative, not merely the positive
normal angle in B2774. The two coarse connections use the SAME change of frame. -/
structure ActualPositiveReadPatch {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle) (A B : RankForm) where
  center : ASDGeometry.Complement S.completion
  U : Set N4
  V : Set N4
  q : N4 → N4
  Ab : RankForm
  Ar : RankForm
  g : N4 → RankMatrix
  h : N4 → RankMatrix
  open_U : IsOpen U
  open_V : IsOpen V
  source_U : U ⊆ C.chart.source
  chart_target_V : V ⊆ (extChartAt I4 center).target
  maps_UV : MapsTo q U V
  smooth_q : ContDiffOn ℝ ∞ q U
  smooth_pair : ∀ i, ContDiffOn ℝ ∞ (Ab i) V ∧ ContDiffOn ℝ ∞ (Ar i) V
  smooth_g : ContDiffOn ℝ ∞ g U
  smooth_h : ContDiffOn ℝ ∞ h U
  inverse_pair : ∀ x ∈ U, g x * h x = 1 ∧ h x * g x = 1
  positive_rechart : ∀ x ∈ U, 0 < LinearMap.det (fderiv ℝ q x).toLinearMap
  same_point : ∀ x ∈ U, C.chart x = ((extChartAt I4 center).symm (q x)).val
  same_original_curvatures : OriginalNativeRankChartPairRead S Fb Fr center V Ab Ar
  same_coarse_connections : ∀ i,
    EqOn (A i) (rank_pull_gauge q g h Ab i) U ∧ EqOn (B i) (rank_pull_gauge q g h Ar i) U

def ActualRegularPatchCover {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle) (A B : RankForm) (D : Set N4) : Prop :=
  ∀ x ∈ D, C.chart x ∉ range (Completion.surfaceMap disk) →
    ∃ P : ActualPositiveReadPatch S C Fb Fr A B, x ∈ P.U

def originalPhysicalDyadicRadius (R : ℝ) (n : ℕ) : ℝ := R * (1/2:ℝ)^n

/-- Exact original C3 native pair on the true complement, with the original
metric measure, no assumed desired bulk equality or cap cancellation. The
independent integrable row has qualitative disappearance only. -/
def ExpectedWholeB2779 : Prop :=
  ∀ (knot : Representative) (disk : ImmersedDisk knot) (ν : ℕ) (omega : ℝ)
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions)
    (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Ωb Ωr : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (_hFb : ASDClosedGraph.CurvatureRepresents S.bundle Ωb.val.val Fb)
    (_hFr : ASDClosedGraph.CurvatureRepresents S.bundle Ωr.val.val Fr)
    (lo hi : Z2) (R : ℝ) (A B : RankForm),
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
    let r₀ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
    lo ≤ hi → 0 < R →
    originalCoordinateTube lo hi R ⊆ C.chart.source →
    (∀ i, ContDiffOn ℝ ∞ (A i) C.chart.source ∧ ContDiffOn ℝ ∞ (B i) C.chart.source) →
    ActualTangentDiagonal A C.chart.source → ActualTangentDiagonal B C.chart.source →
    ActualRegularPatchCover S C Fb Fr A B (originalCoordinateTube lo hi R) →
    Integrable f S.measure → Integrable r₀ S.measure →
    (∀ r δ, 0 < δ → δ ≤ r → r ≤ R →
      MeasurableSet (actualPuncturedAnnulus C lo hi r δ) ∧
      (∫ x in actualPuncturedAnnulus C lo hi r δ, f x - r₀ x ∂S.measure) =
        remainingCoarseBulk A B lo hi r δ) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ r, 0 < r → r ≤ R →
      MeasurableSet (actualPuncturedTube C lo hi r) ∧
      (∫ x in actualPuncturedTube C lo hi r, f x - r₀ x ∂S.measure) =
        removedCoarseBulk A B lo hi r ∧
      |∫ x in actualPuncturedTube C lo hi r, f x - r₀ x ∂S.measure| ≤ M*r^2) ∧
    (∀ k : P → ℝ, IntegrableOn k (actualPuncturedTube C lo hi R) S.measure →
      Tendsto (fun n => ∫ x in actualPuncturedTube C lo hi (originalPhysicalDyadicRadius R n),
        k x ∂S.measure) atTop (𝓝 0)) ∧
    KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes.ActualOrderedLineBoxRead
      (originalAxisCoordinates ⁻¹' C.chart.source) (actualLineBulk A B lo hi) (actualLineFace A B lo hi) ∧
    actualLineBulk A B lo hi =
      ∑ i : Fin 2, (actualLineFace A B lo hi i true - actualLineFace A B lo hi i false)

private theorem native_bulk_coordinate_integral (f : N4 → ℝ) (D : Set Z4) :
    (∫ x in bulkCoord₄.symm '' D, f x) = ∫ z in D, f (bulkCoord₄.symm z) :=
  (PiLp.volume_preserving_toLp (Fin 4)).setIntegral_image_emb
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding f D

private theorem physical_patch_rechart_is_inj {knot : Representative} {disk : ImmersedDisk knot}
    {ν : ℕ} {omega : ℝ} {S : ASDSetup.Raw.{u} disk ν omega}
    {C : ASDGeometry.AdaptedNormalChart S.completion}
    {Fb Fr : ASDClosedGraph.TwoForm S.bundle} {A B : RankForm}
    (P : ActualPositiveReadPatch S C Fb Fr A B) : InjOn P.q P.U := by
  intro x hx y hy hxy
  apply C.chart.injOn (P.source_U hx) (P.source_U hy)
  rw [P.same_point x hx,P.same_point y hy,hxy]


private theorem image_within_compact_measurable {X Y : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {K D : Set X} {f : X → Y}
    (hK : IsCompact K) (hDK : D ⊆ K) (hD : MeasurableSet D)
    (hc : ContinuousOn f K) (hinj : InjOn f K) :
    MeasurableSet (f '' D) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → Y := fun z => f z.val
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp hc
  have hFI : Function.Injective F := fun x y h => Subtype.ext (hinj x.property y.property h)
  have he := (hF.isClosedEmbedding hFI).measurableEmbedding
  have hEq : f '' D = F '' (Subtype.val ⁻¹' D) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hDK hx⟩,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
  rw [hEq]
  exact he.measurableSet_image.mpr (measurable_subtype_coe hD)

private theorem native_region_target_image {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (a : ASDGeometry.Complement G) (D : Set N4)
    (hD : D ⊆ (extChartAt I4 a).target) :
    nativeRankRegion a D = (extChartAt I4 a).symm '' D := by
  let e := extChartAt I4 a
  ext x
  change x ∈ e.source ∩ e ⁻¹' D ↔ x ∈ e.symm '' D
  constructor
  · intro hx
    exact ⟨e x,hx.2,e.left_inv hx.1⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨e.map_target (hD hz),by rw [mem_preimage,e.right_inv (hD hz)]; exact hz⟩

private theorem native_measurable_restricted_to_actual_chart {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (a : P) (K D : Set N4) (f : P → ℝ), IsCompact K →
      K ⊆ (extChartAt I4 a).target → D ⊆ K → MeasurableSet D → Integrable f S.measure →
      MeasurableSet (nativeRankRegion a D) ∧
      (∫ x in nativeRankRegion a D, f x ∂S.measure) =
        ∫ z in D, AdjointCoordinateDensity.density S.completion S.metricData.metric a z *
          f ((extChartAt I4 a).symm z) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro _ a K D f hK hKT hDK hD hf
  let e := extChartAt I4 a
  let W := nativeRankRegion a K
  let V := nativeRankRegion a D
  have hVT : D ⊆ e.target := hDK.trans hKT
  have hVU : V ⊆ W := fun x hx => ⟨hx.1,hDK hx.2⟩
  have hV : MeasurableSet V := by
    rw [show V = e.symm '' D from native_region_target_image a D hVT]
    exact image_within_compact_measurable hK hDK hD
      ((continuousOn_extChartAt_symm (I := I4) a).mono hKT) (e.symm.injOn.mono hKT)
  refine ⟨hV,?_⟩
  let ρ := AdjointCoordinateDensity.density G S.metricData.metric a
  let b : N4 → ℝ := fun z => ρ z * f (e.symm z)
  have h := actual_native_rank_restricted_integral S hS a K (V.indicator f) hK hKT (hf.indicator hV)
  change (∫ x in W, V.indicator f x ∂S.measure) =
    ∫ z in K, ρ z * V.indicator f (e.symm z) at h
  have hLeft : (∫ x in W, V.indicator f x ∂S.measure) = ∫ x in V, f x ∂S.measure := by
    rw [integral_indicator hV,Measure.restrict_restrict_of_subset hVU]
  have hRight : (∫ z in K, ρ z * V.indicator f (e.symm z)) = ∫ z in D, b z := by
    calc
      _ = ∫ z in K, D.indicator b z := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        have hh : e.symm z ∈ V ↔ z ∈ D := by
          change e.symm z ∈ e.source ∩ e ⁻¹' D ↔ z ∈ D
          simp only [mem_inter_iff,mem_preimage,e.right_inv (hKT hz),e.map_target (hKT hz),true_and]
        by_cases hz' : z ∈ D
        · rw [indicator_of_mem (hh.mpr hz'),indicator_of_mem hz']
        · rw [indicator_of_notMem (mt hh.mp hz'),indicator_of_notMem hz',mul_zero]
      _ = _ := by rw [integral_indicator hD,Measure.restrict_restrict_of_subset hDK]
  exact hLeft.symm.trans (h.trans hRight)

private theorem coarse_read_defeq (A B : RankForm) (x : N4) :
    coarseChernDifference A B x = rank_read A x - rank_read B x := rfl

private theorem curvature_read_congr_on {U : Set N4} {A A' : RankForm} (hU : IsOpen U)
    (h : ∀ i, EqOn (A i) (A' i) U) (x : N4) (hx : x ∈ U) :
    rank_read A x = rank_read A' x := by
  have hd (i j : Fin 4) : rank_curv A i j x = rank_curv A' i j x := by
    have hDer (i : Fin 4) : fderiv ℝ (A i) x = fderiv ℝ (A' i) x :=
      ((h i).eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
    unfold rank_curv
    rw [hDer j,hDer i,h i hx,h j hx]
  unfold rank_read rank_wedge
  simp only [hd]

private theorem native_slice_actual_measure_and_c4 {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Ωb Ωr : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (hFb : ASDClosedGraph.CurvatureRepresents S.bundle Ωb.val.val Fb)
    (hFr : ASDClosedGraph.CurvatureRepresents S.bundle Ωr.val.val Fr)
    (A B : RankForm) (J : ActualPositiveReadPatch S C Fb Fr A B) :
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
    let r₀ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
    ∀ (K D : Set N4), IsCompact K → D ⊆ K → K ⊆ J.U → MeasurableSet D →
      Integrable f S.measure → Integrable r₀ S.measure →
      MeasurableSet (actualRegularRegion C D) ∧
      (∫ x in actualRegularRegion C D, f x - r₀ x ∂S.measure) = ∫ z in D, coarseChernDifference A B z := by
  let P := ASDGeometry.Complement S.completion
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro _ f r₀ K D hK hDK hKU hD hf hr
  let a := J.center
  let e := extChartAt I4 a
  let Y := J.q '' K
  let X := J.q '' D
  have hDU := hDK.trans hKU
  have hKUc := J.smooth_q.continuousOn.mono hKU
  have hY : IsCompact Y := hK.image_of_continuousOn hKUc
  have hYV : Y ⊆ J.V := forall_mem_image.mpr (fun z hz => J.maps_UV (hKU hz))
  have hYT : Y ⊆ e.target := hYV.trans J.chart_target_V
  have hXY : X ⊆ Y := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hDK hz,rfl⟩
  have hX : MeasurableSet X := image_within_compact_measurable hK hDK hD hKUc
    ((physical_patch_rechart_is_inj J).mono hKU)
  have hXT : X ⊆ e.target := hXY.trans hYT
  have hImg := nativeRankRegion_original_physical_image a D J.q C.chart hXT
    (fun x hx => J.same_point x (hDU hx))
  have hReg : actualRegularRegion C D = nativeRankRegion a X := by
    ext x
    change x.val ∈ C.chart '' D ↔ x ∈ nativeRankRegion a X
    rw [← hImg]
    constructor
    · rintro ⟨y,hy,he⟩
      have he' : y = x := Subtype.ext he
      exact he' ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  obtain ⟨hm,hmass⟩ := native_measurable_restricted_to_actual_chart S hS a Y X
    (fun x => f x - r₀ x) hY hYT hXY hX (hf.sub hr)
  have hc4 : (∫ z in X, AdjointCoordinateDensity.density S.completion S.metricData.metric a z *
      (f (e.symm z) - r₀ (e.symm z))) = ∫ z in X, rank_read J.Ab z - rank_read J.Ar z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hX] with z hz
    have hzV : z ∈ J.V := hYV (hXY hz)
    obtain ⟨horient, o, hBefore, hAfter⟩ := J.same_original_curvatures z hzV
    have h1 := actual_rank_native_connection_chart_read S.bundle S.metricData.metric Ωb Fb hFb
      a J.Ab z (hXT hz) horient o hBefore
    have h2 := actual_rank_native_connection_chart_read S.bundle S.metricData.metric Ωr Fr hFr
      a J.Ar z (hXT hz) horient o hAfter
    rw [mul_sub,mul_comm _ (f (e.symm z)),mul_comm _ (r₀ (e.symm z)),h1,h2]
  have hRechart := actual_rank_rechart_bulk_positive J.U J.V J.q J.Ab J.Ar J.g J.h
    J.open_U J.open_V J.maps_UV J.smooth_q J.smooth_pair J.smooth_g J.smooth_h J.inverse_pair
    D hD hDU ((physical_patch_rechart_is_inj J).mono hDU) (fun x hx => (J.positive_rechart x (hDU hx)).le)
  have hCoarse : (∫ z in D, rank_read (rank_pull_gauge J.q J.g J.h J.Ab) z -
      rank_read (rank_pull_gauge J.q J.g J.h J.Ar) z) =
      ∫ z in D, coarseChernDifference A B z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [coarse_read_defeq,
      curvature_read_congr_on J.open_U (fun i => (J.same_coarse_connections i).1) z (hDU hz),
      curvature_read_congr_on J.open_U (fun i => (J.same_coarse_connections i).2) z (hDU hz)]
  rw [hReg]
  exact ⟨hm,hmass.trans (hc4.trans (hRechart.symm.trans hCoarse))⟩
open private closed_tube_isClosed closed_tube_isCompact normal_proj_eq coarse_difference_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay

private theorem tube_membership (lo hi : Z2) (r : ℝ) (x : N4) :
    x ∈ originalCoordinateTube lo hi r ↔
      tangentPart (bulkCoord₄ x) ∈ Icc lo hi ∧ ‖ASDGeometry.normalProjection x‖ ≤ r := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa only [closedCoordinateTube,mem_ofPred_eq,ContinuousLinearEquiv.apply_symm_apply] using hz
  · intro hx
    refine ⟨bulkCoord₄ x,?_,bulkCoord₄.symm_apply_apply x⟩
    simpa only [closedCoordinateTube,mem_ofPred_eq,ContinuousLinearEquiv.symm_apply_apply] using hx

private theorem annulus_membership (lo hi : Z2) (r δ : ℝ) (x : N4) :
    x ∈ originalCoordinateAnnulus lo hi r δ ↔
      x ∈ originalCoordinateTube lo hi r ∧ δ < ‖ASDGeometry.normalProjection x‖ := by
  constructor
  · rintro ⟨z,⟨hz,hn⟩,rfl⟩
    refine ⟨⟨z,hz,rfl⟩,lt_of_not_ge (fun h => hn ?_)⟩
    exact ⟨hz.1,h⟩
  · rintro ⟨hx,hδ⟩
    refine ⟨bulkCoord₄ x,⟨?_,?_⟩,bulkCoord₄.symm_apply_apply x⟩
    · simpa only [closedCoordinateTube,mem_ofPred_eq,ContinuousLinearEquiv.symm_apply_apply] using
        (tube_membership lo hi r x).mp hx
    · intro h
      exact (not_le_of_gt hδ) (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using h.2)

private theorem coordinate_tubes_mono (lo hi : Z2) {r R : ℝ} (h : r ≤ R) :
    originalCoordinateTube lo hi r ⊆ originalCoordinateTube lo hi R := by
  intro z hz
  obtain ⟨ht,hn⟩ := (tube_membership lo hi r z).mp hz
  exact (tube_membership lo hi R z).mpr ⟨ht,hn.trans h⟩

private theorem coordinate_tube_compact (lo hi : Z2) (r : ℝ) :
    IsCompact (originalCoordinateTube lo hi r) :=
  (closed_tube_isCompact lo hi r).image bulkCoord₄.symm.continuous

private theorem same_chart_normal_radius_positive {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G) {z : N4}
    (hz : z ∈ C.chart.source) :
    C.chart z ∉ range (Completion.surfaceMap disk) ↔ 0 < ‖ASDGeometry.normalProjection z‖ := by
  have h0 : (ASDGeometry.normalProjection z) 0 = z 2 := by simp [normal_proj_eq]
  have h1 : (ASDGeometry.normalProjection z) 1 = z 3 := by simp [normal_proj_eq]
  constructor
  · intro hh
    by_contra! h
    have hzero := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    apply hh
    apply (C.surface_iff z hz).mpr
    rw [hzero] at h0 h1
    exact ⟨h0.symm,h1.symm⟩
  · intro h hh
    obtain ⟨h2,h3⟩ := (C.surface_iff z hz).mp hh
    have he : ASDGeometry.normalProjection z = 0 := by
      rw [normal_proj_eq,h2,h3,zero_smul,zero_smul,add_zero]
    simp [he] at h

private theorem punctured_tube_is_measurable {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2)
    (r : ℝ) (hU : originalCoordinateTube lo hi r ⊆ C.chart.source) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet (actualPuncturedTube C lo hi r) := by
  let : T2Space (Completion.Ambient disk) := G.ambientT2
  let : MeasurableSpace (Completion.Ambient disk) := borel _
  let : BorelSpace (Completion.Ambient disk) := ⟨rfl⟩
  let : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  have hC := (coordinate_tube_compact lo hi r).image_of_continuousOn (C.chart.continuousOn.mono hU)
  have hClosed : IsClosed (actualPuncturedTube C lo hi r) := hC.isClosed.preimage continuous_subtype_val
  exact hClosed.measurableSet

private theorem punctured_annulus_is_diff {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2)
    (r δ : ℝ) (hδ : δ ≤ r) (hU : originalCoordinateTube lo hi r ⊆ C.chart.source) :
    actualPuncturedAnnulus C lo hi r δ = actualPuncturedTube C lo hi r \ actualPuncturedTube C lo hi δ := by
  ext p
  change p.val ∈ C.chart '' originalCoordinateAnnulus lo hi r δ ↔
    p.val ∈ C.chart '' originalCoordinateTube lo hi r ∧ p.val ∉ C.chart '' originalCoordinateTube lo hi δ
  constructor
  · rintro ⟨z,hz,hzp⟩
    have h := (annulus_membership lo hi r δ z).mp hz
    refine ⟨⟨z,h.1,hzp⟩,?_⟩
    rintro ⟨w,hw,hwp⟩
    have he := C.chart.injOn (hU h.1) (hU (coordinate_tubes_mono lo hi hδ hw)) (hzp.trans hwp.symm)
    exact (not_le_of_gt h.2) ((tube_membership lo hi δ z).mp (he.symm ▸ hw)).2
  · rintro ⟨⟨z,hz,hzp⟩,hn⟩
    refine ⟨z,(annulus_membership lo hi r δ z).mpr ⟨hz,lt_of_not_ge ?_⟩,hzp⟩
    exact fun hd => hn ⟨z,(tube_membership lo hi δ z).mpr ⟨((tube_membership lo hi r z).mp hz).1,hd⟩,hzp⟩

private theorem dyadic_positive (R : ℝ) (hR : 0 < R) (n : ℕ) :
    0 < originalPhysicalDyadicRadius R n := mul_pos hR (pow_pos (by norm_num) _)

private theorem dyadic_below (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    originalPhysicalDyadicRadius R n ≤ R := by
  change R * (1 / 2 : ℝ)^n ≤ R
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) (n := n)) hR

private theorem dyadic_decreases (R : ℝ) (hR : 0 ≤ R) :
    Antitone (originalPhysicalDyadicRadius R) := by
  intro m n hmn
  exact mul_le_mul_of_nonneg_left
    (pow_right_anti₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hmn) hR

private theorem dyadic_to_zero (R : ℝ) :
    Tendsto (originalPhysicalDyadicRadius R) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => R * (1/2:ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)) (a := R)

private theorem dyadic_below_positive (R t : ℝ) (ht : 0 < t) :
    ∃ n, originalPhysicalDyadicRadius R n < t :=
  ((dyadic_to_zero R).eventually (gt_mem_nhds ht)).exists

private theorem punctured_tubes_mono {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) :
    Monotone (actualPuncturedTube C lo hi) := by
  intro r R h x hx
  obtain ⟨z,hz,he⟩ := hx
  exact ⟨z,coordinate_tubes_mono lo hi h hz,he⟩

private theorem punctured_annuli_exhaust_true_tube {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2)
    (r : ℝ) (hU : originalCoordinateTube lo hi r ⊆ C.chart.source) :
    (⋃ n, actualPuncturedAnnulus C lo hi r (originalPhysicalDyadicRadius r n)) =
      actualPuncturedTube C lo hi r := by
  ext p
  constructor
  · intro hp
    obtain ⟨n,z,hz,he⟩ := mem_iUnion.mp hp
    exact ⟨z,((annulus_membership lo hi r _ z).mp hz).1,he⟩
  · rintro ⟨z,hz,he⟩
    have hP : C.chart z ∉ range (Completion.surfaceMap disk) := by
      rw [he]
      exact p.property
    have hNorm := (same_chart_normal_radius_positive C (hU hz)).mp hP
    obtain ⟨n,hn⟩ := dyadic_below_positive r _ hNorm
    exact mem_iUnion.mpr ⟨n,z,(annulus_membership lo hi r _ z).mpr ⟨hz,hn⟩,he⟩

private theorem shrinking_true_tubes_inter_empty {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2)
    (r : ℝ) (hr : 0 ≤ r) (hU : originalCoordinateTube lo hi r ⊆ C.chart.source) :
    (⋂ n, actualPuncturedTube C lo hi (originalPhysicalDyadicRadius r n)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hall := mem_iInter.mp hp
  obtain ⟨z,hz,he⟩ := hall 0
  have hzz := hU (coordinate_tubes_mono lo hi (dyadic_below r hr 0) hz)
  have hP : C.chart z ∉ range (Completion.surfaceMap disk) := by rw [he]; exact p.property
  obtain ⟨n,hn⟩ := dyadic_below_positive r _ ((same_chart_normal_radius_positive C hzz).mp hP)
  obtain ⟨w,hw,hwEq⟩ := hall n
  have hww := hU (coordinate_tubes_mono lo hi (dyadic_below r hr n) hw)
  have hEq := C.chart.injOn hzz hww (he.trans hwEq.symm)
  exact (not_le_of_gt hn) (hEq.symm ▸ ((tube_membership lo hi _ w).mp hw).2)

private def earlierParts {X : Type} {n : ℕ} (K : Fin n → Set X) (i : Fin n) : Set X :=
  ⋃ j : Fin n, if j < i then K j else ∅

private def measuredPart {X : Type} {n : ℕ} (D : Set X) (K : Fin n → Set X) (i : Fin n) : Set X :=
  (D ∩ K i) \ earlierParts K i

private theorem exact_finite_partition {X : Type} {n : ℕ} (D : Set X) (K : Fin n → Set X)
    (hcover : D ⊆ ⋃ i, K i) :
    (⋃ i, measuredPart D K i) = D ∧ Pairwise (fun i j => Disjoint (measuredPart D K i) (measuredPart D K j)) := by
  classical
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hi.1.1
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hx)
      let T := Finset.univ.filter (fun i : Fin n => x ∈ K i)
      have ht : T.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      let i := T.min' ht
      have hi := Finset.mem_filter.mp (Finset.min'_mem T ht)
      refine mem_iUnion.mpr ⟨i,⟨⟨hx,hi.2⟩,?_⟩⟩
      intro he
      obtain ⟨k,hk⟩ := mem_iUnion.mp he
      by_cases hki : k < i
      · have hK : x ∈ K k := by simpa [hki] using hk
        have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hK⟩
        exact (not_le_of_gt hki) (Finset.min'_le T k hkT)
      · simp [hki] at hk
  · intro i j hij
    refine Set.disjoint_left.mpr (fun x hi hj => ?_)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 (mem_iUnion.mpr ⟨i,by simpa [h] using hi.1.2⟩)
    · exact hi.2 (mem_iUnion.mpr ⟨j,by simpa [h] using hj.1.2⟩)

private theorem measurable_part {X : Type} [MeasurableSpace X] {n : ℕ}
    {D : Set X} {K : Fin n → Set X} (hD : MeasurableSet D)
    (hK : ∀ i, MeasurableSet (K i)) (i : Fin n) : MeasurableSet (measuredPart D K i) := by
  apply (hD.inter (hK i)).diff
  apply MeasurableSet.iUnion
  intro j
  split
  · exact hK j
  · exact MeasurableSet.empty

private theorem actual_finite_disjoint_integral {X : Type} [MeasurableSpace X]
    {n : ℕ} {μ : Measure X} {f : X → ℝ} {D : Set X} (pieces : Fin n → Set X)
    (hUnion : (⋃ i, pieces i) = D) (hM : ∀ i, MeasurableSet (pieces i))
    (hP : Pairwise (fun i j => Disjoint (pieces i) (pieces j))) (hf : IntegrableOn f D μ) :
    (∫ x in D, f x ∂μ) = ∑ i, (∫ x in pieces i, f x ∂μ) := by
  have ha : Pairwise (AEDisjoint μ on pieces) := fun i j hn => (hP hn).aedisjoint
  have hsub (i : Fin n) : pieces i ⊆ D := by rw [←hUnion]; exact subset_iUnion _ i
  calc
    _ = ∫ x, f x ∂(∑ i, μ.restrict (pieces i)) := by
      rw [← Measure.sum_fintype,← Measure.restrict_iUnion_ae ha (fun i => (hM i).nullMeasurableSet),hUnion]
    _ = _ := integral_finsetSum_measure (fun i _ => hf.mono_set (hsub i))

private theorem actual_chart_images_preserve_this_disjoint_partition
    {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G)
    {n : ℕ} {D : Set N4} (pieces : Fin n → Set N4)
    (hU : (⋃ i, pieces i) = D) (hD : D ⊆ C.chart.source)
    (hp : Pairwise (fun i j => Disjoint (pieces i) (pieces j))) :
    (⋃ i, actualRegularRegion C (pieces i)) = actualRegularRegion C D ∧
    Pairwise (fun i j => Disjoint (actualRegularRegion C (pieces i)) (actualRegularRegion C (pieces j))) := by
  have hs (i : Fin n) : pieces i ⊆ C.chart.source := by
    apply Set.Subset.trans _ hD
    rw [← hU]
    exact subset_iUnion pieces i
  refine ⟨?_,?_⟩
  · simp only [actualRegularRegion,← preimage_iUnion,← image_iUnion,hU]
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    have e := C.chart.injOn (hs i hu) (hs j hv) (he.trans hf.symm)
    exact Set.disjoint_left.mp (hp hij) hu (e.symm ▸ hv)

private theorem regular_compact_envelope_finite_cover {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle) (A B : RankForm)
    (D H : Set N4) (hH : IsCompact H) (hDH : D ⊆ H)
    (hCover : ∀ x ∈ H, ∃ J : ActualPositiveReadPatch S C Fb Fr A B, x ∈ J.U) :
    ∃ (n : ℕ) (J : Fin n → ActualPositiveReadPatch S C Fb Fr A B) (K : Fin n → Set N4),
      (∀ i, IsCompact (K i) ∧ K i ⊆ (J i).U) ∧ D ⊆ ⋃ i, K i := by
  classical
  choose j hj using fun x : H => hCover x.val x.property
  have hBall (x : H) : ∃ e > 0, Metric.ball x.val e ⊆ (j x).U :=
    Metric.isOpen_iff.mp (j x).open_U x.val (hj x)
  choose e he hsub using hBall
  let balls : H → Set N4 := fun x => Metric.ball x.val (e x / 2)
  have hB : H ⊆ ⋃ i, balls i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (he ⟨x,hx⟩))⟩
  obtain ⟨T,hT⟩ := hH.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) hB
  let I := {i : H // i ∈ T}
  let t := Fintype.equivFin I
  let J := fun i => j (t.symm i).val
  let K := fun i => Metric.closedBall (t.symm i).val.val (e (t.symm i).val / 2)
  refine ⟨Fintype.card I,J,K,?_,?_⟩
  · intro i
    exact ⟨isCompact_closedBall _ _,(Metric.closedBall_subset_ball (half_lt_self (he (t.symm i).val))).trans
      (hsub (t.symm i).val)⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hT (hDH hx))
    obtain ⟨hiT,hiBall⟩ := mem_iUnion.mp hi
    refine mem_iUnion.mpr ⟨t ⟨i,hiT⟩,?_⟩
    simpa only [K,Equiv.symm_apply_apply] using Metric.ball_subset_closedBall hiBall

private theorem same_regular_shell_uses_original_kappa {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Ωb Ωr : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (hFb : ASDClosedGraph.CurvatureRepresents S.bundle Ωb.val.val Fb)
    (hFr : ASDClosedGraph.CurvatureRepresents S.bundle Ωr.val.val Fr)
    (A B : RankForm) (lo hi : Z2) (R : ℝ)
    (hsource : originalCoordinateTube lo hi R ⊆ C.chart.source)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) C.chart.source ∧ ContDiffOn ℝ ∞ (B i) C.chart.source)
    (hCover : ActualRegularPatchCover S C Fb Fr A B (originalCoordinateTube lo hi R)) :
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
    let r₀ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
    Integrable f S.measure → Integrable r₀ S.measure →
    ∀ r δ, 0 < δ → δ ≤ r → r ≤ R →
      MeasurableSet (actualPuncturedAnnulus C lo hi r δ) ∧
      (∫ x in actualPuncturedAnnulus C lo hi r δ, f x-r₀ x ∂S.measure) =
        remainingCoarseBulk A B lo hi r δ := by
  let P := ASDGeometry.Complement S.completion
  let : MeasurableSpace P := borel P
  intro _ f r₀ hf hr r δ hδ hδr hrR
  let D := originalCoordinateAnnulus lo hi r δ
  let H := originalCoordinateTube lo hi r ∩ {x : N4 | δ ≤ ‖ASDGeometry.normalProjection x‖}
  have hReg : originalCoordinateTube lo hi r ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi hrR).trans hsource
  have hH : IsCompact H := (coordinate_tube_compact lo hi r).inter_right
    (isClosed_le continuous_const ASDGeometry.normalProjection.continuous.norm)
  have hDH : D ⊆ H := fun z hz =>
    ⟨((annulus_membership lo hi r δ z).mp hz).1,((annulus_membership lo hi r δ z).mp hz).2.le⟩
  have hDC : D ⊆ C.chart.source := fun z hz => hReg (hDH hz).1
  have hD : MeasurableSet D := by
    have he : D = originalCoordinateTube lo hi r \ originalCoordinateTube lo hi δ := by
      ext x
      rw [show x ∈ D ↔ _ from annulus_membership lo hi r δ x]
      simp only [Set.mem_sdiff,tube_membership,not_and_or,not_le]
      tauto
    rw [he]
    exact (coordinate_tube_compact lo hi r).measurableSet.diff (coordinate_tube_compact lo hi δ).measurableSet
  have hlocal (x : N4) (hx : x ∈ H) : ∃ J : ActualPositiveReadPatch S C Fb Fr A B, x ∈ J.U :=
    hCover x (coordinate_tubes_mono lo hi hrR hx.1)
      ((same_chart_normal_radius_positive C (hReg hx.1)).mpr (hδ.trans_le hx.2))
  obtain ⟨n,J,K,hK,hDK⟩ := regular_compact_envelope_finite_cover S C Fb Fr A B D H hH hDH hlocal
  let parts := measuredPart D K
  obtain ⟨hu,hpair⟩ := exact_finite_partition D K hDK
  have hpm (i : Fin n) : MeasurableSet (parts i) := measurable_part hD (fun j => (hK j).1.measurableSet) i
  obtain ⟨hphysical,hphysicalpair⟩ := actual_chart_images_preserve_this_disjoint_partition C parts hu hDC hpair
  have hpart (i : Fin n) := native_slice_actual_measure_and_c4 S hS C Ωb Ωr Fb Fr hFb hFr
    A B (J i) (K i) (parts i) (hK i).1 (fun z hz => hz.1.2) (hK i).2 (hpm i) hf hr
  have hAll : MeasurableSet (actualRegularRegion C D) := by
    rw [← hphysical]
    exact MeasurableSet.iUnion (fun i => (hpart i).1)
  have hInt : IntegrableOn (coarseChernDifference A B) D := by
    have hs := (coarse_difference_continuous C.chart.open_source hAB).mono hReg
    exact (hs.integrableOn_compact (coordinate_tube_compact lo hi r)).mono_set
      (fun z hz => (hDH hz).1)
  refine ⟨hAll,?_⟩
  change (∫ x in actualRegularRegion C D, f x-r₀ x ∂S.measure) = _
  calc
    _ = ∑ i : Fin n, (∫ x in actualRegularRegion C (parts i), f x-r₀ x ∂S.measure) :=
      actual_finite_disjoint_integral _ hphysical (fun i => (hpart i).1) hphysicalpair (hf.sub hr).integrableOn
    _ = ∑ i : Fin n, (∫ z in parts i, coarseChernDifference A B z) := Finset.sum_congr rfl (fun i _ => (hpart i).2)
    _ = ∫ z in D, coarseChernDifference A B z := (actual_finite_disjoint_integral _ hu hpm hpair hInt).symm
    _ = remainingCoarseBulk A B lo hi r δ :=
      native_bulk_coordinate_integral (coarseChernDifference A B) _

theorem the_same_physical_coarse_annuli_keep_their_actual_native_chern_bulk :
    ExpectedWholeB2779.{u} := by
  unfold ExpectedWholeB2779
  intro knot disk ν omega S hS C Ωb Ωr Fb Fr hFb hFr lo hi R A B
  let P := ASDGeometry.Complement S.completion
  let : MeasurableSpace P := borel P
  let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
  let r₀ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
  dsimp only
  intro hle hR hSource hAB hA hB hCover hf hr
  obtain ⟨_,_,_,_,hRates,_,hLine,hStokes⟩ :=
    the_same_original_coarse_adapted_tube_has_its_actual_relative_boundary_decay
      knot disk S.completion C lo hi R A B hle hR hSource hAB hA hB
  obtain ⟨L,M,_hL,hM,hRates⟩ := hRates
  have hShell := same_regular_shell_uses_original_kappa S hS C Ωb Ωr Fb Fr hFb hFr A B lo hi R hSource hAB hCover hf hr
  refine ⟨hShell,⟨M,hM,?_⟩,?_,hLine,hStokes⟩
  · intro r hrpos hrR
    have hSource_r := (coordinate_tubes_mono lo hi hrR).trans hSource
    have hMeas := punctured_tube_is_measurable C lo hi r hSource_r
    let D : ℕ → Set P := fun n => actualPuncturedAnnulus C lo hi r (originalPhysicalDyadicRadius r n)
    have hD (n : ℕ) := hShell r (originalPhysicalDyadicRadius r n)
      (dyadic_positive r hrpos n) (dyadic_below r hrpos.le n) hrR
    have hm : Monotone D := by
      intro n m hnm
      change actualPuncturedAnnulus C lo hi r _ ⊆ actualPuncturedAnnulus C lo hi r _
      rw [punctured_annulus_is_diff C lo hi r _ (dyadic_below r hrpos.le n) hSource_r,
        punctured_annulus_is_diff C lo hi r _ (dyadic_below r hrpos.le m) hSource_r]
      exact fun x hx => ⟨hx.1,fun hx' => hx.2 (punctured_tubes_mono C lo hi (dyadic_decreases r hrpos.le hnm) hx')⟩
    have hUnion : (⋃ n, D n) = actualPuncturedTube C lo hi r :=
      punctured_annuli_exhaust_true_tube C lo hi r hSource_r
    have hp := tendsto_setIntegral_of_monotone (fun n => (hD n).1) hm
      ((hf.sub hr).integrableOn (s := ⋃ n, D n))
    rw [hUnion] at hp
    have hc : Tendsto (fun n => ∫ x in D n, f x - r₀ x ∂S.measure) atTop
        (𝓝 (removedCoarseBulk A B lo hi r)) := by
      simp_rw [show ∀ n, (∫ x in D n, f x - r₀ x ∂S.measure) =
        remainingCoarseBulk A B lo hi r (originalPhysicalDyadicRadius r n) from fun n => (hD n).2]
      obtain ⟨_,Q,_,_,hq⟩ := (the_same_original_coarse_adapted_tube_has_its_actual_relative_boundary_decay
        knot disk S.completion C lo hi r A B hle hrpos hSource_r hAB hA hB).2.2.2.2.1
      apply tendsto_iff_norm_sub_tendsto_zero.2
      simp only [Real.norm_eq_abs]
      have hLim : Tendsto (fun n => Q * (originalPhysicalDyadicRadius r n)^2) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul ((dyadic_to_zero r).pow 2) (a := Q)
      exact squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) (Eventually.of_forall
        (fun n => (hq _ (dyadic_positive r hrpos n) (dyadic_below r hrpos.le n)).2.2.2.2.2.2)) hLim
    have hEq := tendsto_nhds_unique hp hc
    refine ⟨hMeas,hEq,?_⟩
    change |∫ x in actualPuncturedTube C lo hi r, (f-r₀) x ∂S.measure| ≤ M*r^2
    rw [hEq]
    exact (hRates r hrpos hrR).2.2.2.2.2.1
  · intro k hk
    let V : ℕ → Set P := fun n => actualPuncturedTube C lo hi (originalPhysicalDyadicRadius R n)
    have hV (n : ℕ) : MeasurableSet (V n) := punctured_tube_is_measurable C lo hi _
      ((coordinate_tubes_mono lo hi (dyadic_below R hR.le n)).trans hSource)
    have hA' : Antitone V := fun _ _ h => punctured_tubes_mono C lo hi (dyadic_decreases R hR.le h)
    have hInt₀ : IntegrableOn k (V 0) S.measure :=
      hk.mono_set (punctured_tubes_mono C lo hi (dyadic_below R hR.le 0))
    have ht := tendsto_setIntegral_of_antitone hV hA' ⟨0,hInt₀⟩
    rw [show ⋂ n, V n = ∅ from shrinking_true_tubes_inter_empty C lo hi R hR.le hSource, setIntegral_empty] at ht
    exact ht

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
