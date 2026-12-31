import KnotHolonomy.ProofExecution20261113.OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
import KnotHolonomy.ProofExecution20261113.PhysicalChartL2Comparison
import KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

import KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
import KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeCurvatureChartAuxiliary

noncomputable section
open Set MeasureTheory Manifold Module
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk
universe u
local notation "RankE4" => Model 4
local notation "I4" => 𝓘(ℝ, RankE4)

open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeCurvatureChartAuxiliary
open ASDSectors Function
open OriginalProductCollarBoxesSupplyTheirActualCommonFaceRefinement

private theorem nativeRankRegion_original_physical_image {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk} :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G)
      (D : Set RankE4) (q : RankE4 → RankE4) (fromChart : RankE4 → Completion.Ambient disk),
      q '' D ⊆ (extChartAt I4 a).target →
      (∀ x ∈ D, fromChart x = ((extChartAt I4 a).symm (q x)).val) →
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ''
        nativeRankRegion a (q '' D) = fromChart '' D := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a D q fromChart ht hPoint
  let e := extChartAt I4 a
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ e.source ∩ e ⁻¹' (q '' D) := hx
    obtain ⟨z, hz, hqz⟩ := hx'.2
    exact ⟨z, hz, by rw [hPoint z hz, hqz, e.left_inv hx'.1]⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' := ht (mem_image_of_mem q hx)
    refine ⟨e.symm (q x), ⟨e.map_target hx', ?_⟩, (hPoint x hx).symm⟩
    change e (e.symm (q x)) ∈ q '' D
    rw [e.right_inv hx']
    exact mem_image_of_mem q hx

private theorem same_native_rank_regions_are_the_actual_regular_part {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk} {N : ℕ}
    (W : Set (Completion.Ambient disk))
    (cells : Fin N → Set (ASDGeometry.Complement G))
    (physical : Fin N → Set (Completion.Ambient disk))
    (hW : W = ⋃ i, physical i)
    (hActual : ∀ i,
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) '' cells i = physical i) :
    ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ⁻¹' W) = ⋃ i, cells i := by
  ext x
  change x.val ∈ W ↔ x ∈ ⋃ i, cells i
  rw [hW]
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [← hActual i] at hi
    obtain ⟨y, hy, hxy⟩ := hi
    have he : y = x := Subtype.ext hxy
    exact Set.mem_iUnion.mpr ⟨i, he ▸ hy⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [← hActual i]
    exact ⟨x, hi, rfl⟩

private theorem same_capped_original_metric_rank_bulk_sum {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    ∀ {N : ℕ} (W Wcap : Set P) (cells : Fin N → Set P)
      (Ab Ar : ASDConfiguration.SmoothSU2Connection S.bundle) (bulk : Fin N → ℝ),
      let f := ASDConfiguration.kappaDensity S.bundle g Ab
      let r := ASDConfiguration.kappaDensity S.bundle g Ar
      let cap := ∫ x in Wcap, ASDConfiguration.kappaDensity S.bundle g S.reference x ∂S.measure
      Integrable f S.measure → Integrable r S.measure →
      W = ⋃ i, cells i → (∀ i, MeasurableSet (cells i)) →
      Pairwise (AEDisjoint S.measure on cells) →
      (∀ i, bulk i = ∫ x in cells i, f x - r x ∂S.measure) →
      ∀ (kb kr : ℤ),
      (kb : ℝ) = cap + (∫ x in W, f x ∂S.measure) →
      (kr : ℝ) = cap + (∫ x in W, r x ∂S.measure) →
      (kb : ℝ) - (kr : ℝ) = ∑ i, bulk i := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel _
  let g := S.metricData.metric
  intro _ _ _ N W Wcap cells Ab Ar bulk f r cap hf hr hW hC hDisjoint hBulk kb kr hk hr'
  calc
    (kb : ℝ) - (kr : ℝ) = (∫ x in W, f x ∂S.measure) -
        (∫ x in W, r x ∂S.measure) := by
      rw [hk, hr']
      ring
    _ = ∫ x in W, f x - r x ∂S.measure :=
      (integral_sub (hf.integrableOn (s := W)) (hr.integrableOn (s := W))).symm
    _ = ∑ i, ∫ x in cells i, f x - r x ∂S.measure := by
      rw [hW, Measure.restrict_iUnion_ae hDisjoint (fun i => (hC i).nullMeasurableSet),
        Measure.sum_fintype]
      exact integral_finsetSum_measure (fun _ _ => (hf.sub hr).integrableOn)
    _ = ∑ i, bulk i := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hBulk i).symm

open private integral_signed_jacobian from
  KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues

private def rank_pull_gauge (q : RankE4 → RankE4) (g h : RankE4 → RankMatrix)
    (A : RankForm) (i : Fin 4) (x : RankE4) : RankMatrix :=
  g x * (∑ j : Fin 4, (fderiv ℝ q x (rbasis i)) j • A j (q x)) * h x -
    fderiv ℝ g x (rbasis i) * h x

private theorem actual_rank_rechart_bulk_positive
    (O V : Set RankE4) (q : RankE4 → RankE4) (A B : RankForm) (g h : RankE4 → RankMatrix)
    (hO : IsOpen O) (hV : IsOpen V) (hMap : MapsTo q O V) (hq : ContDiffOn ℝ ∞ q O)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (hg : ContDiffOn ℝ ∞ g O) (hh : ContDiffOn ℝ ∞ h O)
    (hInv : ∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1)
    (D : Set RankE4) (hD : MeasurableSet D) (hDO : D ⊆ O) (hInj : InjOn q D)
    (hPos : ∀ x ∈ D, 0 ≤ LinearMap.det (fderiv ℝ q x).toLinearMap) :
    (∫ x in D, rank_read (rank_pull_gauge q g h A) x -
        rank_read (rank_pull_gauge q g h B) x) =
      ∫ y in q '' D, rank_read A y - rank_read B y := by
  have hWa := (OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
    O V q A g h hO hV hMap hq (fun i => (hAB i).1) hg hh hInv).2.2.2
  have hWb := (OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
    O V q B g h hO hV hMap hq (fun i => (hAB i).2) hg hh hInv).2.2.2
  have hd (x : RankE4) (hx : x ∈ D) :
      rank_read (rank_pull_gauge q g h A) x - rank_read (rank_pull_gauge q g h B) x =
        LinearMap.det (fderiv ℝ q x).toLinearMap * (rank_read A (q x) - rank_read B (q x)) := by
    have hA : rank_wedge (rank_pull_gauge q g h A) x =
        ((LinearMap.det (fderiv ℝ q x).toLinearMap : ℝ) : ℂ) * rank_wedge A (q x) :=
      hWa x (hDO hx)
    have hB : rank_wedge (rank_pull_gauge q g h B) x =
        ((LinearMap.det (fderiv ℝ q x).toLinearMap : ℝ) : ℂ) * rank_wedge B (q x) :=
      hWb x (hDO hx)
    unfold rank_read
    simp only [hA, hB, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  calc
    _ = ∫ x in D, LinearMap.det (fderiv ℝ q x).toLinearMap *
          (rank_read A (q x) - rank_read B (q x)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD] with x hx
      exact hd x hx
    _ = _ := by
      have hDeriv : ∀ x ∈ D, HasFDerivWithinAt q (fderiv ℝ q x) D x := by
        intro x hx
        exact (((hq x (hDO hx)).contDiffAt (hO.mem_nhds (hDO hx))).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt
      simpa only [one_mul] using integral_signed_jacobian (volume : Measure RankE4) q
        (fun y => rank_read A y - rank_read B y) D 1 hD hDeriv hInj (Or.inl rfl)
        (fun x hx => by simpa only [one_mul] using hPos x hx)


set_option linter.unusedVariables false in
abbrev ActualLocatedRankBulkWithPair := NativeWitnessAuxiliary.ActualLocatedRankBulkWithPair

private def OriginalNativeRankChartPairRead {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (a : ASDGeometry.Complement S.completion) (C : Set RankE4) (A B : RankForm) : Prop := by
  let G := S.completion
  let E := S.bundle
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
  exact ∀ z ∈ C,
    let x := (extChartAt I4 a).symm z
    let v := chartFrame a z
    0 < ASDGeometry.orientationForm G x v ∧
    ∃ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber x),
      (∀ i j : Fin 4, LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd _ (Fb x ![v i, v j])).toLinearMap = rank_curv A i j z) ∧
      (∀ i j : Fin 4, LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd _ (Fr x ![v i, v j])).toLinearMap = rank_curv B i j z)

private theorem actual_relative_native_rank_chart_integral
    {knot : Representative} {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (Ωb Ωr : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (hFb : ASDClosedGraph.CurvatureRepresents S.bundle Ωb.val.val Fb)
    (hFr : ASDClosedGraph.CurvatureRepresents S.bundle Ωr.val.val Fr) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (a : ASDGeometry.Complement S.completion) (C : Set RankE4) (A B : RankForm),
      IsCompact C → C ⊆ (extChartAt I4 a).target →
      OriginalNativeRankChartPairRead S Fb Fr a C A B →
      let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
      let r := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
      (∫ z in C, AdjointCoordinateDensity.density S.completion S.metricData.metric a z *
        (f ((extChartAt I4 a).symm z) - r ((extChartAt I4 a).symm z))) =
          ∫ z in C, rank_read A z - rank_read B z := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a C A B hC hCT hNative f r
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
  obtain ⟨hOrient, o, hBefore, hResidual⟩ := hNative z hz
  have hb := actual_rank_native_connection_chart_read S.bundle S.metricData.metric Ωb Fb
    hFb a A z (hCT hz) hOrient o hBefore
  have hr := actual_rank_native_connection_chart_read S.bundle S.metricData.metric Ωr Fr
    hFr a B z (hCT hz) hOrient o hResidual
  let q := (extChartAt I4 a).symm z
  let d := AdjointCoordinateDensity.density G S.metricData.metric a z
  change d * (f q - r q) = _
  calc
    d * (f q - r q) = f q * d - r q * d := by ring
    _ = rank_read A z - rank_read B z :=
      congrArg₂ (fun x y : ℝ => x - y) hb hr

private theorem actual_native_located_rank_box
    {knot : Representative} {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (Ωb Ωr : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (hFb : ASDClosedGraph.CurvatureRepresents S.bundle Ωb.val.val Fb)
    (hFr : ASDClosedGraph.CurvatureRepresents S.bundle Ωr.val.val Fr) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (fromChart : RankE4 → Completion.Ambient disk) (a : ASDGeometry.Complement S.completion)
      (O V : Set RankE4) (q : RankE4 → RankE4) (A B : RankForm) (g h : RankE4 → RankMatrix)
      (lo hi : Fin 4 → ℝ) (bulk : ℝ) (face : Fin 4 → Bool → ℝ) (marked : Fin 4 → Bool → Prop)
      (domain : Fin 4 → Bool → Set (Fin 3 → ℝ)) (trace : Fin 4 → Bool → (Fin 3 → ℝ) → ℝ),
      let D := rankBox lo hi
      let C := q '' D
      let Wloc := nativeRankRegion a C
      let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
      let r := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
      IsOpen O → IsOpen V → V ⊆ (extChartAt I4 a).target →
      MapsTo q O V → ContDiffOn ℝ ∞ q O →
      (∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
      ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
      (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
      InjOn q D → (∀ x ∈ D, 0 ≤ LinearMap.det (fderiv ℝ q x).toLinearMap) →
      (∀ x ∈ D, fromChart x = ((extChartAt I4 a).symm (q x)).val) →
      OriginalNativeRankChartPairRead S Fb Fr a C A B →
      Integrable f S.measure → Integrable r S.measure →
      ActualLocatedRankBulkWithPair O bulk face marked domain trace lo hi
        (rank_pull_gauge q g h A) (rank_pull_gauge q g h B) →
      ActualLocatedRankTwoBoxReadWithTrace O bulk face marked domain trace lo hi ∧
      IsCompact Wloc ∧
      ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) '' Wloc =
        fromChart '' D) ∧
      (bulk = ∫ x in Wloc, f x - r x ∂S.measure) ∧
      ((∫ x in Wloc, f x - r x ∂S.measure) = ∑ i : Fin 4, (face i true - face i false)) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro fromChart a O V q A B g h lo hi bulk face marked domain trace D C Wloc f r
    hO hV hTarget hMaps hq hAB hg hh hInv hInj hPos hPhysical hNative hb hr hRead
  obtain ⟨hOld, hD, hIn, hReadInt, hFaceSum⟩ :=
    actual_rank_box_from_matching_pair O bulk face marked domain trace lo hi
      (rank_pull_gauge q g h A) (rank_pull_gauge q g h B) hO hRead
  have hC : IsCompact C := hD.image_of_continuousOn (hq.continuousOn.mono hIn)
  have hCT : C ⊆ (extChartAt I4 a).target := by
    rintro z ⟨x, hx, rfl⟩
    exact hTarget (hMaps (hIn hx))
  have hMeas := actual_native_rank_restricted_integral S hS a C
    (fun x => f x - r x) hC hCT (hb.sub hr)
  have hChartRead := actual_relative_native_rank_chart_integral S Ωb Ωr Fb Fr hFb hFr
    a C A B hC hCT hNative
  have hCOV := actual_rank_rechart_bulk_positive O V q A B g h hO hV hMaps hq hAB hg hh hInv
    D hD.measurableSet hIn hInj hPos
  have hEqual : bulk = ∫ x in Wloc, f x - r x ∂S.measure := by
    exact hReadInt.trans (hCOV.trans (hMeas.trans hChartRead).symm)
  exact ⟨hOld, nativeRankRegion_compact a C hC hCT,
    nativeRankRegion_original_physical_image a D q fromChart hCT hPhysical,
    hEqual, hEqual.symm.trans hFaceSum⟩

open Filter OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces
open OriginalPhysicalAtlasCutBoxesHaveTheirActualCommonInternalFaces
open OriginalPhysicalAtlasCutBoxesHaveTheirActualVanishingOuterFaces
open OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes
open OriginalPhysicalAtlasPartitionSuppliesItsActualRelativeBoundary
open OriginalWeightedAxisIntegralsKeepTheirActualOrientedChartValues

open private signedRead from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces
open private cAxis axisCell sourceCell localAxisConnection from
  KnotHolonomy.ProofExecution20261113.OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk

set_option linter.unusedVariables false in
def ExpectedWholeB2747 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let A := ASDAdjoint.AdjointModel
  let V := SU2Model
  let Op := V →L[ℂ] V
  let Mat := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun j : Fin 2 => (EuclideanSpace.single j (1 : ℂ) : V)
  let toOp : A → Op := ASDAdjoint.AdjointFiber.toEnd V
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
  let SU := fun (g : Op) =>
    (∀ v w : V, inner ℂ (g v) (g w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (g v) (g w) = twoDet v w
  ∀ (knot : Representative) (disk : ImmersedDisk knot) (ν : ℕ) (omega : ℝ)
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeometry : S.GeometryConditions),
    let G := S.completion
    let M := Completion.Ambient disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ [SigmaCompactSpace M] (I : Type) [Fintype I],
    ∀ (physicalCore : Set M) (physicalCover : I → Set M) (fromChart : I → E → M),
    IsCompact physicalCore → (∀ j, IsOpen (physicalCover j)) →
    physicalCore ⊆ ⋃ j, physicalCover j →
    ∀
    (K U Z F : I → Set E) (retract : I → E → E) (log : I → E → A)
    (cartan : I → A →L[ℝ] A) (χ η : I → E → ℝ)
    (overlap : I → I → Set E) (rechart : I → I → E → E)
    (changeFrame : I → I → E → A →L[ℝ] A)
    (radius ε : ℝ)
    (original : I → E → Op) (c firstLine : I → Op)
    (frame frameInv : I → I → E → Op)
    (Oaxis : I → Set E2) (axisEmbed : I → E2 → E),
    (∀ i, IsOpen (Oaxis i) ∧ MapsTo (axisEmbed i) (Oaxis i) (Z i) ∧
      ContDiffOn ℝ ∞ (axisEmbed i) (Oaxis i)) →
    (∀ i, ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fromChart i) (U i)) →
    (∀ i x, x ∈ K i → fromChart i x ∈ physicalCore) →
    (∀ i j x, x ∈ U i → fromChart i x ∈ physicalCover j → x ∈ overlap i j) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      fromChart j (rechart i j x) = fromChart i x) →
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i ∧ Z i ⊆ K i ∧ F i ⊆ K i) →
    (∀ i, ContinuousOn (log i) (U i) ∧ ContDiff ℝ ∞ (retract i) ∧
      ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i z, z ∈ Z i → retract i z = z ∧ χ i z = 1) →
    (∀ i x, x ∈ K i → χ i x ≠ 0 → retract i x ∈ Z i) →
    (∀ i x, x ∈ K i → 0 ≤ χ i x ∧ χ i x ≤ 1 ∧ 0 ≤ η i x ∧ η i x ≤ 1) →
    (∀ i x, x ∈ F i → η i x = 0) →
    (∀ i x, x ∈ K i → η i x • log i x = log i x) →
    (∀ i a, cartan i (cartan i a) = cartan i a) →
    (∀ i z, z ∈ Z i → cartan i (log i z) = log i z) →
    (∀ i j, IsOpen (overlap i j) ∧ ContDiffOn ℝ ∞ (rechart i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (changeFrame i j) (overlap i j)) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      rechart i j x ∈ K j ∧
      changeFrame i j x (log j (rechart i j x)) = log i x ∧
      ∀ a : A, ‖changeFrame i j x a‖ = ‖a‖) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j → fromChart i x ∈ physicalCover k →
      rechart j k (rechart i j x) = rechart i k x ∧
      (changeFrame i j x).comp (changeFrame j k (rechart i j x)) = changeFrame i k x) →
    (∀ i j z, z ∈ Z i → fromChart i z ∈ physicalCover j → rechart i j z ∈ Z j ∧
      ∀ a : A, cartan i (changeFrame i j z a) = changeFrame i j z (cartan j a)) →
    (∀ i j x, x ∈ F i → fromChart i x ∈ physicalCover j → rechart i j x ∈ F j) →
    0 < ε → ε ≤ radius / 2 → (∀ i x, x ∈ K i → ‖log i x‖ ≤ radius / 2) →
    (∀ i v, firstLine i v = EuclideanSpace.single (0 : Fin 2) (v 0)) →
    (∀ i a, cartan i a = a → Commute (firstLine i) (toOp a)) →
    (∀ i, SU (c i) ∧ Commute (firstLine i) (c i)) →
    (∀ i x, x ∈ K i → original i x = c i * NormedSpace.exp (toOp (log i x))) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      SU (frame i j x) ∧ frame i j x * frameInv i j x = 1 ∧
      frameInv i j x * frame i j x = 1 ∧
      SemiconjBy (frame i j x) (c j) (c i) ∧
      ∀ a, SemiconjBy (frame i j x) (toOp a) (toOp (changeFrame i j x a))) →
    ∃ (ρ : SmoothPartitionOfUnity I (𝓘(ℝ, E)) M physicalCore)
      (localSmooth smooth : I → E → A),
      ρ.IsSubordinate physicalCover ∧
      let weight := fun i j x => ρ j (fromChart i x)
      (∀ i j, ContDiffOn ℝ ∞ (weight i j) (U i) ∧
        tsupport (weight i j) ∩ U i ⊆ overlap i j) ∧
      (∀ i x, x ∈ K i → (∀ j, 0 ≤ weight i j x) ∧ (∑ j : I, weight i j x) = 1) ∧
      (∀ i j k x, x ∈ K i → x ∈ overlap i j →
        weight i k x = weight j k (rechart i j x)) ∧
      (∀ i x, x ∈ U i → fromChart i x ∈ interior physicalCore →
        (∑ j : I, fderiv ℝ (weight i j) x) = 0) ∧
      (∀ i, ContDiff ℝ ∞ (localSmooth i)) ∧
      (∀ i x, smooth i x =
        ∑ j : I, weight i j x • changeFrame i j x (localSmooth j (rechart i j x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (smooth i) (U i)) ∧
      (∀ i x, x ∈ K i → ‖smooth i x - log i x‖ < ε) ∧
      let path := fun i (p : ℝ × E) => (1 - p.1) • log i p.2 + p.1 • smooth i p.2
      let H := fun i (p : ℝ × E) => c i * NormedSpace.exp (toOp (path i p))
      let smoothGauge := fun i x => c i * NormedSpace.exp (toOp (smooth i x))
      (∀ i, ContDiffOn ℝ ∞ (smoothGauge i) (U i)) ∧
      (∀ i, ContinuousOn (H i) (Icc (0 : ℝ) 1 ×ˢ K i)) ∧
      (∀ i x, x ∈ K i → H i (0, x) = original i x ∧ H i (1, x) = smoothGauge i x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ K i → SU (H i (t,x)) ∧ ‖path i (t,x)‖ < radius) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j x, x ∈ K i → x ∈ overlap i j →
        H i (t,x) = frame i j x * H j (t,rechart i j x) * frameInv i j x) ∧
      (∀ i j x, x ∈ K i → x ∈ overlap i j →
        smoothGauge i x = frame i j x * smoothGauge j (rechart i j x) * frameInv i j x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Z i →
        Commute (firstLine i) (H i (t,z)) ∧
        ∀ v : V, H i (t,z) (EuclideanSpace.single (0 : Fin 2) (v 0)) =
          EuclideanSpace.single (0 : Fin 2) ((H i (t,z)) v 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ F i → H i (t,x) = c i) ∧
      (∀ i x, SU (smoothGauge i x)) ∧
      ∃ (matrix : Op →L[ℝ] Mat) (axisPhase : I → E2 → Circle),
        (∀ f i j, matrix f i j = f (b j) i) ∧
        matrix 1 = 1 ∧ (∀ f g : Op, matrix (f * g) = matrix f * matrix g) ∧
        let g := fun i x => matrix (smoothGauge i x)
        let h := fun i x => (g i x)ᴴ
        (∀ i, ContDiffOn ℝ ∞ (g i) (U i) ∧ ContDiffOn ℝ ∞ (h i) (U i) ∧
          ∀ x ∈ U i, g i x * h i x = 1 ∧ h i x * g i x = 1 ∧ (g i x).det = 1) ∧
        (∀ i j x, x ∈ K i → x ∈ overlap i j →
          g i x = matrix (frame i j x) * g j (rechart i j x) * matrix (frameInv i j x)) ∧
        (∀ i x, x ∈ F i → g i x = matrix (c i)) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun z => (axisPhase i z : ℂ)) (Oaxis i) ∧
          (∀ z ∈ Oaxis i,
            (axisPhase i z : ℂ) = g i (axisEmbed i z) 0 0 ∧
            g i (axisEmbed i z) = Matrix.diagonal ![(axisPhase i z : ℂ), (axisPhase i z : ℂ)⁻¹]) ∧
          (∀ z ∈ Oaxis i, ∀ w : E2, fderiv ℝ (fun y => (axisPhase i y : ℂ)) z w =
            fderiv ℝ (fun y => g i (axisEmbed i y) 0 0) z w) ∧
          ∀ z ∈ Oaxis i, axisEmbed i z ∈ F i → (axisPhase i z : ℂ) = matrix (c i) 0 0) ∧
        let gauge4 := g
        let inverse4 := h
        let gauge2 := axisPhase
        ∃ form : RelativeRankForm,
        (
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
            let E3 := EuclideanSpace ℝ (Fin 3);
            let e := fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : E3);
            let normChar := fun z : ℂ => z.re / (8 * Real.pi ^ 2);
            let density := fun (A B : OneForm) (x : E4) => normChar (wedge A x - wedge B x);
              (∀ (A B : OneForm) (x : E4) (i j k : Fin 4), form A B x ![b i, b j, b k] = T A B i j k x) ∧
              ∀ (c : I) (V : Set E4) (q : E4 → E4) (A B Acommon Bcommon : OneForm) (χ η : E4 → ℝ),
                let O := U c
                let g := gauge4 c
                let h := inverse4 c
                IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
                ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
                let pull := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • C j (q x);
                let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  g x * pull C i x * h x - d i g x * h x;
                let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x;
                let patchSrc := fun (C D : OneForm) i x =>
                  (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x;
                let A₀ := patch A Acommon;
                let B₀ := patch B Bcommon;
                let A' := patchSrc A Acommon;
                let B' := patchSrc B Bcommon;
                (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
                (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
                (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
                (∀ x ∈ O, density A' B' x = (LinearMap.det (fderiv ℝ q x).toLinearMap) * density A₀ B₀ (q x)) ∧
                (∀ x ∈ O, ∀ v : Fin 3 → E4,
                  η (q x) * normChar (form A' B' x v) =
                    η (q x) * normChar (form A₀ B₀ (q x) (fun i => fderiv ℝ q x (v i)))) ∧
                (∀ (D : Set E4) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                  (∫ x in D, η (q x) * density A' B' x) =
                    sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
                ∀ (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3),
                  IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                  ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                  EqOn (q ∘ src) (dst ∘ ψ) U →
                  let left := fun z : E3 => η (q (src z)) *
                    normChar (form A' B' (src z) (fun i => fderiv ℝ src z (e i)));
                  let right := fun z : E3 => η (dst z) *
                    normChar (form A₀ B₀ (dst z) (fun i => fderiv ℝ dst z (e i)));
                  (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                  ∀ (D : Set E3) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                    (sign = 1 ∨ sign = -1) →
                    (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                    (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        ) ∧ (
            let E2 := EuclideanSpace ℝ (Fin 2)
            let OneForm := Fin 2 → E2 → ℂ
            let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
            let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
            let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
            let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
            let E1 := EuclideanSpace ℝ (Fin 1)
            let b := fun i : Fin 1 => (EuclideanSpace.single i (1 : ℝ) : E1)
            let density := fun (A B : OneForm) (x : E2) => firstChern (curv A x - curv B x)
            let rel := fun (A B : OneForm) (x : E2) (v : E2) =>
              firstChern (∑ i : Fin 2, (v i) • (A i x - B i x))
            ∀ (c : I) (V : Set E2) (q : E2 → E2) (A B Acommon Bcommon : OneForm) (χ η : E2 → ℝ),
              let O := Oaxis c
              let g := gauge2 c
              IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
              ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
              let pull := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                ∑ j : Fin 2, (fderiv ℝ q x (e i)) j • C j (q x)
              let transform := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                (g x : ℂ) * pull C i x * (g x : ℂ)⁻¹ -
                  d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹
              let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x
              let patchSrc := fun (C D : OneForm) i x =>
                (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x
              let A₀ := patch A Acommon
              let B₀ := patch B Bcommon
              let A' := patchSrc A Acommon
              let B' := patchSrc B Bcommon
              (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
              (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
              (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
              (∀ x ∈ O, density A' B' x = LinearMap.det (fderiv ℝ q x).toLinearMap * density A₀ B₀ (q x)) ∧
              (∀ x ∈ O, ∀ v : E2,
                η (q x) * rel A' B' x v = η (q x) * rel A₀ B₀ (q x) (fderiv ℝ q x v)) ∧
              (∀ (D : Set E2) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                (sign = 1 ∨ sign = -1) →
                (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                (∫ x in D, η (q x) * density A' B' x) =
                  sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
              ∀ (U W : Set E1) (src dst : E1 → E2) (ψ : E1 → E1),
                IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                EqOn (q ∘ src) (dst ∘ ψ) U →
                let left := fun z : E1 => η (q (src z)) * rel A' B' (src z) (fderiv ℝ src z (b 0))
                let right := fun z : E1 => η (dst z) * rel A₀ B₀ (dst z) (fderiv ℝ dst z (b 0))
                (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                ∀ (D : Set E1) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                  (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        ) ∧
        (∀ (c : I) (O : Set E), IsOpen O → O ⊆ K c →
          ActualRankTwoPartitionBoundary I O (weight c)) ∧
        (∀ c : I,
          ActualOrderedLinePartitionBoundary I (Oaxis c) (fun j => weight c j ∘ axisEmbed c)) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ),
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualRankTwoBoxRead (O₄ p c) (bulk₄ p c) (face₄ p c)) →
          (∀ p c, ActualOrderedLineBoxRead (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c)) →
          OrientedPartFaceRead cells₄ paired₄ outside₄ left right part T₃ k face₄ →
          OrientedPartFaceRead cells₂ paired₂ outside₂ left right part T₁ m face₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop),
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualRankTwoBoxReadWithOuterAgreement (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)) →
          (∀ p c, ActualOrderedLineBoxReadWithOuterAgreement (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c) (marked₂ p c)) →
          OrientedPartFaceReadWithOuterMarks cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ →
          OrientedPartFaceReadWithOuterMarks cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (lo₄ hi₄ : ∀ p, Fin (cells₄ p) → Fin 4 → ℝ)
          (lo₂ hi₂ : ∀ p, Fin (cells₂ p) → Fin 2 → ℝ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop)
          (domain₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Set (Fin 3 → ℝ))
          (domain₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Set (Fin 1 → ℝ))
          (trace₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → (Fin 3 → ℝ) → ℝ)
          (trace₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → (Fin 1 → ℝ) → ℝ),
          let P₄ := fun p (x y : Fin (cells₄ p) × Fin 4 × Bool) =>
            ActualRegularRechartedFace U gauge4 inverse4 form fromChart rechart
              (chart₄ p x.1) (chart₄ p y.1)
              (boxFacePoint (lo₄ p x.1) (hi₄ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₄ p y.1) (hi₄ p y.1) y.2.1 y.2.2)
              (domain₄ p x.1 x.2.1 x.2.2) (domain₄ p y.1 y.2.1 y.2.2)
              (signedRead trace₄ p x) (signedRead trace₄ p y)
          let P₂ := fun p (x y : Fin (cells₂ p) × Fin 2 × Bool) =>
            ActualAxisRechartedFace Oaxis axisEmbed gauge2 fromChart rechart
              (chart₂ p x.1) (chart₂ p y.1)
              (boxFacePoint (lo₂ p x.1) (hi₂ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₂ p y.1) (hi₂ p y.1) y.2.1 y.2.2)
              (domain₂ p x.1 x.2.1 x.2.2) (domain₂ p y.1 y.2.1 y.2.2)
              (signedRead trace₂ p x) (signedRead trace₂ p y)
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualLocatedRankTwoBoxReadWithTrace (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)
              (domain₄ p c) (trace₄ p c) (lo₄ p c) (hi₄ p c)) →
          (∀ p c, ActualLocatedOrderedLineBoxReadWithTrace (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c)
              (marked₂ p c) (domain₂ p c) (trace₂ p c) (lo₂ p c) (hi₂ p c)) →
          PhysicalReparametrizedPartFaces cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ P₄ →
          PhysicalReparametrizedPartFaces cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ P₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (Ωb Ωr : SurfaceCurvature G)
          (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (lo₄ hi₄ : ∀ p, Fin (cells₄ p) → Fin 4 → ℝ)
          (lo₂ hi₂ : ∀ p, Fin (cells₂ p) → Fin 2 → ℝ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop)
          (domain₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Set (Fin 3 → ℝ))
          (domain₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Set (Fin 1 → ℝ))
          (trace₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → (Fin 3 → ℝ) → ℝ)
          (trace₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → (Fin 1 → ℝ) → ℝ)
          (toW : PuncturedSource disk → M) (Waxis : Fin nParts → Set (PuncturedSource disk))
          (capAxis : Fin nParts → ℝ) (canA canB : AxisForm)
          (axisQ : ∀ p, Fin (cells₂ p) → Plane 2 → Plane 2)
          (axisV : ∀ p, Fin (cells₂ p) → Set (Plane 2))
          (ΩBeforeRank ΩResidualRank : ASDConfiguration.SmoothSU2Connection S.bundle)
          (FBeforeRank FResidualRank : ASDClosedGraph.TwoForm S.bundle)
          (Wrank : Fin nParts → Set M) (WcapRank : Fin nParts → Set (ASDGeometry.Complement G))
          (rankCenter : ∀ p, Fin (cells₄ p) → ASDGeometry.Complement G)
          (rankQ : ∀ p, Fin (cells₄ p) → E → E)
          (rankV : ∀ p, Fin (cells₄ p) → Set E)
          (rankBefore rankResidual : ∀ p, Fin (cells₄ p) → RankForm),
          let rankCell := fun p (c : Fin (cells₄ p)) =>
            nativeRankRegion (rankCenter p c) (rankQ p c '' rankBox (lo₄ p c) (hi₄ p c))
          let Wregular := fun p => (Subtype.val : ASDGeometry.Complement G → M) ⁻¹' Wrank p
          let rankKappaBefore := ASDConfiguration.kappaDensity S.bundle S.metricData.metric ΩBeforeRank
          let rankKappaResidual := ASDConfiguration.kappaDensity S.bundle S.metricData.metric ΩResidualRank
          let rankCap := fun p =>
            ∫ x in WcapRank p, ASDConfiguration.kappaDensity S.bundle S.metricData.metric S.reference x ∂S.measure
          let P₄ := fun p (x y : Fin (cells₄ p) × Fin 4 × Bool) =>
            ActualRegularRechartedFace U gauge4 inverse4 form fromChart rechart
              (chart₄ p x.1) (chart₄ p y.1)
              (boxFacePoint (lo₄ p x.1) (hi₄ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₄ p y.1) (hi₄ p y.1) y.2.1 y.2.2)
              (domain₄ p x.1 x.2.1 x.2.2) (domain₄ p y.1 y.2.1 y.2.2)
              (signedRead trace₄ p x) (signedRead trace₄ p y)
          let P₂ := fun p (x y : Fin (cells₂ p) × Fin 2 × Bool) =>
            ActualAxisRechartedFace Oaxis axisEmbed gauge2 fromChart rechart
              (chart₂ p x.1) (chart₂ p y.1)
              (boxFacePoint (lo₂ p x.1) (hi₂ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₂ p y.1) (hi₂ p y.1) y.2.1 y.2.2)
              (domain₂ p x.1 x.2.1 x.2.2) (domain₂ p y.1 y.2.1 y.2.2)
              (signedRead trace₂ p x) (signedRead trace₂ p y)
          SurfaceIntegrability G Ωb → SurfaceIntegrability G Ωr →
          (∀ x : PuncturedSource disk, cAxis canA (x : Plane 2) = -monopoleDensity G Ωb x / 2) →
          (∀ x : PuncturedSource disk, cAxis canB (x : Plane 2) = -monopoleDensity G Ωr x / 2) →
          ASDClosedGraph.CurvatureRepresents S.bundle ΩBeforeRank.val.val FBeforeRank →
          ASDClosedGraph.CurvatureRepresents S.bundle ΩResidualRank.val.val FResidualRank →
          Integrable rankKappaBefore S.measure → Integrable rankKappaResidual S.measure →
          (∀ p c,
            let loc := chart₄ p c
            let a := rankCenter p c
            let q := rankQ p c
            let D := rankBox (lo₄ p c) (hi₄ p c)
            let A := rankBefore p c
            let B := rankResidual p c
            IsOpen (O₄ p c) ∧ O₄ p c ⊆ K loc ∧
            IsOpen (rankV p c) ∧ rankV p c ⊆ (extChartAt I4 a).target ∧
            MapsTo q (O₄ p c) (rankV p c) ∧ ContDiffOn ℝ ∞ q (O₄ p c) ∧
            (∀ i, ContDiffOn ℝ ∞ (A i) (rankV p c) ∧ ContDiffOn ℝ ∞ (B i) (rankV p c)) ∧
            InjOn q D ∧ (∀ x ∈ D, 0 ≤ LinearMap.det (fderiv ℝ q x).toLinearMap) ∧
            (∀ x ∈ D, fromChart loc x = ((extChartAt I4 a).symm (q x)).val) ∧
            OriginalNativeRankChartPairRead S FBeforeRank FResidualRank a (q '' D) A B ∧
            ActualLocatedRankBulkWithPair (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)
              (domain₄ p c) (trace₄ p c) (lo₄ p c) (hi₄ p c)
              (rank_pull_gauge q (gauge4 loc) (inverse4 loc) A)
              (rank_pull_gauge q (gauge4 loc) (inverse4 loc) B)) →
          (∀ p c, IsOpen (axisV p c) ∧ MapsTo (axisQ p c) (Oaxis (chart₂ p c)) (axisV p c) ∧
            ContDiffOn ℝ ∞ (axisQ p c) (Oaxis (chart₂ p c)) ∧
            (∀ i, ContDiffOn ℝ ∞ (canA i) (axisV p c) ∧ ContDiffOn ℝ ∞ (canB i) (axisV p c)) ∧
            InjOn (axisQ p c) (pack '' Icc (lo₂ p c) (hi₂ p c)) ∧
            (∀ z ∈ pack '' Icc (lo₂ p c) (hi₂ p c), 0 ≤ (fderiv ℝ (axisQ p c) z).toLinearMap.det) ∧
            axisCell (axisQ p c) (lo₂ p c) (hi₂ p c) ⊆ PuncturedSource disk ∧
            (∀ z ∈ pack '' Icc (lo₂ p c) (hi₂ p c), ∃ hz : axisQ p c z ∈ PuncturedSource disk,
              fromChart (chart₂ p c) (axisEmbed (chart₂ p c) z) = toW ⟨axisQ p c z, hz⟩) ∧
            ActualLocatedAxisBulkWithPair (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c)
              (marked₂ p c) (domain₂ p c) (trace₂ p c) (lo₂ p c) (hi₂ p c)
              (localAxisConnection (axisQ p c) (gauge2 (chart₂ p c)) canA)
              (localAxisConnection (axisQ p c) (gauge2 (chart₂ p c)) canB)) →
          PhysicalReparametrizedPartFaces cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ P₄ →
          PhysicalReparametrizedPartFaces cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ P₂ →
          (∀ p, Wrank p = ⋃ c, fromChart (chart₄ p c) '' rankBox (lo₄ p c) (hi₄ p c)) →
          (∀ p, Pairwise (AEDisjoint S.measure on (rankCell p))) →
          (∀ p, (kb p : ℝ) = rankCap p + ∫ x in Wregular p, rankKappaBefore x ∂S.measure) →
          (∀ p, (kr p : ℝ) = rankCap p + ∫ x in Wregular p, rankKappaResidual x ∂S.measure) →
          (∀ p, Waxis p = ⋃ c, sourceCell disk (axisQ p c) (lo₂ p c) (hi₂ p c)) →
          (∀ p, Pairwise (AEDisjoint (properSourceAreaMeasure disk) on
            (fun c => sourceCell disk (axisQ p c) (lo₂ p c) (hi₂ p c)))) →
          (∀ p, (mb p : ℝ) = capAxis p + ∫ x in Waxis p, -monopoleDensity G Ωb x / 2
            ∂properSourceAreaMeasure disk) →
          (∀ p, (mr p : ℝ) = capAxis p + ∫ x in Waxis p, -monopoleDensity G Ωr x / 2
            ∂properSourceAreaMeasure disk) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) ∧
          (∀ p c, (Subtype.val : ASDGeometry.Complement G → M) '' rankCell p c =
              fromChart (chart₄ p c) '' rankBox (lo₄ p c) (hi₄ p c)) ∧
          (∀ p c, (∫ x in rankCell p c, rankKappaBefore x - rankKappaResidual x ∂S.measure) =
              ∑ i : Fin 4, (face₄ p c i true - face₄ p c i false)) ∧
          (∀ p c, Measure.map (axisQ p c)
              ((volume.restrict (pack '' Icc (lo₂ p c) (hi₂ p c))).withDensity
                (fun z => ENNReal.ofReal |(fderiv ℝ (axisQ p c) z).toLinearMap.det|)) =
            Measure.map (Subtype.val : PuncturedSource disk → Plane 2)
              ((properSourceAreaMeasure disk).restrict (sourceCell disk (axisQ p c) (lo₂ p c) (hi₂ p c)))) ∧
          (
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem the_same_original_metric_volume_rank_two_boxes_supply_their_actual_physical_bulk :
    ExpectedWholeB2747.{u} := by
  delta ExpectedWholeB2747
  intro E E2 A V Op Mat b toOp twoDet SU knot disk ν omega S hGeometry G M _ I _
    physicalCore physicalCover fromChart
    hCoreCompact hCoverOpen hCover K U Z F retract log cartan η χ overlap rechart changeFrame
    radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
    hFrom hFromCore hIntoOverlap hPhysicalRead
    hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
    hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
    hFirst hCartComm hSUc hOriginal hFrame
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  obtain ⟨ψ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase, form, hPatch4, hPatch2, hBox4, hBox2,
    hStokes, hStokesOuter, hStokesSigned, hActualOrderedAxis⟩ :=
    OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk.the_same_original_proper_source_axis_boxes_supply_their_actual_physical_bulk.{0}
      M I physicalCore physicalCover fromChart hCoreCompact hCoverOpen hCover
      K U Z F retract log cartan η χ overlap rechart changeFrame
      radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
      hFrom hFromCore hIntoOverlap hPhysicalRead
      hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
      hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
      hFirst hCartComm hSUc hOriginal hFrame
  refine ⟨ψ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase, form, hPatch4, hPatch2,
    hBox4, hBox2, hStokes, hStokesOuter, hStokesSigned, ?_⟩
  intro Ωb Ωr β _ nParts nFaces left right part T₀ T₁ k m kb kr mb mr
    cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ lo₄ hi₄ lo₂ hi₂
    chart₄ chart₂ O₄ bulk₄ bulk₂ face₄ face₂ marked₄ marked₂ domain₄ domain₂ trace₄ trace₂
    toW Waxis capAxis canA canB axisQ axisV
    ΩBeforeRank ΩResidualRank FBeforeRank FResidualRank Wrank WcapRank
    rankCenter rankQ rankV rankBefore rankResidual rankCell Wregular rankKappaBefore rankKappaResidual rankCap
    P₄ P₂ hΩb hΩr hCanonicalBefore hCanonicalResidual
    hRepB hRepR hIntB hIntR hRankLocal hAxisData hFaces4 hFaces2
    hUnionRank hSeparateRank hKb hKr hUnionAxis hSeparateAxis hMb hMr
  have hRankBuilt (p : Fin nParts) (cell : Fin (cells₄ p)) := by
    obtain ⟨hO, hK, hV, hVtarget, hMaps, hq, hAB, hInj, hPos, hPhysical, hNative, hReadBox⟩ :=
      hRankLocal p cell
    have hU := hK.trans (hSets (chart₄ p cell)).2.2.1
    have hMatrixLoc := hMatrixGauge (chart₄ p cell)
    exact actual_native_located_rank_box S hGeometry ΩBeforeRank ΩResidualRank FBeforeRank FResidualRank
      hRepB hRepR (fromChart (chart₄ p cell)) (rankCenter p cell)
      (O₄ p cell) (rankV p cell) (rankQ p cell) (rankBefore p cell) (rankResidual p cell)
      (fun x => matrix (c (chart₄ p cell) * NormedSpace.exp (toOp (smooth (chart₄ p cell) x))))
      (fun x => (matrix (c (chart₄ p cell) * NormedSpace.exp (toOp (smooth (chart₄ p cell) x))))ᴴ)
      (lo₄ p cell) (hi₄ p cell) (bulk₄ p cell) (face₄ p cell) (marked₄ p cell)
      (domain₄ p cell) (trace₄ p cell) hO hV hVtarget hMaps hq hAB
      (hMatrixLoc.1.mono hU) (hMatrixLoc.2.1.mono hU)
      (fun x hx => ⟨(hMatrixLoc.2.2 x (hU hx)).1, (hMatrixLoc.2.2 x (hU hx)).2.1⟩)
      hInj hPos hPhysical hNative hIntB hIntR hReadBox
  have hRankSum (p : Fin nParts) : (kb p : ℝ) - (kr p : ℝ) = ∑ cell, bulk₄ p cell :=
    same_capped_original_metric_rank_bulk_sum S (Wregular p) (WcapRank p) (rankCell p)
      ΩBeforeRank ΩResidualRank (bulk₄ p) hIntB hIntR
      (same_native_rank_regions_are_the_actual_regular_part (Wrank p) (rankCell p)
        (fun cell => fromChart (chart₄ p cell) '' rankBox (lo₄ p cell) (hi₄ p cell))
        (hUnionRank p) (fun cell => (hRankBuilt p cell).2.2.1))
      (fun cell => by
        letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
        exact (hRankBuilt p cell).2.1.measurableSet) (hSeparateRank p)
      (fun cell => (hRankBuilt p cell).2.2.2.1) (kb p) (kr p) (hKb p) (hKr p)
  refine ⟨hRankSum, (fun p cell => (hRankBuilt p cell).2.2.1),
    (fun p cell => (hRankBuilt p cell).2.2.2.2), ?_⟩
  exact hActualOrderedAxis knot disk G Ωb Ωr β nParts nFaces left right part
    T₀ T₁ k m kb kr mb mr cells₄ paired₄ outside₄ cells₂ paired₂ outside₂
    lo₄ hi₄ lo₂ hi₂ chart₄ chart₂ O₄ bulk₄ bulk₂ face₄ face₂ marked₄ marked₂
    domain₄ domain₂ trace₄ trace₂ toW Waxis capAxis canA canB axisQ axisV
    hΩb hΩr hCanonicalBefore hCanonicalResidual
    (fun p cell => ⟨(hRankLocal p cell).1, (hRankLocal p cell).2.1, (hRankBuilt p cell).1⟩)
    hAxisData hFaces4 hFaces2 hRankSum hUnionAxis hSeparateAxis hMb hMr

end KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk
