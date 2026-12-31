import KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrientationAlongSmoothMaps

noncomputable section
open Set Filter Function MeasureTheory Matrix Manifold
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Manifold Matrix.Norms.Elementwise ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeCurvatureChartAuxiliary
open ASDSectors
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
universe u
local notation "N4" => Model 4
local notation "I4" => 𝓘(ℝ, Model 4)

open private rank_pull_gauge from
  KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk

/-- This only records the sign of the given nonzero ordered orientation
coefficient; it is not an orientation convention on the chart. -/
def nativeOrientationSign (q : ℝ) : ℝ := if 0 < q then 1 else -1

/-- Evaluate the actual ambient top form on all four pushed ordered
coordinate vectors of the given adapted chart, also at its axis. -/
def originalAdaptedOrientationCoefficient {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G)
    (x : N4) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact G.ambientOrientation.topForm (C.chart x)
    (fun i => mfderiv I4 (𝓡 4) C.chart x (rbasis i))

def adaptedAnchorOnAxis (lo : Z2) : N4 :=
  originalAxisCoordinates (sourceCoord₂.symm lo)

def genuineExtOrientationCoefficient {knot : Representative} {disk : ImmersedDisk knot}
    {G : Completion.Geometry disk} (a : ASDGeometry.Complement G) (z : N4) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ASDGeometry.orientationForm G ((extChartAt I4 a).symm z) (chartFrame a z)

/-- Exactly the original paired rank-two curvature reads in one common
orthonormal fiber frame. Unlike B2747's positive branch, this proposition
puts no orientation requirement on the ordered ambient coordinate frame. -/
def SignedNativeRankPairRead {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (a : ASDGeometry.Complement S.completion) (V : Set N4) (A B : RankForm) : Prop := by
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
  exact ∀ z ∈ V,
    let x := (extChartAt I4 a).symm z
    let v := chartFrame a z
    ∃ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber x),
      (∀ i j : Fin 4, LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd _ (Fb x ![v i, v j])).toLinearMap = rank_curv A i j z) ∧
      (∀ i j : Fin 4, LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd _ (Fr x ![v i, v j])).toLinearMap = rank_curv B i j z)

/-- Keeps the genuine B2779 gauge and physical point rows, without either
positive-sign premise. The actual orientation signs are computed below. -/
structure ActualSignedReadPatch {knot : Representative}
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
  same_point : ∀ x ∈ U, C.chart x = ((extChartAt I4 center).symm (q x)).val
  same_original_curvatures : SignedNativeRankPairRead S Fb Fr center V Ab Ar
  same_coarse_connections : ∀ i,
    EqOn (A i) (rank_pull_gauge q g h Ab i) U ∧ EqOn (B i) (rank_pull_gauge q g h Ar i) U

def ActualSignedRegularPatchCover {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle) (A B : RankForm) (D : Set N4) : Prop :=
  ∀ x ∈ D, C.chart x ∉ range (Completion.surfaceMap disk) →
    ∃ P : ActualSignedReadPatch S C Fb Fr A B, x ∈ P.U

/-- One signed native proof on the original fixed chart, connection pair and
measure, for both possible values of the actual ordered sign. -/
def ExpectedWholeB2783 : Prop :=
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
    let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
    lo ≤ hi → 0 < R →
    originalCoordinateTube lo hi R ⊆ C.chart.source →
    (∀ i, ContDiffOn ℝ ∞ (A i) C.chart.source ∧ ContDiffOn ℝ ∞ (B i) C.chart.source) →
    ActualTangentDiagonal A C.chart.source → ActualTangentDiagonal B C.chart.source →
    ActualSignedRegularPatchCover S C Fb Fr A B (originalCoordinateTube lo hi R) →
    Integrable f S.measure → Integrable r₀ S.measure →
    adaptedAnchorOnAxis lo ∈ originalCoordinateTube lo hi R ∧
    C.chart (adaptedAnchorOnAxis lo) ∈ range (Completion.surfaceMap disk) ∧
    IsConnected (originalCoordinateTube lo hi R) ∧
    ContinuousOn (originalAdaptedOrientationCoefficient C) (originalCoordinateTube lo hi R) ∧
    (∀ x ∈ originalCoordinateTube lo hi R,
      originalAdaptedOrientationCoefficient C x ≠ 0 ∧
      nativeOrientationSign (originalAdaptedOrientationCoefficient C x) = ε) ∧
    (ε = 1 ∨ ε = -1) ∧
    (∀ J : ActualSignedReadPatch S C Fb Fr A B, ∀ x ∈ J.U,
      originalAdaptedOrientationCoefficient C x =
        genuineExtOrientationCoefficient J.center (J.q x) * LinearMap.det (fderiv ℝ J.q x).toLinearMap ∧
      nativeOrientationSign (genuineExtOrientationCoefficient J.center (J.q x)) *
        |LinearMap.det (fderiv ℝ J.q x).toLinearMap| =
          nativeOrientationSign (originalAdaptedOrientationCoefficient C x) *
            LinearMap.det (fderiv ℝ J.q x).toLinearMap) ∧
    (∀ r δ, 0 < δ → δ ≤ r → r ≤ R →
      MeasurableSet (actualPuncturedAnnulus C lo hi r δ) ∧
      (∫ x in actualPuncturedAnnulus C lo hi r δ, f x - r₀ x ∂S.measure) =
        ε * remainingCoarseBulk A B lo hi r δ ∧
      (∫ x in actualPuncturedAnnulus C lo hi r δ, f x - r₀ x ∂S.measure) =
        ε * (orientedCoarseTubeFace A B lo hi r - orientedCoarseTubeFace A B lo hi δ +
          polarLateralSum A B lo hi δ r)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ r, 0 < r → r ≤ R →
      MeasurableSet (actualPuncturedTube C lo hi r) ∧
      (∫ x in actualPuncturedTube C lo hi r, f x - r₀ x ∂S.measure) =
        ε * removedCoarseBulk A B lo hi r ∧
      |∫ x in actualPuncturedTube C lo hi r, f x - r₀ x ∂S.measure| ≤ M*r^2 ∧
      (∀ (i : Fin 2) (top : Bool),
        Tendsto (fun n => ε * polarOrientedFace A B lo hi (originalPhysicalDyadicRadius r n) r (tangentSlot i) top)
          atTop (𝓝 (ε * polarOrientedFace A B lo hi 0 r (tangentSlot i) top))) ∧
      (∫ x in actualPuncturedTube C lo hi r, f x - r₀ x ∂S.measure) =
        ε * (orientedCoarseTubeFace A B lo hi r + polarLateralSum A B lo hi 0 r)) ∧
    KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes.ActualOrderedLineBoxRead
      (originalAxisCoordinates ⁻¹' C.chart.source) (actualLineBulk A B lo hi) (actualLineFace A B lo hi) ∧
    actualLineBulk A B lo hi =
      ∑ i : Fin 2, (actualLineFace A B lo hi i true - actualLineFace A B lo hi i false)


open private gram_matrix_of_frame_change gram_sqrt_covariance from
  KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction
open private pairedWedge pairedWedge_eq_sum tracePair tracePair_symmetric tracePair_value
    smooth_kappa_agrees trace_comp_matrix from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
open private rank_matrix_six_pairs from
  KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeCurvatureChartAuxiliary

private theorem native_sign_either (a : ℝ) :
    nativeOrientationSign a = 1 ∨ nativeOrientationSign a = -1 := by
  by_cases h : 0 < a
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (ite_eq_right h)

private theorem native_sign_square (a : ℝ) :
    nativeOrientationSign a * nativeOrientationSign a = 1 := by
  rcases native_sign_either a with h | h <;> norm_num [h]

private theorem native_sign_abs_jacobian {a : ℝ} (ha : a ≠ 0) (j : ℝ) :
    nativeOrientationSign (a * j) * |j| = nativeOrientationSign a * j := by
  rcases lt_trichotomy j 0 with hj | he | hj
  · rcases lt_or_gt_of_ne ha with ho | ho
    · rw [nativeOrientationSign, ite_eq_left (mul_pos_of_neg_of_neg ho hj),
        nativeOrientationSign, ite_eq_right ho.not_gt, abs_of_neg hj]
      ring
    · rw [nativeOrientationSign, ite_eq_right (mul_neg_of_pos_of_neg ho hj).not_gt,
        nativeOrientationSign, ite_eq_left ho, abs_of_neg hj]
      ring
  · simp [he]
  · rcases lt_or_gt_of_ne ha with ho | ho
    · simp only [nativeOrientationSign, ite_eq_right (mul_neg_of_neg_of_pos ho hj).not_gt,
        ite_eq_right ho.not_gt, abs_of_pos hj]
    · simp only [nativeOrientationSign, ite_eq_left (mul_pos ho hj), ite_eq_left ho, abs_of_pos hj]

private theorem actual_signed_rank_volume_factor {knot : Representative}
    {disk : ImmersedDisk knot} (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : N4),
      let x := (extChartAt I4 a).symm z
      let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
          (ASDGeometry.tangentCoordinates G x).symm.toLinearEquiv
      let v := chartFrame a z
      ASDGeometry.orientationForm G x v ≠ 0 →
      ASDGeometry.volumeCoefficient G g x * b.det v =
        nativeOrientationSign (ASDGeometry.orientationForm G x v) * AdjointCoordinateDensity.density G g a z := by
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
  change o v ≠ 0 at hOrient
  have hw : o w ≠ 0 := by
    intro h
    apply hOrient
    rw [ho,h,zero_mul]
  change nativeOrientationSign (o w) * Real.sqrt H.det * b.det v =
    nativeOrientationSign (o v) * Real.sqrt (ASDGeometry.chartMetricGram G g a z).det
  rw [hQ,hg,gram_sqrt_covariance,ho]
  calc
    _ = (nativeOrientationSign (o w) * Q.det) * Real.sqrt H.det := by ring
    _ = _ := by rw [← native_sign_abs_jacobian hw]; ring

private theorem signed_closed_graph_kappa_ordered_wedge {knot : Representative}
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
    ∀ (a : ASDGeometry.Complement G) (z : N4),
      z ∈ (extChartAt I4 a).target →
      let x := (extChartAt I4 a).symm z
      let v := chartFrame a z
      ASDGeometry.orientationForm G x v ≠ 0 →
      let T := fun l : Fin 6 => ASDAdjoint.AdjointFiber.toEnd _
        (F x ![v (ASDGeometry.pairFirst l), v (ASDGeometry.pairSecond l)])
      ASDClosedGraph.curvatureKappaDensity E g F x * AdjointCoordinateDensity.density G g a z =
        nativeOrientationSign (ASDGeometry.orientationForm G x v) * ((∑ l : Fin 6, LinearMap.trace ℂ (E.Fiber x)
          ((T l).toLinearMap.comp (T (ASDGeometry.complementaryPair l)).toLinearMap)).re /
            (8 * Real.pi ^ 2)) := by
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
  let ε := nativeOrientationSign (ASDGeometry.orientationForm G x v)
  have hV : ASDGeometry.volumeCoefficient G g x * b.det v =
      ε * AdjointCoordinateDensity.density G g a z :=
    actual_signed_rank_volume_factor G g a z hOrient
  have hVolume : AdjointCoordinateDensity.density G g a z =
      ε * (ASDGeometry.volumeCoefficient G g x * b.det v) := by
    rw [hV,← mul_assoc,show ε*ε = 1 from native_sign_square _,one_mul]
  have hVolNe : ASDGeometry.volumeCoefficient G g x ≠ 0 := by
    intro h
    rw [h,zero_mul,mul_zero] at hVolume
    exact (ne_of_gt (AdjointCoordinateDensity.density_pos g a z hz)) hVolume
  rw [ASDClosedGraph.curvatureKappaDensity,hTraceBasis,hVolume,← hTraceChart,hAlt]
  field_simp [hVolNe,Real.pi_ne_zero]
  ring

private theorem actual_connection_chart_read_with_both_native_signs {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (g : ASDGeometry.Metric G)
    (Ω : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E Ω.val.val F) :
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
    ∀ (a : ASDGeometry.Complement G) (A : RankForm) (z : N4),
      z ∈ (extChartAt I4 a).target →
      let x := (extChartAt I4 a).symm z
      let v := chartFrame a z
      ASDGeometry.orientationForm G x v ≠ 0 →
      ∀ (o : OrthonormalBasis (Fin 2) ℂ (E.Fiber x)),
      (∀ i j : Fin 4,
        LinearMap.toMatrix o.toBasis o.toBasis
          (ASDAdjoint.AdjointFiber.toEnd _ (F x ![v i, v j])).toLinearMap =
            rank_curv A i j z) →
      ASDConfiguration.kappaDensity E g Ω x * AdjointCoordinateDensity.density G g a z =
        nativeOrientationSign (ASDGeometry.orientationForm G x v) * rank_read A z := by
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
  intro a A z hz x v hOrient o hLocal
  by_cases hp : 0 < ASDGeometry.orientationForm G x v
  · rw [show nativeOrientationSign (ASDGeometry.orientationForm G x v) = 1 from ite_eq_left hp,one_mul]
    exact actual_rank_native_connection_chart_read E g Ω F hF a A z hz hp o hLocal
  · rw [← smooth_kappa_agrees E g Ω F hF x,signed_closed_graph_kappa_ordered_wedge E g F a z hz hOrient]
    unfold rank_read
    apply congrArg (fun w : ℂ => nativeOrientationSign (ASDGeometry.orientationForm G x v) * (w.re / (8 * Real.pi ^ 2)))
    rw [← rank_matrix_six_pairs A z]
    apply Finset.sum_congr rfl
    intro l _
    let U := ASDAdjoint.AdjointFiber.toEnd (E.Fiber x)
      (F x ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)])
    let V := ASDAdjoint.AdjointFiber.toEnd (E.Fiber x)
      (F x ![v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
        v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))])
    change LinearMap.trace ℂ (E.Fiber x) (U.toLinearMap.comp V.toLinearMap) = _
    refine (trace_comp_matrix o.toBasis U V).trans ?_
    change Matrix.trace (LinearMap.toMatrix o.toBasis o.toBasis U.toLinearMap *
      LinearMap.toMatrix o.toBasis o.toBasis V.toLinearMap) = _
    dsimp only [U,V]
    simp only [hLocal]




open Bundle
open KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrientationAlongSmoothMaps
open private actual_slot_coord actual_proj_axis_plus_normal from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open private tube_membership coordinate_tubes_mono from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk

private theorem ambient_adapted_chart_source_smooth_at {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk}
    (C : ASDGeometry.AdaptedNormalChart G) (x : N4) (hx : x ∈ C.chart.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt I4 (𝓡 4) ∞ C.chart x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hx)

private theorem actual_adapted_orientation_coeff_is_continuous {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk} (C : ASDGeometry.AdaptedNormalChart G) :
    ContinuousOn (originalAdaptedOrientationCoefficient C) C.chart.source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let Z := C.chart.source
  let TZ : Set (TangentBundle I4 N4) := (Bundle.TotalSpace.proj : TangentBundle I4 N4 → N4) ⁻¹' Z
  have hTZOpen : IsOpen TZ := C.chart.open_source.preimage
    (FiberBundle.continuous_proj N4 (TangentSpace I4 : N4 → Type))
  have hTangent : ContMDiffOn (I4).tangent (𝓡 4).tangent ∞
      (tangentMap I4 (𝓡 4) C.chart) TZ := by
    have hWithin := C.smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) C.chart.open_source.uniqueMDiffOn
    apply hWithin.congr
    intro p hp
    exact (tangentMapWithin_eq_tangentMap (C.chart.open_source.uniqueMDiffOn p.proj hp)
      ((ambient_adapted_chart_source_smooth_at C p.proj hp).mdifferentiableAt (by simp))).symm
  intro z hz
  have hu (i : Fin 4) : ContMDiffAt I4 (𝓡 4).tangent ∞
      (fun x => (⟨C.chart x,mfderiv I4 (𝓡 4) C.chart x (rbasis i)⟩ :
        TangentBundle (𝓡 4) (Completion.Ambient disk))) z := by
    let v : (x : N4) → TangentSpace I4 x := fun _ => rbasis i
    have hv : ContMDiffAt I4 (I4).tangent ∞
        (fun x => (⟨x,v x⟩ : TangentBundle I4 N4)) z := by
      apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      exact contDiffAt_const
    let p : TangentBundle I4 N4 := ⟨z,v z⟩
    have hp : p ∈ TZ := hz
    have hAt := hTangent.contMDiffAt (hTZOpen.mem_nhds hp)
    change ContMDiffAt I4 (𝓡 4).tangent ∞
      (fun x => tangentMap I4 (𝓡 4) C.chart
        (⟨x,v x⟩ : TangentBundle I4 N4)) z
    exact hAt.comp z hv
  have ho := same_physical_orientation_is_smooth_along_the_given_native_vectors
    I4 G.ambientOrientation C.chart z (fun x i => mfderiv I4 (𝓡 4) C.chart x (rbasis i))
    (ambient_adapted_chart_source_smooth_at C z hz) hu
  exact ho.continuousAt.continuousWithinAt

private theorem actual_adapted_differential_injective {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk}
    (C : ASDGeometry.AdaptedNormalChart G) (x : N4) (hx : x ∈ C.chart.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Injective (mfderiv I4 (𝓡 4) C.chart x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hcx := C.chart.map_source hx
  have hf := (ambient_adapted_chart_source_smooth_at C x hx).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 4) I4 C.chart.symm (C.chart x) :=
    (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hcx)).mdifferentiableAt (by simp)
  have he : (C.chart.symm ∘ C.chart : N4 → N4) =ᶠ[𝓝 x] id :=
    by filter_upwards [C.chart.open_source.mem_nhds hx] with y hy; exact C.chart.left_inv hy
  have hInv : (mfderiv (𝓡 4) I4 C.chart.symm (C.chart x)).comp
      (mfderiv I4 (𝓡 4) C.chart x) = ContinuousLinearMap.id ℝ N4 := by
    rw [← mfderiv_comp x hg hf,he.mfderiv_eq (I:=I4) (I':=I4)]
    apply ContinuousLinearMap.ext
    intro v
    simp [tangentSpaceCast]
    rfl
  intro a b hab
  have hme := congrArg (fun v => mfderiv (𝓡 4) I4 C.chart.symm (C.chart x) v) hab
  change ((mfderiv (𝓡 4) I4 C.chart.symm (C.chart x)).comp (mfderiv I4 (𝓡 4) C.chart x)) a =
    ((mfderiv (𝓡 4) I4 C.chart.symm (C.chart x)).comp (mfderiv I4 (𝓡 4) C.chart x)) b at hme
  rw [hInv] at hme
  change a = b at hme
  exact hme

private theorem actual_adapted_orientation_coeff_ne_zero {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk}
    (C : ASDGeometry.AdaptedNormalChart G) (x : N4) (hx : x ∈ C.chart.source) :
    originalAdaptedOrientationCoefficient C x ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let w := fun i : Fin 4 => mfderiv I4 (𝓡 4) C.chart x (rbasis i)
  let p := C.chart x
  let O := G.ambientOrientation.topForm p
  have hi := actual_adapted_differential_injective C x hx
  let b₀ : Module.Basis (Fin 4) ℝ N4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb₀ : (b₀ : Fin 4 → N4) = rbasis := by
    funext i
    simp [b₀, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, rbasis]
  have hbase : LinearIndependent ℝ rbasis := hb₀ ▸ b₀.linearIndependent
  have hw : LinearIndependent ℝ w := hbase.map' (mfderiv I4 (𝓡 4) C.chart x).toLinearMap
    (LinearMap.ker_eq_bot.mpr hi)
  have hd : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace (𝓡 4) p) := by
    change Fintype.card (Fin 4) = Module.finrank ℝ N4
    simp [Model]
  let b := basisOfLinearIndependentOfCardEqFinrank' w hw hd
  have hb : (b : Fin 4 → TangentSpace (𝓡 4) p) = w :=
    coe_basisOfLinearIndependentOfCardEqFinrank' w hw hd
  intro hzero
  change O w = 0 at hzero
  have hall : O.toAlternatingMap = 0 := by
    rw [O.toAlternatingMap.eq_smul_basis_det b]
    change O b • b.det = 0
    rw [hb,hzero,zero_smul]
  apply G.ambientOrientation.nonvanishing p
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun f : TangentSpace (𝓡 4) p [⋀^Fin 4]→ₗ[ℝ] ℝ => f v) hall

private theorem anchor_original_tube_and_normal_slots (lo hi : Z2) (R : ℝ)
    (hle : lo ≤ hi) (hR : 0 ≤ R) :
    adaptedAnchorOnAxis lo ∈ originalCoordinateTube lo hi R ∧
    adaptedAnchorOnAxis lo 2 = 0 ∧ adaptedAnchorOnAxis lo 3 = 0 := by
  let u := sourceCoord₂.symm lo
  have hc := actual_slot_coord u (0 : E2)
  have hn := actual_proj_axis_plus_normal u (0 : E2)
  change (originalAxisCoordinates u + ASDGeometry.normalInclusion 0) 0 = _ ∧
    (originalAxisCoordinates u + ASDGeometry.normalInclusion 0) 1 = _ ∧
    (originalAxisCoordinates u + ASDGeometry.normalInclusion 0) 2 = _ ∧
    (originalAxisCoordinates u + ASDGeometry.normalInclusion 0) 3 = _ at hc
  simp only [map_zero,add_zero] at hc hn
  refine ⟨(tube_membership lo hi R _).mpr ⟨?_,?_⟩,hc.2.2.1,hc.2.2.2⟩
  · have he : tangentPart (bulkCoord₄ (adaptedAnchorOnAxis lo)) = lo := by
      funext i
      fin_cases i
      · exact hc.1
      · exact hc.2.1
    rw [he]
    exact ⟨le_rfl,hle⟩
  · change ‖ASDGeometry.normalProjection (originalAxisCoordinates u)‖ ≤ R
    rw [hn,norm_zero]
    exact hR

private theorem original_coordinate_tube_convex (lo hi : Z2) (R : ℝ) :
    Convex ℝ (originalCoordinateTube lo hi R) := by
  let T : N4 →ₗ[ℝ] Z2 :=
    LinearMap.pi (fun i : Fin 2 => (PiLp.proj 2 (fun _ : Fin 4 => ℝ) (tangentSlot i)).toLinearMap)
  have ht (x : N4) : T x = tangentPart (bulkCoord₄ x) := by
    funext i
    fin_cases i <;> rfl
  have he : originalCoordinateTube lo hi R = T ⁻¹' Icc lo hi ∩
      ASDGeometry.normalProjection ⁻¹' Metric.closedBall (0 : E2) R := by
    ext x
    simp only [tube_membership,Set.mem_inter_iff,Set.mem_preimage,ht,Metric.mem_closedBall,dist_zero_right]
  rw [he]
  exact ((convex_Icc lo hi).linear_preimage T).inter
    ((convex_closedBall (0 : E2) R).linear_preimage ASDGeometry.normalProjection.toLinearMap)

private theorem same_connected_nonzero_real_sign {X : Type*} [TopologicalSpace X]
    {D : Set X} (g : X → ℝ) (hD : IsPreconnected D) (hg : ContinuousOn g D)
    (hn : ∀ x ∈ D, g x ≠ 0) (a : X) (ha : a ∈ D) :
    ∀ x ∈ D, nativeOrientationSign (g x) = nativeOrientationSign (g a) := by
  have hImage : Set.OrdConnected (g '' D) :=
    isPreconnected_iff_ordConnected.mp (hD.image g hg)
  have h0 : (0 : ℝ) ∉ g '' D := by
    rintro ⟨z,hz,he⟩
    exact hn z hz he
  intro x hx
  by_cases hpa : 0 < g a
  · have hpx : 0 < g x := by
      by_contra! hf
      exact h0 (hImage.out (mem_image_of_mem g hx) (mem_image_of_mem g ha) ⟨hf,hpa.le⟩)
    simp only [nativeOrientationSign,ite_eq_left hpa,ite_eq_left hpx]
  · have hpx : ¬0 < g x := by
      intro hp
      exact h0 (hImage.out (mem_image_of_mem g ha) (mem_image_of_mem g hx) ⟨le_of_not_gt hpa,hp.le⟩)
    simp only [nativeOrientationSign,ite_eq_right hpa,ite_eq_right hpx]




private theorem actual_ordered_rank4_alternating_det
    (O : N4 [⋀^Fin 4]→L[ℝ] ℝ) (D : N4 →L[ℝ] N4) :
    O (fun i => D (rbasis i)) = O rbasis * LinearMap.det D.toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb (i : Fin 4) : b i = rbasis i := by
    simp only [b,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,rbasis]
  have hB : (b : Fin 4 → N4) = rbasis := funext hb
  let w := fun i => D (b i)
  have hBw : (fun i => D (rbasis i)) = w := by
    funext i
    exact congrArg D (hb i).symm
  have hM : b.toMatrix w = LinearMap.toMatrix b b D.toLinearMap := by
    ext i j
    rw [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
    rfl
  rw [hBw,← hB]
  have h := congrArg (fun om : N4 [⋀^Fin 4]→ₗ[ℝ] ℝ => om w)
    (O.toAlternatingMap.eq_smul_basis_det b)
  change O w = O b * b.det w at h
  simpa only [b.det_apply,hM,LinearMap.det_toMatrix] using h

/-- The genuine extension chart and the given adapted chart hit the same
ambient point on an open neighborhood, so the same top form sees precisely
the derivative of their actual rechart. -/
private theorem actual_patch_adapted_ext_orientation_coefficients {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ} {S : ASDSetup.Raw.{u} disk ν omega}
    {C : ASDGeometry.AdaptedNormalChart S.completion}
    {Fb Fr : ASDClosedGraph.TwoForm S.bundle} {A B : RankForm}
    (J : ActualSignedReadPatch S C Fb Fr A B) (x : N4) (hx : x ∈ J.U) :
    originalAdaptedOrientationCoefficient C x =
      genuineExtOrientationCoefficient J.center (J.q x) * LinearMap.det (fderiv ℝ J.q x).toLinearMap := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  let inc : P → Completion.Ambient disk := Subtype.val
  let e := extChartAt I4 J.center
  let F : N4 → P := e.symm
  let z := J.q x
  let a := F z
  let f := inc ∘ F
  have hz : z ∈ e.target := J.chart_target_V (J.maps_UV hx)
  have hF : MDifferentiableAt I4 (𝓡 4) F z :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := J.center) _ hz).mdifferentiableAt
      ((isOpen_extChartAt_target J.center).mem_nhds hz)
  have hinc : MDifferentiableAt (𝓡 4) (𝓡 4) inc a :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := G.complementOpen)).contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I4 (𝓡 4) f z := hinc.comp z hF
  have hq : MDifferentiableAt I4 I4 J.q x :=
    ((J.smooth_q.contDiffAt (J.open_U.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt
  have he : C.chart =ᶠ[𝓝 x] f ∘ J.q := by
    filter_upwards [J.open_U.mem_nhds hx] with y hy
    exact J.same_point y hy
  let L := (mfderiv (𝓡 4) (𝓡 4) inc a).comp (mfderiv I4 (𝓡 4) F z)
  have hh : mfderiv I4 (𝓡 4) C.chart x = L.comp (fderiv ℝ J.q x) := by
    have he' := he.mfderiv_eq (I := I4) (I' := 𝓡 4)
    rw [he',mfderiv_comp x hf hq,show mfderiv I4 (𝓡 4) f z = L from mfderiv_comp z hinc hF,
      mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  let O := (G.ambientOrientation.topForm a.val).compContinuousLinearMap L
  have hk (i : Fin 4) : chartFrame J.center z i = mfderiv I4 (𝓡 4) F z (rbasis i) := by
    simp only [chartFrame,F,e,rbasis,EuclideanSpace.basisFun_apply]
    rfl
  have hC : originalAdaptedOrientationCoefficient C x = O (fun i => fderiv ℝ J.q x (rbasis i)) := by
    unfold originalAdaptedOrientationCoefficient
    rw [J.same_point x hx,hh]
    rfl
  have hE : genuineExtOrientationCoefficient J.center (J.q x) = O rbasis := by
    unfold genuineExtOrientationCoefficient ASDGeometry.orientationForm
    change G.ambientOrientation.topForm a.val
      (fun i => mfderiv (𝓡 4) (𝓡 4) inc a (chartFrame J.center z i)) = O rbasis
    simp only [hk]
    rfl
  rw [hC,hE]
  exact actual_ordered_rank4_alternating_det O (fderiv ℝ J.q x)

private theorem genuine_patch_signed_jacobian {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ} {S : ASDSetup.Raw.{u} disk ν omega}
    {C : ASDGeometry.AdaptedNormalChart S.completion}
    {Fb Fr : ASDClosedGraph.TwoForm S.bundle} {A B : RankForm}
    (J : ActualSignedReadPatch S C Fb Fr A B) (x : N4) (hx : x ∈ J.U) :
    originalAdaptedOrientationCoefficient C x =
      genuineExtOrientationCoefficient J.center (J.q x) * LinearMap.det (fderiv ℝ J.q x).toLinearMap ∧
    nativeOrientationSign (genuineExtOrientationCoefficient J.center (J.q x)) *
      |LinearMap.det (fderiv ℝ J.q x).toLinearMap| =
        nativeOrientationSign (originalAdaptedOrientationCoefficient C x) *
          LinearMap.det (fderiv ℝ J.q x).toLinearMap := by
  have h := actual_patch_adapted_ext_orientation_coefficients J x hx
  have hn := actual_adapted_orientation_coeff_ne_zero C x (J.source_U hx)
  have hE : genuineExtOrientationCoefficient J.center (J.q x) ≠ 0 := by
    intro hh
    apply hn
    rw [h,hh,zero_mul]
  refine ⟨h,?_⟩
  rw [h]
  let j := LinearMap.det (fderiv ℝ J.q x).toLinearMap
  change nativeOrientationSign (genuineExtOrientationCoefficient J.center (J.q x)) * |j| =
    nativeOrientationSign (genuineExtOrientationCoefficient J.center (J.q x) * j) * j
  have hj' := native_sign_abs_jacobian hE j
  rcases le_or_gt 0 j with hp | hn
  · rw [abs_of_nonneg hp] at hj' ⊢
    exact hj'.symm
  · rw [abs_of_neg hn] at hj' ⊢
    rw [mul_neg] at hj' ⊢
    linarith only [hj']

private theorem genuine_patch_ext_orientation_nonzero {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ} {S : ASDSetup.Raw.{u} disk ν omega}
    {C : ASDGeometry.AdaptedNormalChart S.completion}
    {Fb Fr : ASDClosedGraph.TwoForm S.bundle} {A B : RankForm}
    (J : ActualSignedReadPatch S C Fb Fr A B) (x : N4) (hx : x ∈ J.U) :
    genuineExtOrientationCoefficient J.center (J.q x) ≠ 0 := by
  intro h
  apply actual_adapted_orientation_coeff_ne_zero C x (J.source_U hx)
  rw [actual_patch_adapted_ext_orientation_coefficients J x hx,h,zero_mul]




open private nativeRankRegion_original_physical_image from
  KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk
open private image_within_compact_measurable native_measurable_restricted_to_actual_chart coarse_read_defeq
    curvature_read_congr_on actual_finite_disjoint_integral actual_chart_images_preserve_this_disjoint_partition
    exact_finite_partition measuredPart measurable_part native_bulk_coordinate_integral
    coordinate_tube_compact annulus_membership same_chart_normal_radius_positive
    dyadic_positive dyadic_below dyadic_decreases dyadic_to_zero punctured_annulus_is_diff
    punctured_tubes_mono punctured_annuli_exhaust_true_tube from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open private coarse_difference_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay

private theorem signed_patch_rechart_is_injective {knot : Representative} {disk : ImmersedDisk knot}
    {ν : ℕ} {omega : ℝ} {S : ASDSetup.Raw.{u} disk ν omega}
    {C : ASDGeometry.AdaptedNormalChart S.completion}
    {Fb Fr : ASDClosedGraph.TwoForm S.bundle} {A B : RankForm}
    (P : ActualSignedReadPatch S C Fb Fr A B) : InjOn P.q P.U := by
  intro x hx y hy hxy
  apply C.chart.injOn (P.source_U hx) (P.source_U hy)
  rw [P.same_point x hx,P.same_point y hy,hxy]

private theorem actual_rank_pair_scalar_pulls_back_by_signed_determinant
    (O V : Set N4) (q : N4 → N4) (A B : RankForm) (g h : N4 → RankMatrix)
    (hO : IsOpen O) (hV : IsOpen V) (hMap : MapsTo q O V) (hq : ContDiffOn ℝ ∞ q O)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (hg : ContDiffOn ℝ ∞ g O) (hh : ContDiffOn ℝ ∞ h O)
    (hInv : ∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1)
    (x : N4) (hx : x ∈ O) :
    rank_read (rank_pull_gauge q g h A) x - rank_read (rank_pull_gauge q g h B) x =
      LinearMap.det (fderiv ℝ q x).toLinearMap * (rank_read A (q x) - rank_read B (q x)) := by
  have hWa := (OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
    O V q A g h hO hV hMap hq (fun i => (hAB i).1) hg hh hInv).2.2.2
  have hWb := (OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
    O V q B g h hO hV hMap hq (fun i => (hAB i).2) hg hh hInv).2.2.2
  have hA : rank_wedge (rank_pull_gauge q g h A) x =
      ((LinearMap.det (fderiv ℝ q x).toLinearMap : ℝ) : ℂ) * rank_wedge A (q x) :=
    hWa x hx
  have hB : rank_wedge (rank_pull_gauge q g h B) x =
      ((LinearMap.det (fderiv ℝ q x).toLinearMap : ℝ) : ℂ) * rank_wedge B (q x) :=
    hWb x hx
  unfold rank_read
  simp only [hA, hB, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem signed_native_slice_actual_same_measure_and_c4 {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Ωb Ωr : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (hFb : ASDClosedGraph.CurvatureRepresents S.bundle Ωb.val.val Fb)
    (hFr : ASDClosedGraph.CurvatureRepresents S.bundle Ωr.val.val Fr)
    (A B : RankForm) (J : ActualSignedReadPatch S C Fb Fr A B) (ε : ℝ) :
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
    let r₀ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
    ∀ (K D : Set N4), IsCompact K → D ⊆ K → K ⊆ J.U → MeasurableSet D →
      (∀ z ∈ D, nativeOrientationSign (originalAdaptedOrientationCoefficient C z) = ε) →
      Integrable f S.measure → Integrable r₀ S.measure →
      MeasurableSet (actualRegularRegion C D) ∧
      (∫ x in actualRegularRegion C D, f x - r₀ x ∂S.measure) = ε * (∫ z in D, coarseChernDifference A B z) := by
  let P := ASDGeometry.Complement S.completion
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro _ f r₀ K D hK hDK hKU hD hSign hf hr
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
    ((signed_patch_rechart_is_injective J).mono hKU)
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
  let read : N4 → ℝ := fun z =>
    nativeOrientationSign (genuineExtOrientationCoefficient a z) * (rank_read J.Ab z - rank_read J.Ar z)
  have hc4 : (∫ z in X, AdjointCoordinateDensity.density S.completion S.metricData.metric a z *
      (f (e.symm z) - r₀ (e.symm z))) = ∫ z in X, read z := by
    apply setIntegral_congr_fun hX
    intro z hz
    obtain ⟨u,hu,he⟩ := hz
    have hn := genuine_patch_ext_orientation_nonzero J u (hDU hu)
    change genuineExtOrientationCoefficient a (J.q u) ≠ 0 at hn
    rw [he] at hn
    have hz' : z ∈ X := ⟨u,hu,he⟩
    obtain ⟨o,hBefore,hAfter⟩ := J.same_original_curvatures z (hYV (hXY hz'))
    have h1 := actual_connection_chart_read_with_both_native_signs S.bundle S.metricData.metric Ωb Fb hFb
      a J.Ab z (hXT hz') hn o hBefore
    have h2 := actual_connection_chart_read_with_both_native_signs S.bundle S.metricData.metric Ωr Fr hFr
      a J.Ar z (hXT hz') hn o hAfter
    change AdjointCoordinateDensity.density S.completion S.metricData.metric a z *
        (f (e.symm z) - r₀ (e.symm z)) = read z
    rw [mul_sub,mul_comm _ (f (e.symm z)),mul_comm _ (r₀ (e.symm z)),h1,h2]
    change nativeOrientationSign (genuineExtOrientationCoefficient a z) * rank_read J.Ab z -
      nativeOrientationSign (genuineExtOrientationCoefficient a z) * rank_read J.Ar z = read z
    dsimp only [read]
    ring
  have hDeriv (x : N4) (hx : x ∈ D) :
      HasFDerivWithinAt J.q (fderiv ℝ J.q x) D x :=
    ((J.smooth_q.contDiffAt (J.open_U.mem_nhds (hDU hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hCOV : (∫ z in X, read z) =
      ∫ x in D, |LinearMap.det (fderiv ℝ J.q x).toLinearMap| • read (J.q x) :=
    integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure N4) hD hDeriv
      ((signed_patch_rechart_is_injective J).mono hDU) read
  have hChange : (∫ z in X, read z) = ε * (∫ x in D, coarseChernDifference A B x) := by
    rw [hCOV,← integral_const_mul]
    apply setIntegral_congr_fun hD
    intro x hx
    have hPair := actual_rank_pair_scalar_pulls_back_by_signed_determinant J.U J.V J.q J.Ab J.Ar J.g J.h
      J.open_U J.open_V J.maps_UV J.smooth_q J.smooth_pair J.smooth_g J.smooth_h J.inverse_pair x (hDU hx)
    have hCoarse : rank_read (rank_pull_gauge J.q J.g J.h J.Ab) x -
        rank_read (rank_pull_gauge J.q J.g J.h J.Ar) x = coarseChernDifference A B x := by
      rw [coarse_read_defeq,
        curvature_read_congr_on J.open_U (fun i => (J.same_coarse_connections i).1) x (hDU hx),
        curvature_read_congr_on J.open_U (fun i => (J.same_coarse_connections i).2) x (hDU hx)]
    have hSig := (genuine_patch_signed_jacobian J x (hDU hx)).2
    rw [hSign x hx] at hSig
    calc
      _ = (nativeOrientationSign (genuineExtOrientationCoefficient a (J.q x)) *
          |LinearMap.det (fderiv ℝ J.q x).toLinearMap|) *
            (rank_read J.Ab (J.q x) - rank_read J.Ar (J.q x)) := by
        simp only [read,smul_eq_mul]
        ring
      _ = ε * (LinearMap.det (fderiv ℝ J.q x).toLinearMap *
            (rank_read J.Ab (J.q x) - rank_read J.Ar (J.q x))) := by
        rw [hSig,mul_assoc]
      _ = _ := by rw [← hPair,hCoarse]
  rw [hReg]
  exact ⟨hm,hmass.trans (hc4.trans hChange)⟩

private theorem signed_regular_compact_envelope_finite_cover {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle) (A B : RankForm)
    (D H : Set N4) (hH : IsCompact H) (hDH : D ⊆ H)
    (hCover : ∀ x ∈ H, ∃ J : ActualSignedReadPatch S C Fb Fr A B, x ∈ J.U) :
    ∃ (n : ℕ) (J : Fin n → ActualSignedReadPatch S C Fb Fr A B) (K : Fin n → Set N4),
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



private theorem same_regular_shell_uses_signed_original_kappa {knot : Representative}
    {disk : ImmersedDisk knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Ωb Ωr : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (hFb : ASDClosedGraph.CurvatureRepresents S.bundle Ωb.val.val Fb)
    (hFr : ASDClosedGraph.CurvatureRepresents S.bundle Ωr.val.val Fr)
    (A B : RankForm) (lo hi : Z2) (R ε : ℝ)
    (hsource : originalCoordinateTube lo hi R ⊆ C.chart.source)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) C.chart.source ∧ ContDiffOn ℝ ∞ (B i) C.chart.source)
    (hCover : ActualSignedRegularPatchCover S C Fb Fr A B (originalCoordinateTube lo hi R))
    (hSign : ∀ x ∈ originalCoordinateTube lo hi R,
      nativeOrientationSign (originalAdaptedOrientationCoefficient C x) = ε) :
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
    let r₀ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
    Integrable f S.measure → Integrable r₀ S.measure →
    ∀ r δ, 0 < δ → δ ≤ r → r ≤ R →
      MeasurableSet (actualPuncturedAnnulus C lo hi r δ) ∧
      (∫ x in actualPuncturedAnnulus C lo hi r δ, f x-r₀ x ∂S.measure) =
        ε * remainingCoarseBulk A B lo hi r δ := by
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
  have hlocal (x : N4) (hx : x ∈ H) : ∃ J : ActualSignedReadPatch S C Fb Fr A B, x ∈ J.U :=
    hCover x (coordinate_tubes_mono lo hi hrR hx.1)
      ((same_chart_normal_radius_positive C (hReg hx.1)).mpr (hδ.trans_le hx.2))
  obtain ⟨n,J,K,hK,hDK⟩ := signed_regular_compact_envelope_finite_cover S C Fb Fr A B D H hH hDH hlocal
  let parts := measuredPart D K
  obtain ⟨hu,hpair⟩ := exact_finite_partition D K hDK
  have hpm (i : Fin n) : MeasurableSet (parts i) := measurable_part hD (fun j => (hK j).1.measurableSet) i
  obtain ⟨hphysical,hphysicalpair⟩ := actual_chart_images_preserve_this_disjoint_partition C parts hu hDC hpair
  have hpart (i : Fin n) := signed_native_slice_actual_same_measure_and_c4 S hS C Ωb Ωr Fb Fr hFb hFr
    A B (J i) ε (K i) (parts i) (hK i).1 (fun z hz => hz.1.2) (hK i).2 (hpm i)
    (fun z hz => hSign z (coordinate_tubes_mono lo hi hrR (hDH hz.1.1).1)) hf hr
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
    _ = ∑ i : Fin n, ε * (∫ z in parts i, coarseChernDifference A B z) :=
      Finset.sum_congr rfl (fun i _ => (hpart i).2)
    _ = ε * (∫ z in D, coarseChernDifference A B z) := by
      rw [actual_finite_disjoint_integral _ hu hpm hpair hInt,Finset.mul_sum]
    _ = _ := congrArg (ε * ·) (native_bulk_coordinate_integral (coarseChernDifference A B) _)


open private signed_polar_bulk_is_actual_coordinate_annulus actual_cartesian_polar_balance
    actual_rho_faces_are_original theta_seam_cancels polar_box_maps_to_same_tube
    actual_lateral_face_limits from
  KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes

private theorem the_same_coordinate_polar_faces_balance (V : Set N4) (hV : IsOpen V) (A B : RankForm)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (lo hi : Z2) (δ r : ℝ) (hle : lo ≤ hi) (hδ : 0 < δ) (hδr : δ ≤ r)
    (hMap : MapsTo polarEmbedding (bulkCoord₄.symm '' polarClosedBox lo hi δ r) V) :
    remainingCoarseBulk A B lo hi r δ =
      orientedCoarseTubeFace A B lo hi r - orientedCoarseTubeFace A B lo hi δ +
        polarLateralSum A B lo hi δ r := by
  rw [← signed_polar_bulk_is_actual_coordinate_annulus V hV A B hAB lo hi δ r hδ hMap,
    actual_cartesian_polar_balance V hV A B hAB lo hi δ r hle hδr hMap]
  obtain ⟨hOut,hIn⟩ := actual_rho_faces_are_original A B lo hi δ r
  rw [Fin.sum_univ_four]
  simp only [hOut,hIn,theta_seam_cancels A B lo hi δ r,sub_self,add_zero]
  unfold polarLateralSum
  rw [Fin.sum_univ_two]
  change _ = _ + ((polarOrientedFace A B lo hi δ r 0 true - polarOrientedFace A B lo hi δ r 0 false) +
    (polarOrientedFace A B lo hi δ r 1 true - polarOrientedFace A B lo hi δ r 1 false))
  ring

theorem the_same_adapted_annuli_keep_their_actual_ambient_orientation_sign :
    ExpectedWholeB2783.{u} := by
  unfold ExpectedWholeB2783
  intro knot disk ν omega S hS C Ωb Ωr Fb Fr hFb hFr lo hi R A B
  let P := ASDGeometry.Complement S.completion
  let : MeasurableSpace P := borel P
  let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
  let r₀ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
  let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
  dsimp only
  intro hle hR hSource hAB hA hB hCover hf hr
  obtain ⟨hAnchor,h2,h3⟩ := anchor_original_tube_and_normal_slots lo hi R hle hR.le
  have hAxis := (C.surface_iff (adaptedAnchorOnAxis lo) (hSource hAnchor)).mpr ⟨h2,h3⟩
  have hConn : IsConnected (originalCoordinateTube lo hi R) :=
    ⟨⟨adaptedAnchorOnAxis lo,hAnchor⟩,(original_coordinate_tube_convex lo hi R).isPreconnected⟩
  have hCont := (actual_adapted_orientation_coeff_is_continuous C).mono hSource
  have hNe (z : N4) (hz : z ∈ originalCoordinateTube lo hi R) :
      originalAdaptedOrientationCoefficient C z ≠ 0 :=
    actual_adapted_orientation_coeff_ne_zero C z (hSource hz)
  have hSign : ∀ z ∈ originalCoordinateTube lo hi R,
      nativeOrientationSign (originalAdaptedOrientationCoefficient C z) = ε :=
    same_connected_nonzero_real_sign _ hConn.isPreconnected hCont hNe _ hAnchor
  have hEither : ε = 1 ∨ ε = -1 := native_sign_either _
  have hAbs : |ε| = 1 := by rcases hEither with h | h <;> norm_num [h]
  obtain ⟨_,_,_,_,hRates,_,hLine,hLineStokes⟩ :=
    the_same_original_coarse_adapted_tube_has_its_actual_relative_boundary_decay
      knot disk S.completion C lo hi R A B hle hR hSource hAB hA hB
  obtain ⟨L,M,_hL,hM,hRates⟩ := hRates
  have hShell := same_regular_shell_uses_signed_original_kappa S hS C Ωb Ωr Fb Fr hFb hFr
    A B lo hi R ε hSource hAB hCover hSign hf hr
  have hMap (r δ : ℝ) (hδ : 0 ≤ δ) (hrR : r ≤ R) :
      MapsTo polarEmbedding (bulkCoord₄.symm '' polarClosedBox lo hi δ r) C.chart.source :=
    (polar_box_maps_to_same_tube lo hi δ r hδ).mono_right
      ((coordinate_tubes_mono lo hi hrR).trans hSource)
  have hBalance (r δ : ℝ) (hδ : 0 < δ) (hδr : δ ≤ r) (hrR : r ≤ R) :
      (∫ x in actualPuncturedAnnulus C lo hi r δ, f x - r₀ x ∂S.measure) =
        ε * (orientedCoarseTubeFace A B lo hi r - orientedCoarseTubeFace A B lo hi δ +
          polarLateralSum A B lo hi δ r) := by
    rw [(hShell r δ hδ hδr hrR).2,
      the_same_coordinate_polar_faces_balance _ C.chart.open_source A B hAB lo hi δ r hle hδ hδr
        (hMap r δ hδ.le hrR)]
  refine ⟨hAnchor,hAxis,hConn,hCont,fun x hx => ⟨hNe x hx,hSign x hx⟩,hEither,
    genuine_patch_signed_jacobian,
    (fun r δ hδ hδr hrR => ⟨(hShell r δ hδ hδr hrR).1,(hShell r δ hδ hδr hrR).2,hBalance r δ hδ hδr hrR⟩),
    ⟨M,hM,?_⟩,hLine,hLineStokes⟩
  intro r hrpos hrR
  have hSource_r := (coordinate_tubes_mono lo hi hrR).trans hSource
  have hLateral (i : Fin 2) (top : Bool) :=
    actual_lateral_face_limits _ C.chart.open_source A B hAB lo hi r hle hrpos
      (hMap r 0 le_rfl hrR) i top
  let d := originalPhysicalDyadicRadius r
  let D : ℕ → Set P := fun n => actualPuncturedAnnulus C lo hi r (d n)
  have hd (n : ℕ) : 0 < d n := dyadic_positive r hrpos n
  have hdR (n : ℕ) : d n ≤ r := dyadic_below r hrpos.le n
  have hm : Monotone D := by
    intro n m hnm
    change actualPuncturedAnnulus C lo hi r (d n) ⊆ actualPuncturedAnnulus C lo hi r (d m)
    rw [punctured_annulus_is_diff C lo hi r _ (hdR n) hSource_r,
      punctured_annulus_is_diff C lo hi r _ (hdR m) hSource_r]
    exact fun x hx => ⟨hx.1,fun hx' => hx.2
      (punctured_tubes_mono C lo hi (dyadic_decreases r hrpos.le hnm) hx')⟩
  have hUnion : (⋃ n, D n) = actualPuncturedTube C lo hi r :=
    punctured_annuli_exhaust_true_tube C lo hi r hSource_r
  have hEach (n : ℕ) : MeasurableSet (D n) := (hShell r (d n) (hd n) (hdR n) hrR).1
  have hMeas : MeasurableSet (actualPuncturedTube C lo hi r) :=
    hUnion ▸ MeasurableSet.iUnion hEach
  have hNativeLimit := tendsto_setIntegral_of_monotone hEach hm
    ((hf.sub hr).integrableOn (s := ⋃ n, D n))
  rw [hUnion] at hNativeLimit
  change Tendsto (fun n => ∫ x in D n, f x - r₀ x ∂S.measure) atTop
    (𝓝 (∫ x in actualPuncturedTube C lo hi r, f x - r₀ x ∂S.measure)) at hNativeLimit
  have hCoarseAbsolute : Tendsto (fun n => remainingCoarseBulk A B lo hi r (d n)) atTop
      (𝓝 (removedCoarseBulk A B lo hi r)) := by
    obtain ⟨_,Q,_,_,hLocal⟩ := (the_same_original_coarse_adapted_tube_has_its_actual_relative_boundary_decay
        knot disk S.completion C lo hi r A B hle hrpos hSource_r hAB hA hB).2.2.2.2.1
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [Real.norm_eq_abs]
    have hq : Tendsto (fun n => Q * (d n)^2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((dyadic_to_zero r).pow 2) (a := Q)
    exact squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) (Eventually.of_forall
      (fun n => (hLocal (d n) (hd n) (hdR n)).2.2.2.2.2.2)) hq
  have hNativeCoarseLimit : Tendsto (fun n => ∫ x in D n, f x - r₀ x ∂S.measure) atTop
      (𝓝 (ε * removedCoarseBulk A B lo hi r)) := by
    simp_rw [show ∀ n, (∫ x in D n, f x - r₀ x ∂S.measure) =
      ε * remainingCoarseBulk A B lo hi r (d n) from fun n => (hShell r (d n) (hd n) (hdR n) hrR).2]
    exact tendsto_const_nhds.mul hCoarseAbsolute
  have hWhole := tendsto_nhds_unique hNativeLimit hNativeCoarseLimit
  refine ⟨hMeas,hWhole,?_,(fun i top => tendsto_const_nhds.mul (hLateral i top)),?_⟩
  · change |∫ x in actualPuncturedTube C lo hi r, f x - r₀ x ∂S.measure| ≤ M*r^2
    rw [hWhole,abs_mul,hAbs,one_mul]
    exact (hRates r hrpos hrR).2.2.2.2.2.1
  · have hIN : Tendsto (fun n => orientedCoarseTubeFace A B lo hi (d n)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n => L * d n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (dyadic_to_zero r) (a := L)
      have ha (n : ℕ) : |orientedCoarseTubeFace A B lo hi (d n)| ≤ L * d n :=
        (hRates (d n) (hd n) ((hdR n).trans hrR)).2.1
      apply tendsto_iff_norm_sub_tendsto_zero.2
      simp only [sub_zero,Real.norm_eq_abs]
      exact squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) (Eventually.of_forall ha) hlim
    have hLat : Tendsto (fun n => polarLateralSum A B lo hi (d n) r) atTop
        (𝓝 (polarLateralSum A B lo hi 0 r)) := by
      unfold polarLateralSum
      simp only [Fin.sum_univ_two]
      exact ((hLateral 0 true).sub (hLateral 0 false)).add ((hLateral 1 true).sub (hLateral 1 false))
    have hBoundary : Tendsto (fun n => orientedCoarseTubeFace A B lo hi r -
        orientedCoarseTubeFace A B lo hi (d n) + polarLateralSum A B lo hi (d n) r)
        atTop (𝓝 (orientedCoarseTubeFace A B lo hi r + polarLateralSum A B lo hi 0 r)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hIN
        (a := orientedCoarseTubeFace A B lo hi r)).add hLat
    have hNativeBoundaryLimit : Tendsto (fun n => ∫ x in D n, f x - r₀ x ∂S.measure) atTop
        (𝓝 (ε * (orientedCoarseTubeFace A B lo hi r + polarLateralSum A B lo hi 0 r))) := by
      simp_rw [show ∀ n, (∫ x in D n, f x - r₀ x ∂S.measure) =
        ε * (orientedCoarseTubeFace A B lo hi r - orientedCoarseTubeFace A B lo hi (d n) +
          polarLateralSum A B lo hi (d n) r) from fun n => hBalance r (d n) (hd n) (hdR n) hrR]
      exact tendsto_const_nhds.mul hBoundary
    exact tendsto_nhds_unique hNativeLimit hNativeBoundaryLimit



end KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
