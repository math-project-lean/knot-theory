import KnotHolonomy.ContractRevision20261109.SourceActualCapFilledPhysicalMetric
import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryAxisMetric

/-! One actual local choice supplies a full-axis filled-cap metric and
its SAME original S pullback on the punctured part. The original inner
radius and tube radius generate the shrink internally. No new metric,
root, radius, or physical-domain supplier is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapMatchedBoundaryMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceActualCapNativeBoundaryGerm
open SourceSphereBoundaryDifferential SourceActualCapBoundaryTube
open SourceActualCapNativeRootMetric SourceActualCapRootPhysicalMetric
open SourceActualCapFilledMetricCoordinates SourceActualCapFilledNativeMetric SourceActualCapFilledPhysicalMetric
open SourceActualCapFilledBoundaryMetric SourceActualCapBoundaryAxisMetric
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledTubeDiffeomorph

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capMatchedMetricRadius : ℝ := min (innerRadius d.representative) (tubeRadius d.representative)/2

theorem capMatchedMetricRadius_pos : 0 < capMatchedMetricRadius x d :=
  half_pos (lt_min (innerRadius_pos d.representative) (tubeRadius_pos d.representative))

theorem capMatchedMetricRadius_le_inner : capMatchedMetricRadius x d ≤ innerRadius d.representative := by
  exact (half_le_self (le_min (innerRadius_pos d.representative).le
    (tubeRadius_pos d.representative).le)).trans (min_le_left _ _)

theorem capMatchedMetricRadius_lt_tube : capMatchedMetricRadius x d < tubeRadius d.representative := by
  exact (half_lt_self (lt_min (innerRadius_pos d.representative)
    (tubeRadius_pos d.representative))).trans_le (min_le_right _ _)

variable (nu : ℕ) (hnu : 0 < nu)

def capMatchedMetricWindow (p : CapSurface x) (U : Set (CapCollarSource x d)) :
    Set (capFilledSmoothTubeImage x d nu hnu p) :=
  capFilledNativeWindow x d nu hnu p U ∩
    {y | ‖(capFilledCollarCoordinates x d nu hnu p y).2‖ < capMatchedMetricRadius x d}

theorem capMatchedMetricWindow_isOpen (p : CapSurface x) (U : Set (CapCollarSource x d))
    (hU : IsOpen U) : IsOpen (capMatchedMetricWindow x d nu hnu p U) := by
  letI := capFilledChartedSpace x d nu hnu
  letI := capFilledIsManifold x d nu hnu
  have hn : Continuous (fun y : capFilledSmoothTubeImage x d nu hnu p =>
      ‖(capFilledCollarCoordinates x d nu hnu p y).2‖) :=
    (capFilledPositiveCoordinates_smooth x d nu hnu p).snd.continuous.norm
  exact (capFilledNativeWindow_isOpen x d nu hnu p U hU).inter (isOpen_Iio.preimage hn)

variable {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)

def CapFilledOriginalMetricIdentityOn (p : CapSurface x) (e : NativeCollarRoot x d)
    (O : Set (capFilledSmoothTubeImage x d nu hnu p)) : Prop :=
  letI := capFilledChartedSpace x d nu hnu
  ∀ y : capFilledPhysicalOpen x d nu hnu p e, y.val ∈ O →
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    S.metricData.metric.tensor (capFilledPhysical x d nu hnu S p e y)
      (mfderiv (𝓡∂ 4) (𝓡 4) (capFilledPhysical x d nu hnu S p e) y u)
      (mfderiv (𝓡∂ 4) (𝓡 4) (capFilledPhysical x d nu hnu S p e) y v) =
      capFilledNativeTensor x d nu hnu p e y.val
        (mfderiv (𝓡∂ 4) (𝓡∂ 4)
          (Subtype.val : capFilledPhysicalOpen x d nu hnu p e → capFilledSmoothTubeImage x d nu hnu p) y u)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4)
          (Subtype.val : capFilledPhysicalOpen x d nu hnu p e → capFilledSmoothTubeImage x d nu hnu p) y v)

variable (hS : S.GeometryConditions)

/-- The same generated root and full metric satisfy every displayed
physical identity. The original nu is taken from S and positivity from hS. -/
theorem exists_actualCapBoundaryMetric_matched (k : Circle) :
    ∃ U : Set (CapCollarSource x d), IsOpen U ∧
      ∃ e : NativeCollarRoot x d,
      IsOpen (capMatchedMetricWindow x d nu hS.metric.1 (capBoundaryAxisBase x d k) U) ∧
      capBoundaryAxisPoint x d nu hS.metric.1 k ∈
        capMatchedMetricWindow x d nu hS.metric.1 (capBoundaryAxisBase x d k) U ∧
      CapFilledNativeMetricOn x d nu hS.metric.1 (capBoundaryAxisBase x d k) e
        (capMatchedMetricWindow x d nu hS.metric.1 (capBoundaryAxisBase x d k) U) ∧
      (∀ y ∈ capMatchedMetricWindow x d nu hS.metric.1 (capBoundaryAxisBase x d k) U,
        y ∈ capFilledPhysicalRegion x d nu hS.metric.1 (capBoundaryAxisBase x d k) e ↔
          (capFilledCollarCoordinates x d nu hS.metric.1 (capBoundaryAxisBase x d k) y).2 ≠ 0) ∧
      CapFilledOriginalMetricIdentityOn x d nu hS.metric.1 S (capBoundaryAxisBase x d k) e
        (capMatchedMetricWindow x d nu hS.metric.1 (capBoundaryAxisBase x d k) U) ∧
      ∀ y ∈ capMatchedMetricWindow x d nu hS.metric.1 (capBoundaryAxisBase x d k) U,
        (capBranchedProjection x d nu y.val).val =
          capBoundaryTube x d (((capFilledCollarCoordinates x d nu hS.metric.1 (capBoundaryAxisBase x d k) y).1.1,
            coverMap nu (e (capFilledCollarCoordinates x d nu hS.metric.1 (capBoundaryAxisBase x d k) y)).2),
            (capFilledCollarCoordinates x d nu hS.metric.1 (capBoundaryAxisBase x d k) y).1.2.val) := by
  let hn := hS.metric.1
  letI := capFilledChartedSpace x d nu hn
  letI := capFilledIsManifold x d nu hn
  let p := capBoundaryAxisBase x d k
  obtain ⟨U,hU,hqU,hdepth,e,hes,het,hread,hpos,hsmooth⟩ :=
    exists_capNativeRootMetric x d nu hn (collarZero x d k) (capNativeCollarWidth_pos x d)
  have hbase : (capFilledPositiveCoordinates x d nu hn p (capBoundaryAxisPoint x d nu hn k)).1 ∈
      capIntrinsicCollarRegion x d := by
    rw [capBoundaryAxisPoint_positive_coordinates]
    exact (capIntrinsicCollar x d).map_source (capCollarWidth_pos x d)
  have hpoint : capBoundaryAxisPoint x d nu hn k ∈ capMatchedMetricWindow x d nu hn p U := by
    refine ⟨⟨hbase,?_⟩,?_⟩
    · rw [capBoundaryAxisPoint_collar_coordinates]
      exact hqU
    · change ‖(capFilledCollarCoordinates x d nu hn (capBoundaryAxisBase x d k)
        (capBoundaryAxisPoint x d nu hn k)).2‖ < capMatchedMetricRadius x d
      rw [capBoundaryAxisPoint_collar_coordinates]
      simpa only [norm_zero] using capMatchedMetricRadius_pos x d
  have hsub : capMatchedMetricWindow x d nu hn p U ⊆ capFilledNativeMetricRegion x d nu hn p e := by
    intro y hy
    exact ⟨hy.1.1,hes ⟨hy.1.2,mem_univ _⟩⟩
  have hnorm (y : capFilledSmoothTubeImage x d nu hn p)
      (hy : y ∈ capMatchedMetricWindow x d nu hn p U) :
      ‖(e (capFilledCollarCoordinates x d nu hn p y)).2‖ =
        ‖(capFilledCollarCoordinates x d nu hn p y).2‖ :=
    (hread _ hy.1.2 _).2.1
  refine ⟨U,hU,e,capMatchedMetricWindow_isOpen x d nu hn p U hU,hpoint,?_,?_,?_,?_⟩
  · refine ⟨fun y _ u v => capFilledNativeTensor_symmetric x d nu hn p e y u v,?_,?_⟩
    · intro y hy u hu
      have hb : (e (capFilledCollarCoordinates x d nu hn p y)).1 =
          (capFilledCollarCoordinates x d nu hn p y).1 := (hread _ hy.1.2 _).1
      have ht : (e (capFilledCollarCoordinates x d nu hn p y)).1.2.val < capCollarWidth x d := by
        rw [hb]
        exact (hdepth hy.1.2).trans (capNativeCollarWidth_lt x d)
      exact capFilledNativeTensor_positive x d nu hn p e y (hsub hy) ht u hu
    · exact (capFilledNativeTensor_quadratic_smooth x d nu hn p e).mono (fun _ hz => hsub hz)
  · intro y hy
    constructor
    · intro hphys hz
      have hnz : (e (capFilledCollarCoordinates x d nu hn p y)).2 ≠ 0 := hphys.2.2.2
      have he := hnorm y hy
      rw [hz,norm_zero] at he
      exact hnz (norm_eq_zero.mp he)
    · intro hz
      refine ⟨hy.1.1,hes ⟨hy.1.2,mem_univ _⟩,?_,?_⟩
      · change ‖(e (capFilledCollarCoordinates x d nu hn p y)).2‖ < tubeRadius d.representative
        rw [hnorm y hy]
        exact hy.2.trans (capMatchedMetricRadius_lt_tube x d)
      · intro hezero
        have he := hnorm y hy
        rw [hezero,norm_zero] at he
        exact hz (norm_eq_zero.mp he.symm)
  · intro y hy u v
    have hr : ‖(e (capFilledCollarCoordinates x d nu hn p y.val)).2‖ ≤ innerRadius d.representative := by
      rw [hnorm y.val hy]
      exact hy.2.le.trans (capMatchedMetricRadius_le_inner x d)
    exact capFilledPhysical_metric x d nu hn S hS p e y hr u v
  · intro y hy
    exact (capFilledCollarCoordinates_projection x d nu hn p y hy.1.1).trans (hread _ hy.1.2 _).2.2

#print axioms exists_actualCapBoundaryMetric_matched
end KnotHolonomy.ContractRevision20261109.SourceActualCapMatchedBoundaryMetric
