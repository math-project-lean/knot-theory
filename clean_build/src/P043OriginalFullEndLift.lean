import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullLift
import P037ProductBandMaps
import P053E29RawOriginalNativePhysicalCore

/-! The recovered original P003 full lift, on the same given original S,
and genuine local changes of its positive end time. These maps include the
branch axis and have actual smooth inverses. The physical square always
uses the original radius-preserving finite cover and original end posting.
No new lift, inverse-regularity, or geometric compatibility premise occurs
in the constructor `atOriginalChart`. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.P043OriginalFullEndLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryNativeEndChart BoundaryNativeEndFullChart
open BoundaryNativeEndMetricPullback BoundaryActualFullLift
open BoundaryActualNormalIsometry BoundaryFullNativeCover BoundaryNativeRotationDomain
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG25Canonical Geometry.GG13CoverNative Geometry.GG13 Geometry.GG14
open P037OpenPartial P037BandMaps
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

/-- The full original lift can be selected in any original normal chart
which contains the specified physical axis point. -/
def atOriginalChart (s : Completion.Surface d) (side : Bool)
    (t : Completion.PositiveTime) (ht : 1 < t.val) (c : Circle)
    (hp : fullEndTubePoint (d := d) side ((c, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)), t) ∈
      (S.atlas.charts s).chart.chart.target) :
    FullLift S.completion (S.atlas.charts s).chart side n (c,t) := by
  have he := hS.atlasReduction.1 s
  have hs : ((c, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)), t) ∈
      (fullEndChartDiffeomorph S.completion (S.atlas.charts s).chart side).source :=
    (fullEndChart_source_iff S.completion (S.atlas.charts s).chart side _).2
      ⟨BoundaryFullCore.axis_mem_fullDomain _ c, hp⟩
  rw [he] at hs
  have H := metric_full_lift S.completion S.metricData hS.metric s side t ht c hs
  rw [← he] at H
  exact Classical.choice H

variable {S} {side : Bool} {s : Completion.Surface d}
  {b : normalBase}
  (H : FullLift S.completion (S.atlas.charts s).chart side n b)

theorem chart_mapsTo_original :
    MapsTo H.chart H.chart.source ((originalNativeAtlas S).domain (.inl s)) :=
  fun _ hp => H.target_uniform (H.chart.map_source hp)

theorem chart_physical (p : fullEndSource) (hp : p ∈ H.chart.source) :
    (originalNativeAtlas S).projection (.inl s) (H.chart p) =
      fullEndTubePoint (d := d) side (fullNativeCover n p) :=
  H.physical_square p hp

theorem chart_axis_normal : normalProjection (H.chart (axisBasePoint b)) = 0 := by
  apply norm_eq_zero.mp
  simpa only [axisBasePoint, norm_zero] using H.normal_norm _ H.axis_mem

theorem chart_axis_physical :
    uniformizingMap S.completion n (S.atlas.charts s).chart
      (H.chart (axisBasePoint b)) = fullEndTubePoint (d := d) side (axisBasePoint b) := by
  simpa only [fullNativeCover_axis] using H.physical_square _ H.axis_mem

/-- The inverse chart contains the specific original axis coordinate,
because the original normal projection has a singleton axis fibre. -/
theorem axis_coordinate_eq (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts s).chart)
    (hz0 : normalProjection z = 0)
    (he : uniformizingMap S.completion n (S.atlas.charts s).chart z =
      fullEndTubePoint (d := d) side (axisBasePoint b)) :
    H.chart (axisBasePoint b) = z := by
  have h := (S.atlas.charts s).chart.chart.injOn
    (H.target_uniform (H.chart.map_source H.axis_mem)) hz
    ((chart_axis_physical H).trans he.symm)
  simpa only [normalUniformizingCoordinates_eq_self_of_axis n _ (chart_axis_normal H),
    normalUniformizingCoordinates_eq_self_of_axis n z hz0] using h

theorem axis_coordinate_mem_target (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts s).chart)
    (hz0 : normalProjection z = 0)
    (he : uniformizingMap S.completion n (S.atlas.charts s).chart z =
      fullEndTubePoint (d := d) side (axisBasePoint b)) : z ∈ H.chart.target := by
  rw [← axis_coordinate_eq H z hz hz0 he]
  exact H.chart.map_source H.axis_mem

def positiveProductInclusion :
    PartialDiffeomorph fullEndModel (sourceModel.prod 𝓘(ℝ,ℝ))
      fullEndSource (Source × ℝ) ∞ :=
  productOpenInclusion sourceModel Completion.PositiveTime
    ⟨⟨1, by change (0 : ℝ) < 1; norm_num⟩⟩

/-- A genuine partial diffeomorphism for any real time displacement.
Its source requires that the translated time remains positive. -/
def shift (a : ℝ) : PartialDiffeomorph fullEndModel fullEndModel
    fullEndSource fullEndSource ∞ :=
  (positiveProductInclusion.trans (productTranslate sourceModel a)).trans
    positiveProductInclusion.symm

theorem shift_source_iff (a : ℝ) (p : fullEndSource) :
    p ∈ (shift a).source ↔ 0 < a + p.2.val := by
  change ((p ∈ positiveProductInclusion.source ∧ (p.1,p.2.val) ∈ univ) ∧
    (p.1,a+p.2.val) ∈ positiveProductInclusion.target) ↔ _
  rw [show positiveProductInclusion.source = univ from productOpenInclusion_source _ _ _,
    show positiveProductInclusion.target = univ ×ˢ Set.Ioi (0 : ℝ) from
      productOpenInclusion_target _ _ _]
  simp only [mem_univ, mem_prod, mem_Ioi, true_and]

theorem shift_value (a : ℝ) (p : fullEndSource) (hp : 0 < a + p.2.val) :
    shift a p = (p.1, ⟨a+p.2.val,hp⟩) := by
  let q : fullEndSource := (p.1, ⟨a+p.2.val,hp⟩)
  have hq : q ∈ positiveProductInclusion.source := by
    rw [show positiveProductInclusion.source = univ from productOpenInclusion_source _ _ _]
    trivial
  exact positiveProductInclusion.left_inv hq

theorem shift_axis (a : ℝ) (c : Circle) (t t' : Completion.PositiveTime)
    (ht : a+t.val = t'.val) :
    shift a (axisBasePoint (c,t)) = axisBasePoint (c,t') := by
  rw [shift_value a _ (by change 0<a+t.val; rw [ht]; exact t'.property)]
  apply Prod.ext
  · rfl
  · exact Subtype.ext ht

variable {s' : Completion.Surface d} {b' : normalBase}
  (H' : FullLift S.completion (S.atlas.charts s').chart side n b')

/-- The actual local change from one original end chart to a later or
earlier original end chart, with its true smooth inverse. -/
def transport (a : ℝ) : PartialDiffeomorph 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4)
    (Model 4) (Model 4) ∞ :=
  H.chart.symm.trans ((shift a).trans H'.chart)

theorem transport_value (a : ℝ) (z : Model 4) :
    transport H H' a z = H'.chart (shift a (H.chart.symm z)) := rfl

theorem transport_mapsTo_original (a : ℝ) :
    MapsTo (transport H H' a) (transport H H' a).source
      ((originalNativeAtlas S).domain (.inl s')) := by
  intro z hz
  exact H'.target_uniform (H'.chart.map_source hz.2.2)

theorem transport_physical (a : ℝ) (z : Model 4)
    (hz : z ∈ (transport H H' a).source) :
    (originalNativeAtlas S).projection (.inl s') (transport H H' a z) =
      fullEndTubePoint (d := d) side
        (fullNativeCover n (shift a (H.chart.symm z))) :=
  H'.physical_square _ hz.2.2

theorem transport_axis (a : ℝ) (hbase : b.1 = b'.1)
    (ht : a+b.2.val = b'.2.val) :
    H.chart (axisBasePoint b) ∈ (transport H H' a).source ∧
      transport H H' a (H.chart (axisBasePoint b)) = H'.chart (axisBasePoint b') := by
  have he : shift a (axisBasePoint b) = axisBasePoint b' :=
    (shift_axis a b.1 b.2 b'.2 ht).trans
      (congrArg axisBasePoint (Prod.ext hbase rfl))
  have ht0 : 0<a+b.2.val := by rw [ht]; exact b'.2.property
  have hi : H.chart.symm (H.chart (axisBasePoint b))=axisBasePoint b :=
    H.chart.left_inv H.axis_mem
  have hv : shift a (H.chart.symm (H.chart (axisBasePoint b)))=axisBasePoint b' :=
    (congrArg (fun q=>shift a q) hi).trans he
  constructor
  · refine ⟨H.chart.map_source H.axis_mem, ?_, ?_⟩
    · change H.chart.symm (H.chart (axisBasePoint b)) ∈ (shift a).source
      rw [hi]
      exact (shift_source_iff a _).2 ht0
    · change shift a (H.chart.symm (H.chart (axisBasePoint b))) ∈ H'.chart.source
      rw [hv]
      exact H'.axis_mem
  · exact congrArg (fun q=>H'.chart q) hv

theorem transport_smooth (a : ℝ) :
    ContDiffOn ℝ ∞ (transport H H' a) (transport H H' a).source :=
  (transport H H' a).contMDiffOn_toFun.contDiffOn

theorem transport_inverse_smooth (a : ℝ) :
    ContDiffOn ℝ ∞ (transport H H' a).symm (transport H H' a).target :=
  (transport H H' a).contMDiffOn_invFun.contDiffOn

#print axioms atOriginalChart
#print axioms axis_coordinate_eq
#print axioms transport_axis
#print axioms transport_physical
end KnotHolonomy.P043OriginalFullEndLift
