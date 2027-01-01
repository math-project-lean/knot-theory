import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GenuineSignedFullChartData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ClockedCoordinateWindowReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalLiftedParallelColumns
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullChartShrinkToFlatBox
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance postingNormGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance postingNormGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance postingNormGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance postingNormGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport

include hPositive D20 in
theorem normalize_this_full_posting [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane) (ht : a.val∈actualStrictTail S p)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a) :
    ∃ r : ℝ,0<r ∧ ∃ le : r≤P.r,
      (∀ z : axisBox a r,boxPost z∈fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ht) ∩ actualStrictTail S p) ∧
      ∃ off : ∀ q : punctBox (a:=a) (R:=r),origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart,
        ∀ v : V S hS hAb anchor,∃! b : AdjointModel,∀ q : punctBox (a:=a) (R:=r),
        HEq (((S.atlas.charts p).fiberIsometry ⟨origPunctPos q,off q⟩).symm (actualLocalColourField S hS p a.val (origPunctPos q) b))
          (actualCanonicalPhysicalFrame x d S hS hAb anchor (P.lift (punctResize (le.trans P.le) q)) v) := by
  obtain ⟨r,hr,le,inside⟩ := shrink_actual_full_flat_box x d n S hS hAb p a ht P.r P.hr
  let U := range (origPunctPos (a:=a) (R:=r))
  let e := (punctBoxPos_open a r).isEmbedding.toHomeomorph
  let h := le.trans P.le
  let L := (P.lift.comp ⟨punctResize h,punctResize_cont h⟩).comp ⟨e.symm,e.symm.continuous⟩
  have off (q : punctBox (a:=a) (R:=r)) : origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart := by
    rw [actualOffAxisSource_eq]; refine ⟨(inside (incDiskBox q)).2.1,?_⟩
    exact fun hz=>q.2.property.1 ((join_normproj (q.1.val,q.2.val)).symm.trans hz)
  have phys (q : punctBox (a:=a) (R:=r)) : (P.lift (punctResize h q)).val.2.val.val=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q) := P.lift_read _
  have un (y : U) : origPunctPos (e.symm y)=y.val := congrArg Subtype.val (e.apply_symm_apply y)
  have data (y : U) : (L y).val.2.val.val=uniformizingMap S.completion n (S.atlas.charts p).chart y.val ∧ y.val∈OffAxisSource n (S.atlas.charts p).chart :=
    ⟨(phys _).trans (congrArg _ (un y)),un y ▸ off (e.symm y)⟩
  let w : punctBox (a:=a) (R:=r) := (⟨a,Metric.mem_ball_self hr⟩,boxSeed hr)
  let y₀ := e w
  letI : PreconnectedSpace (Metric.ball a r) := isPreconnected_iff_preconnectedSpace.mp (convex_ball a r).isPreconnected
  letI := nativeDisk_pathConnected w.2
  have cover (y) (hy : y∈U) : y∈fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ht) ∩ actualStrictTail S p := by
    obtain ⟨q,rfl⟩ := hy; exact inside (incDiskBox q)
  refine ⟨r,hr,le,inside,off,?_⟩; intro v
  have op := (punctBoxPos_open a r).isOpen_range
  obtain ⟨G,sm,read,par⟩ := actual_sheet_columns_solve_on_whole_window x d S hS hAb hPositive anchor D20 p U op y₀ L data v
  have cert := actualComparedColumnExtension_eq S hS hAb p a.val ht U op (isPreconnected_range (origPunctPos_continuous (a:=a) (R:=r)))
    (fun z hz=>(cover z hz).1) G sm (fun z hz=>par z hz (cover z hz).2.2) y₀.val y₀.property
  let b := (actualFlatMetricFrame S hS hAb p a.val ht y₀.val (cover y₀.val y₀.property).1).symm (G y₀.val)
  have valid (q : punctBox (a:=a) (R:=r)) : HEq (((S.atlas.charts p).fiberIsometry ⟨origPunctPos q,off q⟩).symm
      (actualLocalColourField S hS p a.val (origPunctPos q) b)) (actualCanonicalPhysicalFrame x d S hS hAb anchor (P.lift (punctResize h q)) v) := by
    have eq : G (origPunctPos q)=actualLocalColourField S hS p a.val (origPunctPos q) b := cert (e q).property
    have law := read (e q)
    have lp : L (e q)=P.lift (punctResize h q) := congrArg (fun z=>P.lift (punctResize h z)) (e.symm_apply_apply q)
    have transport (s t : ActualPulledEndCover x d S) (h : s=t) : HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor s v) (actualCanonicalPhysicalFrame x d S hS hAb anchor t v) := by subst t; rfl
    rw [←eq]; exact law.trans (transport _ _ lp)
  refine ⟨b,valid,?_⟩; intro c hc
  apply (actualFlatMetricFrame S hS hAb p a.val ht (origPunctPos w) (inside (incDiskBox w)).1).injective
  apply ((S.atlas.charts p).fiberIsometry ⟨origPunctPos w,off w⟩).symm.injective
  exact eq_of_heq ((hc w).trans (valid w).symm)
#print axioms normalize_this_full_posting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
