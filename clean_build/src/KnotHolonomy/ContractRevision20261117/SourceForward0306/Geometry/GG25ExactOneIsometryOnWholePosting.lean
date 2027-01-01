import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SpecifiedPhysicalPostingNormalization

set_option maxHeartbeats 8000000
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
local instance realIsoNormGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance realIsoNormGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance realIsoNormGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance realIsoNormGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport


def realFibrePathIso {a b : ASDGeometry.Complement S.completion} (h : a=b) : Fiber S.bundle a ≃ₗᵢ[ℝ] Fiber S.bundle b := by
  subst b; exact LinearIsometryEquiv.refl ℝ _
theorem realFibrePathIso_apply {a b : ASDGeometry.Complement S.completion} (h : a=b) (v : Fiber S.bundle a) :
    HEq (realFibrePathIso x d S h v) v := by subst b; rfl
def prescribed_regular_seed_frame (p : Completion.Surface d.disk)
    (z : OffAxisSource n (S.atlas.charts p).chart) (e : ActualPulledEndCover x d S) (ph : e.val.2.val=coverPoint n (S.atlas.charts p).chart z) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  ((actualCanonicalPhysicalFrame x d S hS hAb anchor e).trans (realFibrePathIso x d S ph)).trans ((S.atlas.charts p).fiberIsometry z)
theorem trueFibrePathIso_bracket {a b : ASDGeometry.Complement S.completion} (h : a=b) (v w : Fiber S.bundle a) :
    realFibrePathIso x d S h (originalFibreBracket v w)=originalFibreBracket (realFibrePathIso x d S h v) (realFibrePathIso x d S h w) := by subst b; rfl
theorem prescribed_regular_seed_bracket (p : Completion.Surface d.disk)
    (z : OffAxisSource n (S.atlas.charts p).chart) (e : ActualPulledEndCover x d S) (ph : e.val.2.val=coverPoint n (S.atlas.charts p).chart z)
    (v w : V S hS hAb anchor) :
    prescribed_regular_seed_frame x d S hS hAb anchor p z e ph (originalFibreBracket v w)=actualModelBracket
      (prescribed_regular_seed_frame x d S hS hAb anchor p z e ph v) (prescribed_regular_seed_frame x d S hS hAb anchor p z e ph w) := by
  simp only [prescribed_regular_seed_frame,LinearIsometryEquiv.trans_apply,actualCanonicalPhysicalFrame_bracket,trueFibrePathIso_bracket,originalChart_bracket]
include hPositive D20 in
theorem actual_single_normalizing_isometry [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane) (ht : a.val∈actualStrictTail S p)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a) :
    ∃ r : ℝ,0<r ∧ ∃ le : r≤P.r,
      (∀ z : axisBox a r,boxPost z∈fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ht) ∩ actualStrictTail S p) ∧
      ∃ E : V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel, (∀ v w,E (originalFibreBracket v w)=actualModelBracket (E v) (E w)) ∧ ∀ (q : punctBox (a:=a) (R:=r)) (v : V S hS hAb anchor),
        HEq (((S.atlas.charts p).fiberIsometry ⟨origPunctPos q,P.off_axis (punctResize (le.trans P.le) q)⟩).symm
          (actualLocalColourField S hS p a.val (origPunctPos q) (E v)))
          (actualCanonicalPhysicalFrame x d S hS hAb anchor (P.lift (punctResize (le.trans P.le) q)) v) := by
  obtain ⟨r,hr,le,inside,o,F⟩ := normalize_this_full_posting x d S hS hAb hPositive anchor D20 p a ht P
  let w : punctBox (a:=a) (R:=r) := (⟨a,Metric.mem_ball_self hr⟩,boxSeed hr)
  let y := origPunctPos w
  let z : OffAxisSource n (S.atlas.charts p).chart := ⟨y,o w⟩
  let l := P.lift (punctResize (le.trans P.le) w)
  have pe : l.val.2.val=coverPoint n (S.atlas.charts p).chart z := Subtype.ext (P.lift_read _)
  let K := prescribed_regular_seed_frame x d S hS hAb anchor p z l pe
  let J := actualFlatMetricFrame S hS hAb p a.val ht y (inside (incDiskBox w)).1
  let E := K.trans J.symm
  refine ⟨r,hr,le,inside,E,?_,?_⟩
  · intro v w'
    change J.symm (K (originalFibreBracket v w'))=actualModelBracket (J.symm (K v)) (J.symm (K w'))
    rw [show K (originalFibreBracket v w')=actualModelBracket (K v) (K w') from prescribed_regular_seed_bracket x d S hS hAb anchor p z l pe v w']
    exact actualFlatMetricFrame_inverse_bracket S hS hAb p a.val ht y (inside (incDiskBox w)).1 _ _
  intro q v
  obtain ⟨b,hb,_⟩ := F v
  have pres := hb w
  have castv := realFibrePathIso_apply x d S pe (actualCanonicalPhysicalFrame x d S hS hAb anchor l v)
  have same : ((S.atlas.charts p).fiberIsometry z).symm (J b)=realFibrePathIso x d S pe (actualCanonicalPhysicalFrame x d S hS hAb anchor l v) :=
    eq_of_heq (pres.trans castv.symm)
  have eq : J b=K v := by apply ((S.atlas.charts p).fiberIsometry z).symm.injective; exact same.trans (((S.atlas.charts p).fiberIsometry z).symm_apply_apply _).symm
  have eb : b=E v := (J.symm_apply_apply b).symm.trans (congrArg J.symm eq)
  rw [←eb]; exact hb q
#print axioms actual_single_normalizing_isometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
