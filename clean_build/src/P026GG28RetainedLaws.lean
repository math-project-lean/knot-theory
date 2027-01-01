import P026GG28RetainedGlue
import P026RetainedCurvatureArrow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096




namespace P026GG28RetainedLaws
open P026GG28RetainedGlobal P026GG28RetainedGlue GG28Construction
open Geometry.GG26CanonicalFibre

private theorem transport_bracket {a b : Complement S.completion}
    (h : b = a) (v w : Fiber S.bundle a) :
    h.symm ▸ originalFibreBracket v w =
      originalFibreBracket (h.symm ▸ v) (h.symm ▸ w) := by
  subst b
  rfl

private theorem transport_trans {a b c : Complement S.completion}
    (h : b = a) (k : c = b) (v : Fiber S.bundle a) :
    k.symm ▸ (h.symm ▸ v) = (k.trans h).symm ▸ v := by
  subst b
  subst c
  rfl

variable {x d n S} {hn : 0 < n} {β : ℝ} {p q t : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {bq : retained949Domain x d n S q}
  {bt : retained949Domain x d n S t}

/-- Bracket preservation is proved in the actual original physical fibres. -/
theorem transition_bracket_regular (A : FixedArrow x d n S hn β p q bp bq)
    (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (a b : AdjointModel) : A.transition u (nativeBracket a b) =
      nativeBracket (A.transition u a) (A.transition u b) := by
  let r := A.regularPair u hu hr
  let v := ((S.atlas.charts p).fiberIsometry r.source).symm a
  let w := ((S.atlas.charts p).fiberIsometry r.source).symm b
  have hv : (S.atlas.charts p).fiberIsometry r.source v = a :=
    ((S.atlas.charts p).fiberIsometry r.source).apply_symm_apply a
  have hw : (S.atlas.charts p).fiberIsometry r.source w = b :=
    ((S.atlas.charts p).fiberIsometry r.source).apply_symm_apply b
  have hb := originalChart_bracket S p r.source v w
  rw [hv,hw] at hb
  change A.transition u (Geometry.GG16.actualModelBracket a b) =
    Geometry.GG16.actualModelBracket (A.transition u a) (A.transition u b)
  rw [← hb]
  rw [A.transition_actual u hu r.source r.target r.source_value r.target_value r.base_eq
    (originalFibreBracket v w)]
  rw [transport_bracket x d n S r.base_eq v w, originalChart_bracket S q r.target]
  rw [← A.transition_actual u hu r.source r.target r.source_value r.target_value r.base_eq v,
    ← A.transition_actual u hu r.source r.target r.source_value r.target_value r.base_eq w,
    hv,hw]

/-- Dense physical readback forces the bracket law on the full axis too. -/
theorem transition_bracket (A : FixedArrow x d n S hn β p q bp bq)
    (u : E4) (hu : u ∈ A.base.source) (a b : AdjointModel) :
    A.transition u (nativeBracket a b) = nativeBracket (A.transition u a) (A.transition u b) := by
  have hE := A.transition_smooth
  have hl : ContinuousOn (fun y => A.transition y (nativeBracket a b)) A.base.source :=
    (hE.clm_apply contDiffOn_const).continuousOn
  have hr : ContinuousOn (fun y => nativeBracket (A.transition y a) (A.transition y b))
      A.base.source := by
    exact (((contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : E4 => nativeBracket) A.base.source).clm_apply
      (hE.clm_apply contDiffOn_const)).clm_apply (hE.clm_apply contDiffOn_const)).continuousOn
  have he : EqOn (fun y => A.transition y (nativeBracket a b))
      (fun y => nativeBracket (A.transition y a) (A.transition y b))
      (A.base.source ∩ A.regularSet) :=
    fun y hy => transition_bracket_regular A y hy.1 hy.2 a b
  apply he.of_subset_closure hl hr inter_subset_left ?_ hu
  intro y hy
  exact A.base.open_source.inter_closure ⟨hy,A.regularSet_dense y⟩

theorem transition_orientation (A : FixedArrow x d n S hn β p q bp bq)
    (u : E4) (hu : u ∈ A.base.source) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun j => A.transition u (v j)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (transition_bracket A u hu) v

/-- Literal identity maps give the identity in the physical fibre. -/
theorem transition_identity (A : FixedArrow x d n S hn β p p bp bp)
    (value : ∀ u ∈ A.base.source, A.base u = u)
    (u : E4) (hu : u ∈ A.base.source) :
    A.transition u = LinearIsometryEquiv.refl ℝ AdjointModel := by
  apply LinearIsometryEquiv.ext
  intro a
  have hl : ContinuousOn (fun y => A.transition y a) A.base.source :=
    (A.transition_smooth.clm_apply contDiffOn_const).continuousOn
  have he : EqOn (fun y => A.transition y a) (fun _ => a)
      (A.base.source ∩ A.regularSet) := by
    intro y hy
    let r := A.regularPair y hy.1 hy.2
    have ht : r.source.val = A.targetGauge.symm (A.base y) := by
      rw [value y hy.1]
      exact r.source_value
    have h := A.transition_actual y hy.1 r.source r.source r.source_value ht rfl
      (((S.atlas.charts p).fiberIsometry r.source).symm a)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  apply he.of_subset_closure hl continuousOn_const inter_subset_left ?_ hu
  intro y hy
  exact A.base.open_source.inter_closure ⟨hy,A.regularSet_dense y⟩

/-- Telescope literal original physical frames before extending to the axis. -/
theorem transition_comp_regular
    (A : FixedArrow x d n S hn β p q bp bq)
    (B : FixedArrow x d n S hn β q t bq bt)
    (C : FixedArrow x d n S hn β p t bp bt)
    (u : E4) (huA : u ∈ A.base.source) (huB : A.base u ∈ B.base.source)
    (huC : u ∈ C.base.source) (hcomp : C.base u = B.base (A.base u))
    (hr : u ∈ A.regularSet) (a : AdjointModel) :
    C.transition u a = B.transition (A.base u) (A.transition u a) := by
  let r := A.regularPair u huA hr
  have hrB : A.base u ∈ B.regularSet := by
    have h := r.target.property
    simp only [GG13.actualOffAxisSource_eq, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
    change normalProjection (B.sourceGauge.symm (A.base u)) ≠ 0
    rw [← r.target_value]
    exact h.2
  let s := B.regularPair (A.base u) huB hrB
  have same : s.source = r.target :=
    Subtype.ext (s.source_value.trans r.target_value.symm)
  have hb : coverPoint n (S.atlas.charts t).chart s.target =
      coverPoint n (S.atlas.charts q).chart r.target :=
    s.base_eq.trans (congrArg (coverPoint n (S.atlas.charts q).chart) same)
  have htC : s.target.val = C.targetGauge.symm (C.base u) := by
    rw [hcomp]
    exact s.target_value
  let T := ((S.atlas.charts p).fiberIsometry r.source).symm a
  have ha := A.transition_actual u huA r.source r.target r.source_value r.target_value
    r.base_eq T
  have hb' := B.transition_actual (A.base u) huB r.target s.target r.target_value
    s.target_value hb (r.base_eq.symm ▸ T)
  have hc := C.transition_actual u huC r.source s.target r.source_value htC
    (hb.trans r.base_eq) T
  simp only [T,LinearIsometryEquiv.apply_symm_apply] at ha hc
  rw [ha,hb',hc,transport_trans x d n S r.base_eq hb]

/-- Exact triple law on any original open triple-arrow source. -/
theorem transition_comp
    (A : FixedArrow x d n S hn β p q bp bq)
    (B : FixedArrow x d n S hn β q t bq bt)
    (C : FixedArrow x d n S hn β p t bp bt)
    (U : Set E4) (oU : IsOpen U)
    (subA : U ⊆ A.base.source) (subC : U ⊆ C.base.source)
    (mapB : MapsTo A.base U B.base.source)
    (value : ∀ u ∈ U, C.base u = B.base (A.base u))
    (u : E4) (hu : u ∈ U) :
    C.transition u = (A.transition u).trans (B.transition (A.base u)) := by
  apply LinearIsometryEquiv.ext
  intro a
  have hl : ContinuousOn (fun y => C.transition y a) U :=
    ((C.transition_smooth.mono subC).clm_apply contDiffOn_const).continuousOn
  have hr : ContinuousOn (fun y => B.transition (A.base y) (A.transition y a)) U :=
    ((B.transition_smooth.comp (A.smooth.mono subA) mapB).clm_apply
      ((A.transition_smooth.mono subA).clm_apply contDiffOn_const)).continuousOn
  have he : EqOn (fun y => C.transition y a)
      (fun y => B.transition (A.base y) (A.transition y a)) (U ∩ A.regularSet) := by
    intro y hy
    exact transition_comp_regular A B C y (subA hy.1) (mapB hy.1) (subC hy.1)
      (value y hy.1) hy.2 a
  apply he.of_subset_closure hl hr inter_subset_left ?_ hu
  intro y hy
  exact oU.inter_closure ⟨hy,A.regularSet_dense y⟩

#print axioms transition_bracket
#print axioms transition_orientation
#print axioms transition_identity
#print axioms transition_comp
end P026GG28RetainedLaws
end KnotHolonomy.ContractRevision20261117.SourceForward0306
