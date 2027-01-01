import P026GG28RetainedLaws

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




namespace P026GG28RetainedGroupoid
open P026GG28RetainedGlobal P026GG28RetainedGlue P026GG28RetainedLaws
open GG28Construction

/-- The identity is on the entire unchanged retained chart domain. -/
def identity (hn : 0 < n) (β : ℝ) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) : FixedArrow x d n S hn β p p bp bp where
  base := OpenPartialHomeomorph.ofSet
    (retained809NormalizedChart x d n S hn β p bp).domain
    (retained809NormalizedChart x d n S hn β p bp).domain_open
  smooth := contDiffOn_id
  source := Subset.rfl
  target := Subset.rfl
  projection := fun _ _ => rfl

variable {x d n S} {hn : 0 < n} {β : ℝ} {p q t : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {bq : retained949Domain x d n S q}
  {bt : retained949Domain x d n S t}

def inverse (A : FixedArrow x d n S hn β p q bp bq)
    (smoothInv : ContDiffOn ℝ ∞ A.base.symm A.base.target) :
    FixedArrow x d n S hn β q p bq bp where
  base := A.base.symm
  smooth := smoothInv
  source := A.target
  target := A.source
  projection := by
    intro y hy
    have h := A.projection (A.base.symm y) (A.base.map_target hy)
    rw [A.base.right_inv hy] at h
    exact h.symm

def compose (A : FixedArrow x d n S hn β p q bp bq)
    (B : FixedArrow x d n S hn β q t bq bt) :
    FixedArrow x d n S hn β p t bp bt where
  base := A.base.trans B.base
  smooth := B.smooth.comp (A.smooth.mono (fun _ h => h.1)) (fun _ h => h.2)
  source := fun _ h => A.source h.1
  target := fun _ h => B.target h.1
  projection := by
    intro u hu
    change (retained809NormalizedChart x d n S hn β t bt).projection (B.base (A.base u)) = _
    rw [B.projection (A.base u) hu.2,A.projection u hu.1]

theorem identity_fibre (u : E4)
    (hu : u ∈ (retained809NormalizedChart x d n S hn β p bp).domain) :
    (identity x d n S hn β p bp).transition u = LinearIsometryEquiv.refl ℝ AdjointModel :=
  transition_identity _ (fun _ _ => rfl) u hu

theorem compose_fibre (A : FixedArrow x d n S hn β p q bp bq)
    (B : FixedArrow x d n S hn β q t bq bt) (u : E4)
    (hu : u ∈ (compose A B).base.source) :
    (compose A B).transition u = (A.transition u).trans (B.transition (A.base u)) :=
  transition_comp A B (compose A B) _ (compose A B).base.open_source
    (fun _ h => h.1) Subset.rfl (fun _ h => h.2) (fun _ _ => rfl) u hu

theorem inverse_fibre (A : FixedArrow x d n S hn β p q bp bq)
    (smoothInv : ContDiffOn ℝ ∞ A.base.symm A.base.target)
    (u : E4) (hu : u ∈ A.base.source) :
    (inverse A smoothInv).transition (A.base u) = (A.transition u).symm := by
  have h := transition_comp A (inverse A smoothInv) (identity x d n S hn β p bp)
    A.base.source A.base.open_source Subset.rfl A.source
    (fun _ h => A.base.map_source h) (fun y hy => (A.base.left_inv hy).symm) u hu
  rw [identity_fibre u (A.source hu)] at h
  apply LinearIsometryEquiv.ext
  intro a
  have hv := congrArg (fun e : AdjointModel ≃ₗᵢ[ℝ] AdjointModel =>
    e ((A.transition u).symm a)) h
  change (A.transition u).symm a =
    (inverse A smoothInv).transition (A.base u) (A.transition u ((A.transition u).symm a)) at hv
  rw [LinearIsometryEquiv.apply_symm_apply] at hv
  exact hv.symm

/-- A genuine retained deck base map has precisely the original finite
isotropy action, including every fixed-axis point. -/
theorem deck_fibre (A : FixedArrow x d n S hn β p p bp bp) (k : ZMod n)
    (value : ∀ u ∈ A.base.source, A.base u = A.sourceGauge
      (deckCoordinates n (k.val : ℤ) (A.sourceGauge.symm u)))
    (u : E4) (hu : u ∈ A.base.source) :
    A.transition u = (S.atlas.charts p).isotropy (k.val : ℤ) := by
  apply LinearIsometryEquiv.ext
  intro a
  have hl : ContinuousOn (fun y => A.transition y a) A.base.source :=
    (A.transition_smooth.clm_apply contDiffOn_const).continuousOn
  have he : EqOn (fun y => A.transition y a)
      (fun _ => (S.atlas.charts p).isotropy (k.val : ℤ) a)
      (A.base.source ∩ A.regularSet) := by
    intro y hy
    let r := A.regularPair y hy.1 hy.2
    have hd : r.target.val = deckCoordinates n (k.val : ℤ) r.source.val := by
      rw [r.target_value,value y hy.1]
      change A.sourceGauge.symm (A.sourceGauge
        (deckCoordinates n (k.val : ℤ) (A.sourceGauge.symm y))) = _
      rw [A.sourceGauge.symm_apply_apply,← r.source_value]
    let T := ((S.atlas.charts p).fiberIsometry r.source).symm a
    have hA := A.transition_actual y hy.1 r.source r.target r.source_value r.target_value
      r.base_eq T
    have hD := (S.atlas.charts p).deck_fibers (k.val : ℤ) r.source r.target hd r.base_eq T
    have h := hA.trans hD
    simpa only [T,LinearIsometryEquiv.apply_symm_apply] using h
  apply he.of_subset_closure hl continuousOn_const inter_subset_left ?_ hu
  intro y hy
  exact A.base.open_source.inter_closure ⟨hy,A.regularSet_dense y⟩

#print axioms identity_fibre
#print axioms compose_fibre
#print axioms inverse_fibre
#print axioms deck_fibre
end P026GG28RetainedGroupoid
end KnotHolonomy.ContractRevision20261117.SourceForward0306
