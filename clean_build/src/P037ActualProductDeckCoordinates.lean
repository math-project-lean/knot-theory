import P037PostedActionCoordinates
import P037ActualPhysicalFlat
import P037IncomingTailSign
import P037OutgoingCalibration

/-! The original finite deck has the same literal boundary/clock coordinate
formula on each actual cap tail and its own complete cylinder. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualProductDeck
open P037ProductAction P037ActualNative P037OriginalFlat P037NativeAtlas
open P037IncomingGeometry P037IncomingShort P037SmoothGluing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG25Canonical
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

variable (n : ℕ) [NeZero n]

def incomingBoundaryAction (k : ZMod n) := nativeFiniteDeck (incomingBoundaryPositive n) k

theorem incomingCylinder_action (k : ZMod n) (p : IncomingCylinder) :
    incomingCylinderFiniteDiffeomorph n k p=(incomingBoundaryAction n k p.1,p.2) :=
  nativeFinite_product (incomingBoundaryPositive n) k p

def incomingExpression (k : ZMod n) (ia ja : IncomingChartIndex × ℝ) :=
  expression originalProductCoordinates.symm (incomingFixedBoundaryChart ia.1)
    (incomingFixedBoundaryChart ja.1) ia.2 ja.2 (incomingBoundaryAction n k)

theorem incomingCylinder_value (k : ZMod n) (ia ja : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (globalDeckChange SphereTimeModel incomingCylinderChartE4
      (incomingCylinderFiniteDiffeomorph n) k ia ja).source) :
    globalDeckChange SphereTimeModel incomingCylinderChartE4 (incomingCylinderFiniteDiffeomorph n)
      k ia ja z=incomingExpression n k ia ja z := by
  apply actual_action_value originalProductCoordinates.symm SphereTimeModel
    (incomingCylinderChartE4 ia) (incomingCylinderChartE4 ja) id
    (incomingFixedBoundaryChart ia.1) (incomingFixedBoundaryChart ja.1) ia.2 ja.2
    (incomingCylinderFiniteDiffeomorph n k) (incomingBoundaryAction n k)
  · intro p hp
    rw [incomingCylinderChartE4_source] at hp
    exact hp.1
  · intro p _;rfl
  · intro p _;rfl
  · intro p _ _;exact incomingCylinder_action n k p
  · exact hz

theorem incomingCylinder_derivative (k : ZMod n) (ia ja : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (globalDeckChange SphereTimeModel incomingCylinderChartE4
      (incomingCylinderFiniteDiffeomorph n) k ia ja).source) :
    fderiv ℝ (globalDeckChange SphereTimeModel incomingCylinderChartE4
      (incomingCylinderFiniteDiffeomorph n) k ia ja) z=fderiv ℝ (incomingExpression n k ia ja) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(globalDeckChange SphereTimeModel incomingCylinderChartE4
    (incomingCylinderFiniteDiffeomorph n) k ia ja).open_source.mem_nhds hz] with q hq
  exact incomingCylinder_value n k ia ja q hq

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (β : ℝ) (hβ : 0 < β) (hβw : β ≤ capAttachmentWidth x d)

def incomingTailChange (k : ZMod n) (ia ja : IncomingChartIndex × ℝ) :=
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  globalDeckChange (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
    (shortFiniteDiffeomorph x d β hβ hβw n) k (.inr ia) (.inr ja)

theorem incomingTail_action (k : ZMod n) (q : ShortTail β) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    shortFiniteDiffeomorph x d β hβ hβw n k (shortTailPoint x d β hβw q) =
      shortTailPoint x d β hβw (incomingBoundaryAction n k q.1,q.2) := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  have hc : Semiconj (shortTailPoint x d β hβw) (shortTailRotation β (deckCircle n 1))
      (positiveDeck x d n) := fun p => (nativeRotation_shortTail x d β hβw (deckCircle n 1) p).symm
  change nativeIterateHomeomorph (positiveDeck x d n) k.val (shortTailPoint x d β hβw q)=_
  rw [nativeIterateHomeomorph_apply,←hc.iterate_right k.val q]
  apply congrArg (shortTailPoint x d β hβw)
  simpa only [nativeFiniteDeck,nativeIterateHomeomorph_apply,incomingBoundaryAction,shortTailRotation,incomingBoundaryPositive] using
    nativeFinite_product (incomingBoundaryPositive n) k q

theorem incomingTail_value (k : ZMod n) (ia ja : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (incomingTailChange n x d β hβ hβw k ia ja).source) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    incomingTailChange n x d β hβ hβw k ia ja z =
        incomingExpression n k ia ja z := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  apply posted_product_value SphereTimeModel (𝓡 4) (shortTailPoint x d β hβw)
    (shortTailPoint_isOpenEmbedding x d β hβw)
    (P037IncomingShort.tailChart x d β hβ ia) (P037IncomingShort.tailChart x d β hβ ja)
    (P037IncomingCalibration.charts x d β hβ hβw (.inr ia))
    (P037IncomingCalibration.charts x d β hβ hβw (.inr ja))
    rfl rfl (shortFiniteDiffeomorph x d β hβ hβw n k)
    (fun q => (incomingBoundaryAction n k q.1,q.2))
    (incomingTail_action n x d β hβ hβw k)
    originalProductCoordinates.symm (fun q : ShortTail β => (q.1,q.2.val))
    (incomingFixedBoundaryChart ia.1) (incomingFixedBoundaryChart ja.1) ia.2 ja.2
    (incomingBoundaryAction n k)
  · intro p hp
    exact P037IncomingTailCalibration.tailChart_boundary_source x d β hβ hβw ia p hp
  · intro p _;exact P037IncomingTailCalibration.tailChart_value x d β hβ hβw ia p
  · intro p _;exact P037IncomingTailCalibration.tailChart_value x d β hβ hβw ja p
  · intro p;rfl
  · exact hz

include hβw in
theorem incomingTail_chart_source (ia : IncomingChartIndex × ℝ) (q : ShortTail β)
    (hi : q.1 ∈ (incomingFixedBoundaryChart ia.1).source) :
    q ∈ (P037IncomingShort.tailChart x d β hβ ia).source := by
  refine ⟨?_,?_⟩
  · change q ∈ (tailInclusionDiffeomorph x d β hβ).source
    rw [tailInclusionDiffeomorph_source x d β hβ hβw]
    exact mem_univ q
  · change tailInclusionDiffeomorph x d β hβ q ∈ (P037IncomingGeometry.tailChart x d ia).source
    rw [tailInclusionDiffeomorph_value x d β hβ hβw,P037IncomingGeometry.tailChart_source,
      Set.mem_preimage,incomingCylinderChartE4_source]
    exact ⟨hi,mem_univ _⟩

theorem incomingTail_at_source (k : ZMod n) (ia ja : IncomingChartIndex × ℝ)
    (q : ShortTail β)
    (hi : q.1 ∈ (incomingFixedBoundaryChart ia.1).source)
    (hj : incomingBoundaryAction n k q.1 ∈ (incomingFixedBoundaryChart ja.1).source) :
    P037IncomingShort.tailChart x d β hβ ia q ∈
      (incomingTailChange n x d β hβ hβw k ia ja).source := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  apply posted_action_at_mem SphereTimeModel (𝓡 4) (shortTailPoint x d β hβw)
    (shortTailPoint_isOpenEmbedding x d β hβw)
    (P037IncomingShort.tailChart x d β hβ ia) (P037IncomingShort.tailChart x d β hβ ja)
    (P037IncomingCalibration.charts x d β hβ hβw (.inr ia))
    (P037IncomingCalibration.charts x d β hβ hβw (.inr ja))
    rfl rfl (shortFiniteDiffeomorph x d β hβ hβw n k)
    (fun q => (incomingBoundaryAction n k q.1,q.2))
    (incomingTail_action n x d β hβ hβw k) q
  · exact incomingTail_chart_source x d β hβ hβw ia q hi
  · exact incomingTail_chart_source x d β hβ hβw ja (incomingBoundaryAction n k q.1,q.2) hj

theorem incomingTail_derivative (k : ZMod n) (ia ja : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (incomingTailChange n x d β hβ hβw k ia ja).source) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    fderiv ℝ (incomingTailChange n x d β hβ hβw k ia ja) z =
        fderiv ℝ (incomingExpression n k ia ja) z := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(incomingTailChange n x d β hβ hβw k ia ja).open_source.mem_nhds hz] with q hq
  exact incomingTail_value n x d β hβ hβw k ia ja q hq

section Outgoing
universe u
variable (hn : 0 < n) (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def outgoingBoundaryAction (k : ZMod n) := nativeFiniteDeck (outgoingBoundaryPositive x d n hn) k

theorem outgoingCylinder_action (k : ZMod n) (p : OutgoingCylinder x d n) :
    outgoingCylinderFiniteDiffeomorph x d n hn k p=(outgoingBoundaryAction n x d hn k p.1,p.2) :=
  nativeFinite_product (outgoingBoundaryPositive x d n hn) k p

def outgoingExpression (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ) :=
  expression originalProductCoordinates.symm (outgoingFixedBoundaryChart x d n hn ia.1)
    (outgoingFixedBoundaryChart x d n hn ja.1) ia.2 ja.2 (outgoingBoundaryAction n x d hn k)

theorem outgoingCylinder_value (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
      (outgoingCylinderFiniteDiffeomorph x d n hn) k ia ja).source) :
    globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
      (outgoingCylinderFiniteDiffeomorph x d n hn) k ia ja z=outgoingExpression n x d hn k ia ja z := by
  apply actual_action_value originalProductCoordinates.symm OutgoingNativeProductModel
    (outgoingCylinderChartE4 x d n hn ia) (outgoingCylinderChartE4 x d n hn ja) id
    (outgoingFixedBoundaryChart x d n hn ia.1) (outgoingFixedBoundaryChart x d n hn ja.1) ia.2 ja.2
    (outgoingCylinderFiniteDiffeomorph x d n hn k) (outgoingBoundaryAction n x d hn k)
  · intro p hp
    rw [outgoingCylinderChartE4_source] at hp
    exact hp.1
  · intro p _;rfl
  · intro p _;rfl
  · intro p _ _;exact outgoingCylinder_action n x d hn k p
  · exact hz

theorem outgoingCylinder_derivative (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
      (outgoingCylinderFiniteDiffeomorph x d n hn) k ia ja).source) :
    fderiv ℝ (globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
      (outgoingCylinderFiniteDiffeomorph x d n hn) k ia ja) z =
        fderiv ℝ (outgoingExpression n x d hn k ia ja) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (outgoingCylinderFiniteDiffeomorph x d n hn) k ia ja).open_source.mem_nhds hz] with q hq
  exact outgoingCylinder_value n x d hn k ia ja q hq

def outgoingTailChange (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ) :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  globalDeckChange (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) k (.inr ia) (.inr ja)

theorem outgoingTail_action (k : ZMod n) (q : OutgoingBoundary x d n × gg40SignedTailTime B.gamma) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingCapFiniteDiffeomorph x d S hS anchor hn B k (actualGG40SignedTailPosting x d n hn S anchor B q) =
      actualGG40SignedTailPosting x d n hn S anchor B (outgoingBoundaryAction n x d hn k q.1,q.2) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hc : Semiconj (actualGG40SignedTailPosting x d n hn S anchor B)
      ((outgoingBoundaryPositive x d n hn).prodCongr (Homeomorph.refl (gg40SignedTailTime B.gamma)))
      (outgoingActualPositiveDeckHomeomorph x d n hn) :=
    fun p => (P037OutgoingDeck.shortTailDeck_posting x d n hn S anchor B p).symm
  change nativeIterateHomeomorph (outgoingActualPositiveDeckHomeomorph x d n hn) k.val
    (actualGG40SignedTailPosting x d n hn S anchor B q)=_
  rw [nativeIterateHomeomorph_apply,←hc.iterate_right k.val q]
  apply congrArg (actualGG40SignedTailPosting x d n hn S anchor B)
  simpa only [nativeFiniteDeck,nativeIterateHomeomorph_apply,outgoingBoundaryAction] using
    nativeFinite_product (outgoingBoundaryPositive x d n hn) k q

theorem outgoingTail_value (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingTailChange n x d hn S anchor B hS k ia ja).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingTailChange n x d hn S anchor B hS k ia ja z =
        outgoingExpression n x d hn k ia ja z := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  apply posted_product_value OutgoingNativeProductModel (𝓡 4)
    (actualGG40SignedTailPosting x d n hn S anchor B)
    (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B)
    (P037OutgoingAtlas.tailChart x d n hn S anchor B ia) (P037OutgoingAtlas.tailChart x d n hn S anchor B ja)
    (outgoingMatchedCharts x d S hS anchor hn B (.inr ia))
    (outgoingMatchedCharts x d S hS anchor hn B (.inr ja)) rfl rfl
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k)
    (fun q => (outgoingBoundaryAction n x d hn k q.1,q.2))
    (outgoingTail_action n x d hn S anchor B hS k)
    originalProductCoordinates.symm (fun q : OutgoingBoundary x d n × gg40SignedTailTime B.gamma => (q.1,q.2.val))
    (outgoingFixedBoundaryChart x d n hn ia.1) (outgoingFixedBoundaryChart x d n hn ja.1) ia.2 ja.2
    (outgoingBoundaryAction n x d hn k)
  · intro p hp
    exact P037OutgoingCalibration.tailChart_original_source x d n hn S anchor B ia p hp
  · intro p _;rfl
  · intro p _;rfl
  · intro p;rfl
  · exact hz

theorem outgoingTail_chart_source (ia : OutgoingChartIndex x d n hn × ℝ)
    (q : OutgoingBoundary x d n × gg40SignedTailTime B.gamma)
    (hi : q.1 ∈ (outgoingFixedBoundaryChart x d n hn ia.1).source) :
    q ∈ (P037OutgoingAtlas.tailChart x d n hn S anchor B ia).source := by
  change q ∈ (P037OpenPartial.productOpenInclusion 𝓘(ℝ,BoundaryCoord) (gg40SignedTailTime B.gamma)
    (P037OutgoingAtlas.signedTime_nonempty x d n hn S anchor B)).source ∧
    (q.1,q.2.val) ∈ (outgoingCylinderChartE4 x d n hn ia).source
  constructor
  · rw [P037OpenPartial.productOpenInclusion_source]
    trivial
  · rw [outgoingCylinderChartE4_source]
    exact ⟨hi,mem_univ _⟩

theorem outgoingTail_at_source (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ)
    (q : OutgoingBoundary x d n × gg40SignedTailTime B.gamma)
    (hi : q.1 ∈ (outgoingFixedBoundaryChart x d n hn ia.1).source)
    (hj : outgoingBoundaryAction n x d hn k q.1 ∈ (outgoingFixedBoundaryChart x d n hn ja.1).source) :
    P037OutgoingAtlas.tailChart x d n hn S anchor B ia q ∈
      (outgoingTailChange n x d hn S anchor B hS k ia ja).source := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  apply posted_action_at_mem OutgoingNativeProductModel (𝓡 4)
    (actualGG40SignedTailPosting x d n hn S anchor B)
    (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B)
    (P037OutgoingAtlas.tailChart x d n hn S anchor B ia) (P037OutgoingAtlas.tailChart x d n hn S anchor B ja)
    (outgoingMatchedCharts x d S hS anchor hn B (.inr ia))
    (outgoingMatchedCharts x d S hS anchor hn B (.inr ja)) rfl rfl
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k)
    (fun q => (outgoingBoundaryAction n x d hn k q.1,q.2))
    (outgoingTail_action n x d hn S anchor B hS k) q
  · exact outgoingTail_chart_source n x d hn S anchor B ia q hi
  · exact outgoingTail_chart_source n x d hn S anchor B ja (outgoingBoundaryAction n x d hn k q.1,q.2) hj

theorem outgoingTail_derivative (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingTailChange n x d hn S anchor B hS k ia ja).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    fderiv ℝ (outgoingTailChange n x d hn S anchor B hS k ia ja) z =
        fderiv ℝ (outgoingExpression n x d hn k ia ja) z := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(outgoingTailChange n x d hn S anchor B hS k ia ja).open_source.mem_nhds hz] with q hq
  exact outgoingTail_value n x d hn S anchor B hS k ia ja q hq
end Outgoing

#print axioms incomingTail_derivative
#print axioms outgoingTail_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualProductDeck
