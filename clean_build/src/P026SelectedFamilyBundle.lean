import P026FullFamilyGroupoid
import P026SelectedModelBundle
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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


namespace P026SelectedFamilyBundle
open P026FullBundle P026FullFamilyGroupoid
open Geometry.GG02.NormalizedFamily809 GG28Construction

variable (anchor : Circle) (hn : 0 < n) (D7 : GG07Data x d n S hn)
  (D : Family x d n S hn D7.charts.beta)

def selectedTransition (f : D7.native.Arrow) : E4 → ModelMap :=
  D.E (selectedArrow x d n S hn D7 f
    (D7.charts.finite.index (D7.native.sourceChart f))
    (D7.charts.finite.index (D7.native.targetChart f)) rfl rfl)

/-- Reindexing the same native arrow changes no model operator. -/
theorem selectedTransition_eq (f : D7.native.Arrow)
    (i j : Normalized809Index x d n S)
    (hs : D7.charts.finite.index (D7.native.sourceChart f) = i)
    (ht : D7.charts.finite.index (D7.native.targetChart f) = j) :
    selectedTransition x d n S hn D7 D f = D.E (selectedArrow x d n S hn D7 f i j hs ht) := by
  cases hs
  cases ht
  rfl

theorem selectedIdentity (i : D7.native.Chart) (z : E4) (hz : z ∈ D7.native.domain i) :
    selectedTransition x d n S hn D7 D (D7.laws.identity i) z =
      LinearIsometryEquiv.refl ℝ AdjointModel := by
  let I := selectedArrow x d n S hn D7 (D7.laws.identity i)
    (D7.charts.finite.index i) (D7.charts.finite.index i)
    (congrArg D7.charts.finite.index (D7.laws.identity_source i))
    (congrArg D7.charts.finite.index (D7.laws.identity_target i))
  have hd : I.base.source = D7.native.domain i := D7.laws.identity_domain i
  have hid : ∀ u ∈ I.base.source, I.base u = u := by
    intro u hu
    exact D7.laws.identity_apply i u (hd ▸ hu)
  rw [selectedTransition_eq x d n S hn D7 D (D7.laws.identity i)
    (D7.charts.finite.index i) (D7.charts.finite.index i)
    (congrArg D7.charts.finite.index (D7.laws.identity_source i))
    (congrArg D7.charts.finite.index (D7.laws.identity_target i))]
  exact D.identity I hid z (hd.symm ▸ hz)

theorem selectedCompose (a b : D7.native.Arrow)
    (h : D7.native.targetChart a = D7.native.sourceChart b)
    (z : E4) (hz : z ∈ D7.native.arrowDomain a)
    (hw : D7.native.arrow a z ∈ D7.native.arrowDomain b) :
    selectedTransition x d n S hn D7 D (D7.laws.compose a b h) z =
      (selectedTransition x d n S hn D7 D a z).trans
        (selectedTransition x d n S hn D7 D b (D7.native.arrow a z)) := by
  let i := D7.charts.finite.index (D7.native.sourceChart a)
  let j := D7.charts.finite.index (D7.native.targetChart a)
  let k := D7.charts.finite.index (D7.native.targetChart b)
  let A := selectedArrow x d n S hn D7 a i j rfl rfl
  let B := selectedArrow x d n S hn D7 b j k (congrArg D7.charts.finite.index h.symm) rfl
  let C := selectedArrow x d n S hn D7 (D7.laws.compose a b h) i k
    (congrArg D7.charts.finite.index (D7.laws.compose_source a b h))
    (congrArg D7.charts.finite.index (D7.laws.compose_target a b h))
  have hc : BaseComp x d n S A B C := by
    intro u _huC huA huB
    exact D7.laws.compose_apply a b h u huA huB
  rw [selectedTransition_eq x d n S hn D7 D (D7.laws.compose a b h) i k
      (congrArg D7.charts.finite.index (D7.laws.compose_source a b h))
      (congrArg D7.charts.finite.index (D7.laws.compose_target a b h)),
    selectedTransition_eq x d n S hn D7 D a i j rfl rfl,
    selectedTransition_eq x d n S hn D7 D b j k (congrArg D7.charts.finite.index h.symm) rfl]
  exact D.compose A B C hc z (D7.laws.compose_mem a b h z hz hw) hz hw

theorem selectedInverse (a : D7.native.Arrow) (z : E4)
    (hz : z ∈ D7.native.arrowDomain a) :
    selectedTransition x d n S hn D7 D (D7.laws.inverse a) (D7.native.arrow a z) =
      (selectedTransition x d n S hn D7 D a z).symm := by
  let i := D7.charts.finite.index (D7.native.sourceChart a)
  let j := D7.charts.finite.index (D7.native.targetChart a)
  let A := selectedArrow x d n S hn D7 a i j rfl rfl
  let B := selectedArrow x d n S hn D7 (D7.laws.inverse a) j i
    (congrArg D7.charts.finite.index (D7.laws.inverse_source a))
    (congrArg D7.charts.finite.index (D7.laws.inverse_target a))
  let I := selectedArrow x d n S hn D7 (D7.laws.identity (D7.native.sourceChart a)) i i
    (congrArg D7.charts.finite.index (D7.laws.identity_source (D7.native.sourceChart a)))
    (congrArg D7.charts.finite.index (D7.laws.identity_target (D7.native.sourceChart a)))
  have hd : I.base.source = D7.native.domain (D7.native.sourceChart a) :=
    D7.laws.identity_domain (D7.native.sourceChart a)
  have subI : A.base.source ⊆ I.base.source := by
    intro u hu
    rw [hd]
    exact D7.native.arrowDomain_subset a hu
  have mapB : MapsTo A.base A.base.source B.base.source := by
    intro u hu
    exact D7.laws.inverse_mem a u hu
  have hid : ∀ u ∈ I.base.source, I.base u = u := by
    intro u hu
    exact D7.laws.identity_apply (D7.native.sourceChart a) u (hd ▸ hu)
  have hback : ∀ u ∈ A.base.source, B.base (A.base u) = u := by
    intro u hu
    exact D7.laws.inverse_apply a u hu
  rw [selectedTransition_eq x d n S hn D7 D (D7.laws.inverse a) j i
    (congrArg D7.charts.finite.index (D7.laws.inverse_source a))
    (congrArg D7.charts.finite.index (D7.laws.inverse_target a)),
    selectedTransition_eq x d n S hn D7 D a i j rfl rfl]
  exact D.inverse A B I mapB subI hid hback z hz

/-- The remaining concrete local fields, supplied by the already constructed
original full-family transitions. -/
def InverseSmooth : Prop :=
  ∀ {i j} (A : Arrow x d n S hn D7.charts.beta i j),
    ContDiffOn ℝ ∞ (fun u => (D.E A u).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source

def BracketLaw : Prop :=
  ∀ {i j} (A : Arrow x d n S hn D7.charts.beta i j) u, u ∈ A.base.source → ∀ v w,
    D.E A u (nativeBracket v w) = nativeBracket (D.E A u v) (D.E A u w)

def DeckLaw : Prop :=
  ∀ {i} (A : Arrow x d n S hn D7.charts.beta i i)
    (g : ZMod (normalized809Family x d n S hn D7.charts.beta i).order),
    (∀ u ∈ A.base.source,
      A.base u = (normalized809Family x d n S hn D7.charts.beta i).deck g u) →
    ∀ u ∈ A.base.source,
      D.E A u = originalChartNativeDeck x d n S anchor hn D7.charts.beta i g

theorem selectedDeck (hDeck : DeckLaw x d n S anchor hn D7 D)
    (i : D7.native.Chart) (g : ZMod (D7.native.order i)) (z : E4)
    (hz : z ∈ D7.native.domain i) :
    selectedTransition x d n S hn D7 D (D7.laws.deckArrow i g) z =
      originalChartNativeDeck x d n S anchor hn D7.charts.beta (D7.charts.finite.index i) g := by
  let A := selectedArrow x d n S hn D7 (D7.laws.deckArrow i g)
    (D7.charts.finite.index i) (D7.charts.finite.index i)
    (congrArg D7.charts.finite.index (D7.laws.deckArrow_source i g))
    (congrArg D7.charts.finite.index (D7.laws.deckArrow_target i g))
  have hd : A.base.source = D7.native.domain i := D7.laws.deckArrow_domain i g
  have hbase : ∀ u ∈ A.base.source,
      A.base u = (normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).deck g u := by
    intro u hu
    exact D7.laws.deckArrow_apply i g u (hd ▸ hu)
  rw [selectedTransition_eq x d n S hn D7 D (D7.laws.deckArrow i g)
    (D7.charts.finite.index i) (D7.charts.finite.index i)
    (congrArg D7.charts.finite.index (D7.laws.deckArrow_source i g))
    (congrArg D7.charts.finite.index (D7.laws.deckArrow_target i g))]
  exact hDeck A g hbase z (hd.symm ▸ hz)

/-- Bind the fully proved family to the literal accepted D7 and its actual
native identity, inverse, composition and deck arrows. -/
def selectedModelBundleOfFamily
    (hInv : InverseSmooth x d n S hn D7 D)
    (hBracket : BracketLaw x d n S hn D7 D)
    (hDeck : DeckLaw x d n S anchor hn D7 D) : ModelBundle x d S anchor hn D7 where
  transition := selectedTransition x d n S hn D7 D
  smooth := fun a => D.smooth (selectedArrow x d n S hn D7 a _ _ rfl rfl)
  inverse_smooth := fun a => hInv (selectedArrow x d n S hn D7 a _ _ rfl rfl)
  bracket := fun a => hBracket (selectedArrow x d n S hn D7 a _ _ rfl rfl)
  identity := selectedIdentity x d n S hn D7 D
  inverse := selectedInverse x d n S hn D7 D
  compose := selectedCompose x d n S hn D7 D
  deck := selectedDeck x d n S anchor hn D7 D hDeck

#print axioms selectedIdentity
#print axioms selectedCompose
#print axioms selectedInverse
#print axioms selectedModelBundleOfFamily
end P026SelectedFamilyBundle
end KnotHolonomy.ContractRevision20261117.SourceForward0306
