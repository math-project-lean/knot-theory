import P026FullRegularity
import P026DenseFrameGroupoid
import P026OppositeCapsDisjoint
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


namespace P026FullFamilyGroupoid
open P026FullBundle P026FullRegularity P026FullOriginalRead
open Geometry.GG02.NormalizedFamily809

abbrev ModelMap := AdjointModel ≃ₗᵢ[ℝ] AdjointModel
abbrev TransitionFamily (hn : 0 < n) (β : ℝ) :=
  ∀ {i j : Normalized809Index x d n S}, Arrow x d n S hn β i j → E4 → ModelMap
abbrev CommonFrames := Normalized809Index x d n S → E4 → ModelMap

def SmoothFamily (hn : 0 < n) (β : ℝ) (E : TransitionFamily x d n S hn β) : Prop :=
  ∀ {i j} (A : Arrow x d n S hn β i j),
    ContDiffOn ℝ ∞ (fun u => (E A u).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source

def Factors (hn : 0 < n) (β : ℝ) (E : TransitionFamily x d n S hn β)
    (F : CommonFrames x d n S) : Prop :=
  ∀ {i j} (A : Arrow x d n S hn β i j) (u : E4), u ∈ A.base.source →
    Regular x d n S hn β i u →
    (∃ q, OriginalLift x d n S ((normalized809Family x d n S hn β i).projection u) q) →
    ∀ v, E A u (F i u v) = F j (A.base u) v

def BaseComp {hn : 0 < n} {β : ℝ} {i j k : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β j k)
    (C : Arrow x d n S hn β i k) : Prop :=
  ∀ u ∈ C.base.source, u ∈ A.base.source → A.base u ∈ B.base.source →
    C.base u = B.base (A.base u)

def CompositionRule (hn : 0 < n) (β : ℝ) (E : TransitionFamily x d n S hn β)
    (i j k : Normalized809Index x d n S) : Prop :=
  ∀ (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β j k)
    (C : Arrow x d n S hn β i k), BaseComp x d n S A B C →
    ∀ u ∈ C.base.source, u ∈ A.base.source → A.base u ∈ B.base.source →
      E C u = (E A u).trans (E B (A.base u))

def IdentityRule (hn : 0 < n) (β : ℝ) (E : TransitionFamily x d n S hn β)
    (i : Normalized809Index x d n S) : Prop :=
  ∀ (A : Arrow x d n S hn β i i), (∀ u ∈ A.base.source, A.base u = u) →
    ∀ u ∈ A.base.source, E A u = LinearIsometryEquiv.refl ℝ _

/-- A small generic container; the literal family predicates below keep
large original dependent chart terms out of generated structure projections. -/
structure FamilyShape (Carrier Frames : Type*)
    (P_smooth : Carrier → Prop) (P_factor : Carrier → Frames → Prop)
    (P_incoming_comp P_outgoing_comp P_incoming_id P_outgoing_id : Carrier → Prop) where
  E : Carrier
  frame : Frames
  smooth : P_smooth E
  factor : P_factor E frame
  incoming_comp : P_incoming_comp E
  outgoing_comp : P_outgoing_comp E
  incoming_id : P_incoming_id E
  outgoing_id : P_outgoing_id E

/-- Internal assembly data only.  The final original construction supplies
its already-proved concrete E, physical frame factors, and original cap laws. -/
abbrev Family (hn : 0 < n) (β : ℝ) :=
  FamilyShape (TransitionFamily x d n S hn β) (CommonFrames x d n S)
    (SmoothFamily x d n S hn β) (Factors x d n S hn β)
    (fun E => ∀ a b c : incomingCapBall,
      CompositionRule x d n S hn β E (.inr (.inl a)) (.inr (.inl b)) (.inr (.inl c)))
    (fun E => ∀ a b c : actual962FullPiece x d n,
      CompositionRule x d n S hn β E (.inl a) (.inl b) (.inl c))
    (fun E => ∀ a : incomingCapBall, IdentityRule x d n S hn β E (.inr (.inl a)))
    (fun E => ∀ a : actual962FullPiece x d n, IdentityRule x d n S hn β E (.inl a))

namespace Family
variable {x d n S} {hn : 0 < n} {β : ℝ}
  (D : Family x d n S hn β)

/-- Any triple with one original chart factors at a common original physical
point on the dense regular locus, then extends across every actual axis. -/
theorem compose_with_noncap {i j k : Normalized809Index x d n S}
    (hkind : Noncap x d n S i ∨ Noncap x d n S j ∨ Noncap x d n S k)
    (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β j k)
    (C : Arrow x d n S hn β i k) (hcomp : BaseComp x d n S A B C)
    (u : E4) (huC : u ∈ C.base.source) (huA : u ∈ A.base.source)
    (huB : A.base u ∈ B.base.source) :
    D.E C u = (D.E A u).trans (D.E B (A.base u)) := by
  let U := C.base.source ∩ (A.base.trans B.base).source
  have oU : IsOpen U := C.base.open_source.inter (A.base.trans B.base).open_source
  have subA : U ⊆ A.base.source := fun _ h => h.2.1
  have subC : U ⊆ C.base.source := fun _ h => h.1
  have mapB : MapsTo A.base U B.base.source := fun _ h => h.2.2
  have hu : u ∈ U := ⟨huC,huA,huB⟩
  have lift (z : E4) (hz : z ∈ U ∩ {z | Regular x d n S hn β i z}) :
      ∃ q, OriginalLift x d n S ((normalized809Family x d n S hn β i).projection z) q := by
    rcases hkind with hi | hj | hk
    · exact noncap_lift x d n S hn β i hi z (A.source (subA hz.1)) hz.2
    · exact lift_of_noncap_target x d n S A hj z (subA hz.1) hz.2
    · exact lift_of_noncap_target x d n S C hk z (subC hz.1) hz.2
  apply P026DenseFrameGroupoid.compose_on_closure U {z | Regular x d n S hn β i z}
    (closure_regular x d n S hn β i U oU (fun _ h => A.source (subA h)))
    (fun z => D.frame i z) (fun z => D.frame j (A.base z))
    (fun z => D.frame k (C.base z)) (D.E A) (fun z => D.E B (A.base z)) (D.E C)
    ((D.smooth A).mono subA) ((D.smooth B).comp (A.smooth.mono subA) mapB)
    ((D.smooth C).mono subC) ?_ ?_ ?_ u hu
  · intro z hz v
    exact D.factor A z (subA hz.1) hz.2 (lift z hz) v
  · intro z hz v
    rw [hcomp z (subC hz.1) (subA hz.1) (mapB hz.1)]
    exact D.factor B (A.base z) (mapB hz.1)
      (regular_target x d n S A z (subA hz.1) hz.2)
      (lift_target x d n S A z (subA hz.1) (lift z hz)) v
  · intro z hz v
    exact D.factor C z (subC hz.1) hz.2 (lift z hz) v

omit D in
theorem outgoing_incoming_false {a : actual962FullPiece x d n} {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inl a) (.inr (.inl b)))
    (u : E4) (hu : u ∈ A.base.source) : False :=
  GG28Construction.normalized_opposite_caps_ne x d n S hn β a b u (A.base u)
    (A.source hu) (A.target (A.base.map_source hu)) (A.projection u hu).symm

omit D in
theorem incoming_outgoing_false {a : incomingCapBall} {b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inl b))
    (u : E4) (hu : u ∈ A.base.source) : False :=
  GG28Construction.normalized_opposite_caps_ne x d n S hn β b a (A.base u) u
    (A.target (A.base.map_source hu)) (A.source hu) (A.projection u hu)

/-- Composition for every genuine arrow triple in the complete unchanged
family, including every mixed cap and original-chart combination. -/
theorem compose {i j k : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β j k)
    (C : Arrow x d n S hn β i k) (hcomp : BaseComp x d n S A B C)
    (u : E4) (huC : u ∈ C.base.source) (huA : u ∈ A.base.source)
    (huB : A.base u ∈ B.base.source) :
    D.E C u = (D.E A u).trans (D.E B (A.base u)) := by
  by_cases hkind : Noncap x d n S i ∨ Noncap x d n S j ∨ Noncap x d n S k
  · exact D.compose_with_noncap hkind A B C hcomp u huC huA huB
  have hi : ¬ Noncap x d n S i := fun h => hkind (Or.inl h)
  have hj : ¬ Noncap x d n S j := fun h => hkind (Or.inr (Or.inl h))
  have hk : ¬ Noncap x d n S k := fun h => hkind (Or.inr (Or.inr h))
  rcases cap_cases x d n S i hi with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases cap_cases x d n S j hj with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    rcases cap_cases x d n S k hk with ⟨c,rfl⟩ | ⟨c,rfl⟩
  · exact D.outgoing_comp a b c A B C hcomp u huC huA huB
  · exact (outgoing_incoming_false C u huC).elim
  · exact (outgoing_incoming_false A u huA).elim
  · exact (outgoing_incoming_false A u huA).elim
  · exact (incoming_outgoing_false A u huA).elim
  · exact (incoming_outgoing_false A u huA).elim
  · exact (incoming_outgoing_false C u huC).elim
  · exact D.incoming_comp a b c A B C hcomp u huC huA huB

/-- Identity on every unchanged chart, including all axes. -/
theorem identity {i : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i i)
    (hid : ∀ u ∈ A.base.source, A.base u = u)
    (u : E4) (hu : u ∈ A.base.source) :
    D.E A u = LinearIsometryEquiv.refl ℝ AdjointModel := by
  by_cases hi : Noncap x d n S i
  · apply P026DenseFrameGroupoid.identity_on_closure A.base.source
      {z | Regular x d n S hn β i z}
      (closure_regular x d n S hn β i A.base.source A.base.open_source A.source)
      (D.frame i) (D.E A) (D.smooth A) ?_ u hu
    intro z hz v
    have h := D.factor A z hz.1 hz.2
      (noncap_lift x d n S hn β i hi z (A.source hz.1) hz.2) v
    rwa [hid z hz.1] at h
  · rcases cap_cases x d n S i hi with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact D.outgoing_id a A hid u hu
    · exact D.incoming_id a A hid u hu

/-- Inversion follows from the just-proved composition and identity laws.
The final native assembly supplies its actual native identity arrow I. -/
theorem inverse {i j : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β j i)
    (I : Arrow x d n S hn β i i)
    (mapB : MapsTo A.base A.base.source B.base.source)
    (subI : A.base.source ⊆ I.base.source)
    (hid : ∀ u ∈ I.base.source, I.base u = u)
    (hback : ∀ u ∈ A.base.source, B.base (A.base u) = u)
    (u : E4) (hu : u ∈ A.base.source) :
    D.E B (A.base u) = (D.E A u).symm := by
  have hcomp : BaseComp x d n S A B I := by
    intro z hzI hzA _hzB
    exact (hid z hzI).trans (hback z hzA).symm
  have h := D.compose A B I hcomp u (subI hu) hu (mapB hu)
  rw [D.identity I hid u (subI hu)] at h
  apply LinearIsometryEquiv.ext
  intro v
  have hv := congrArg (fun F : ModelMap => F ((D.E A u).symm v)) h
  change (D.E A u).symm v = D.E B (A.base u) (D.E A u ((D.E A u).symm v)) at hv
  rw [LinearIsometryEquiv.apply_symm_apply] at hv
  exact hv.symm

#print axioms compose
#print axioms identity
#print axioms inverse
end Family
end P026FullFamilyGroupoid
end KnotHolonomy.ContractRevision20261117.SourceForward0306
