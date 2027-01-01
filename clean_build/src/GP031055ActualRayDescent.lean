import GP031055OutgoingSeam
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
abbrev SigmaFrame := Fin 2 → V2
def sigmaRayFromPieces (ray : SurfacePiece x d G → SigmaFrame → Prop) (y : OriginalSigma x d G) (v : SigmaFrame) : Prop :=
  ∃ w : SurfacePiece x d G, surfacePiecePoint x d G w = y ∧ ray w v
theorem caps_disjoint_on_sigma (w : outgoingParameterOpen x d) (z : physicalIncomingDisk) :
    pushedOutgoingToFull x d G w ≠ incomingDiskInDivisor x d G z := by
  intro h
  exact distinct_cap_images x d G (outgoingParameterToCap x d w) (incomingDiskToBall z) (congrArg Subtype.val h)
theorem actualSurfaceRay_glues (ray : SurfacePiece x d G → SigmaFrame → Prop)
    (incoming : ∀ (u : IncomingSurfaceParam x d) v, ray (.inl (.inr (incomingDiskSeamPt x d u))) v ↔
      ray (.inr (incomingOriginalSurfaceSeamPt x d G u)) v)
    (outgoing : ∀ (u : outgoingMeetsRetained x d G) v, ray (.inl (.inl u.val)) v ↔ ray (.inr (toRetainedOuter x d G u)) v)
    (p : SurfacePiece x d G) (v : SigmaFrame) :
    sigmaRayFromPieces x d G ray (surfacePiecePoint x d G p) v ↔ ray p v := by
  have oc (a : outgoingParameterOpen x d) (b : originalSurfacePortion x d G)
      (e : pushedOutgoingToFull x d G a = retainedInDivisor x d G b) :
      ray (.inl (.inl a)) v ↔ ray (.inr b) v := by
    let u : outgoingMeetsRetained x d G := ⟨a,⟨b,e.symm⟩⟩
    have hr : toRetainedOuter x d G u = b := (retainedInDivisor_open x d G).injective ((toRetainedOuter_eq x d G u).trans e)
    exact hr ▸ outgoing u v
  have ic (a : physicalIncomingDisk) (b : originalSurfacePortion x d G)
      (e : incomingDiskInDivisor x d G a = retainedInDivisor x d G b) :
      ray (.inl (.inr a)) v ↔ ray (.inr b) v := by
    obtain ⟨u,rfl,rfl⟩ := (incoming_seam_full_graph x d G a b).mp e
    exact incoming u v
  constructor
  · rintro ⟨q,eq,hq⟩
    rcases q with (a|a)|a <;> rcases p with (b|b)|b
    · exact ((pushedOutgoingToFull_isOpenEmbedding x d G).injective eq) ▸ hq
    · exact (caps_disjoint_on_sigma x d G a b eq).elim
    · exact (oc a b eq).mp hq
    · exact (caps_disjoint_on_sigma x d G b a eq.symm).elim
    · exact ((incomingDiskInDivisor_isOpenEmbedding x d G).injective eq) ▸ hq
    · exact (ic a b eq).mp hq
    · exact (oc b a eq.symm).mpr hq
    · exact (ic b a eq.symm).mpr hq
    · exact ((retainedInDivisor_open x d G).injective eq) ▸ hq
  · exact fun hp => ⟨p,rfl,hp⟩
#print axioms actualSurfaceRay_glues
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055
