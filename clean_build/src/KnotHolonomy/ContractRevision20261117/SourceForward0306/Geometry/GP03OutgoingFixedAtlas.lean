import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03PhysicalOutgoingPlaneChart
import Mathlib.Geometry.Manifold.LocalDiffeomorph
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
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
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)



/-- One fixed family at all original outgoing points, not different choices per overlap. -/
theorem actualOutgoingPlaneFamily :
    ∃ E : outgoingParameterOpen x d → OpenPartialHomeomorph (quotientPhysicalDivisor x d G) Plane,
      (∀ p,pushedOutgoingToFull x d G p ∈ (E p).source) ∧
      (⋃ p,(E p).source) = Set.range (pushedOutgoingToFull x d G) ∧
      ∀ p q,ContMDiffOn IP IP ∞ (fun z => (E q) ((E p).symm z)) ((E p).target ∩ (E p).symm ⁻¹' (E q).source) := by
  classical
  choose cc ee pc _ ff tt ii using fullDivisorOutgoingPlaneChart x d G
  refine ⟨ee,fun p => (ff p p (pc p)).1,?_,?_⟩
  · ext z; constructor
    · intro hz
      obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hz
      have ht := (ee p).map_source hp
      rw [tt p] at ht
      obtain ⟨u,_,hu⟩ := ii p _ ht
      exact ⟨u,hu.symm.trans ((ee p).left_inv hp)⟩
    · rintro ⟨p,rfl⟩; exact Set.mem_iUnion.mpr ⟨p,(ff p p (pc p)).1⟩
  intro p q
  let c := cc p
  let e := cc q
  let P := ee p
  let Q := ee q
  have pt : P.target = c.target := tt p
  have qt : Q.target = e.target := tt q
  have pi := ii p
  have qi := ii q
  have qf := ff q
  let O := P.target ∩ P.symm ⁻¹' Q.source
  have src (u : outgoingParameterOpen x d) (h : pushedOutgoingToFull x d G u ∈ Q.source) : u.val ∈ e.source := by
    have ht := Q.map_source h
    rw [qt] at ht
    obtain ⟨v,hv,he⟩ := qi _ ht
    rw [Q.left_inv h] at he
    have ev := (pushedOutgoingToFull_isOpenEmbedding x d G).injective he
    rw [ev,hv]; exact e.map_target ht
  have dom (z) (hz : z ∈ O) : z ∈ c.target ∧ c.symm z ∈ e.source := by
    have hp : z ∈ c.target := by rw [←pt]; exact hz.1
    obtain ⟨u,hu,hf⟩ := pi z hp
    have hx : P.symm z ∈ Q.source := hz.2
    rw [hf] at hx
    rw [←hu]; exact ⟨hp,src u hx⟩
  have hs : ContMDiffOn IP IP ∞ (e ∘ c.symm) O :=
    e.contMDiffOn_toFun.comp (c.contMDiffOn_invFun.mono (fun z hz => (dom z hz).1)) (fun z hz => (dom z hz).2)
  apply hs.congr
  intro z hz
  obtain ⟨u,hu,hf⟩ := pi z (dom z hz).1
  change Q (P.symm z) = e (c.symm z)
  rw [hf,←hu]
  apply (qf u _).2
  rw [hu]; exact (dom z hz).2
#print axioms actualOutgoingPlaneFamily
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
