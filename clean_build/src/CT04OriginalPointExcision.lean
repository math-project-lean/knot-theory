import CT04ActualSamePointAbsoluteCalibration
import KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalPointExcision
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open _root_.Topology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "J" => AmbientBoundary d.disk
local notation "Piece" => capAttachmentOriginalPiece x d G

theorem actual_CT04_retained_W_injective :
    let := actualAmbientTopology x d G
    Injective (actualCT09WInX x d G) := by
  let := actualAmbientTopology x d G
  change Injective (actualCT09WInX x d G)
  obtain ⟨r,_,hr,_,_,_⟩ := actual_CT01_retained_W_strong x d G
  intro p q h
  have eq : actual_CT01_retained_W_inclusion x d G p =
      actual_CT01_retained_W_inclusion x d G q := Subtype.ext h
  exact hr.injective eq

/-- The original W interior is posted openly into the exact original X.
This uses the geometric core and original right quotient inclusion,
not a new puncture space or any cut-dependent local embedding. -/
theorem actual_CT04_retained_W_interior_openEmbedding :
    let := actualAmbientTopology x d G
    IsOpenEmbedding (fun p : ↥((J : Set W)ᶜ) => actualCT09WInX x d G p.val) := by
  let := actualAmbientTopology x d G
  let f := actualCT09WInX x d G
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (f.continuous.comp continuous_subtype_val)
  · exact (actual_CT04_retained_W_injective x d G).comp Subtype.val_injective
  · intro S hS
    let B : Set W := (J : Set W)ᶜ
    have hB : IsOpen B := ((𝓡∂ 4).isClosed_boundary (n := ∞) (M := W) (by simp)).isOpen_compl
    have hSU : IsOpen (Subtype.val '' S : Set W) := hB.isOpenMap_subtype_val _ hS
    have hD : Disjoint (Subtype.val '' S : Set W) (J : Set W) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p,_,rfl⟩ hp
      exact p.property hp
    have hopen : IsOpen (ambientCore d.disk '' (Subtype.val '' S : Set W)) :=
      originalCore_image_isOpen (J : Set W) _ hSU hD
    let V : Set Piece := Subtype.val ⁻¹' (ambientCore d.disk '' (Subtype.val '' S : Set W))
    have hV : IsOpen V := hopen.preimage continuous_subtype_val
    have idV : (fun p : B => f p.val) '' S = rightInclusion (actualTwoCapOverlap x d G) '' V := by
      ext z
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨⟨ambientCore d.disk p.val,by
          change (0 : ℝ) < (1 + capAttachmentWidth x d) + 1
          linarith [capAttachmentWidth_pos x d]⟩, ⟨p.val,⟨p,hp,rfl⟩,rfl⟩,rfl⟩
      · rintro ⟨v,⟨_,⟨p,hp,rfl⟩,ep⟩,rfl⟩
        have ev : (⟨ambientCore d.disk p.val,by
          change (0 : ℝ) < (1 + capAttachmentWidth x d) + 1
          linarith [capAttachmentWidth_pos x d]⟩ : Piece) = v := Subtype.ext ep
        exact ⟨p,hp,congrArg (rightInclusion (actualTwoCapOverlap x d G)) ev⟩
    change IsOpen ((fun p : B => f p.val) '' S)
    rw [idV]
    exact (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).isOpenMap _ hV


section Germ
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T1Space A] [T1Space B]

/-- An original chart germ realized by the actual continuous embedding has
a relative homology coordinate equal to its literal global point-pair map. -/
theorem actualPointMap_eq_germ (n : ℕ) (e : OpenPartialHomeomorph A B)
    (f : C(A,B)) (p : A) (hp : p ∈ e.source) (h : EqOn e f e.source)
    (hf : MapsTo f ({p}:Set A)ᶜ ({e p}:Set B)ᶜ) :
    (integralLocalHomologyOpenPartialHomeomorphIso n e p hp).hom.hom =
      integralRelativeHomologyMap n f hf := by
  let S := e.source
  let i : C(S,A) := singularSubspaceInclusion S
  let g : C(S,B) := ⟨fun x => e x,e.continuousOn.domRestrict⟩
  have agree : g = f.comp i := ContinuousMap.ext (fun q => h q.property)
  let E := integralLocalHomologyNeighborhoodIso n p S e.open_source hp
  have read := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n
    e p S e.open_source hp (subset_refl S)
  have comp := integralRelativeHomologyMap_comp n i f
    (neighborhoodPointComplement_mapsTo p S hp) hf
  apply LinearMap.ext
  intro z
  obtain ⟨w,hw⟩ := E.toLinearEquiv.surjective z
  change E.hom.hom w = z at hw
  rw [←hw]
  refine (DFunLike.congr_fun read w).trans ?_
  have transport {u v : C(S,B)} (hu : MapsTo u ({(⟨p,hp⟩ : S)}:Set S)ᶜ ({e p}:Set B)ᶜ)
      (hv : MapsTo v ({(⟨p,hp⟩ : S)}:Set S)ᶜ ({e p}:Set B)ᶜ)
      (eq : u = v) :
      integralRelativeHomologyMap n u hu w = integralRelativeHomologyMap n v hv w := by
    subst v
    rfl
  exact (transport _ _ agree).trans (DFunLike.congr_fun comp w)

end Germ

section OpenGerm
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- Restrict the actual global continuous map to its genuine open
embedding germ. On the whole source of the germ, the forward map is f. -/
def pointGermOfOpenRestriction (f : C(A,B)) (S : Set A) (hS : IsOpen S)
    (ho : IsOpenEmbedding (fun p : S => f p.val)) (p : A) :
    OpenPartialHomeomorph A B := by
  classical
  let l : S → B := fun u => f u.val
  let er : S ≃ Set.range l := Equiv.ofInjective l ho.injective
  let e : PartialEquiv A B :=
    { toFun := f
      invFun := fun z => if hz : z ∈ Set.range l then (er.symm ⟨z,hz⟩).val else p
      source := S
      target := Set.range l
      map_source' := fun y hy => ⟨⟨y,hy⟩,rfl⟩
      map_target' := by
        intro z hz
        change (if ht : z ∈ Set.range l then (er.symm ⟨z,ht⟩).val else p) ∈ S
        rw [dite_eq_left hz]
        exact (er.symm ⟨z,hz⟩).property
      left_inv' := by
        intro y hy
        have hv : f y ∈ Set.range l := ⟨⟨y,hy⟩,rfl⟩
        change (if ht : f y ∈ Set.range l then (er.symm ⟨f y,ht⟩).val else p) = y
        rw [dite_eq_left hv]
        exact congrArg Subtype.val (er.symm_apply_apply (⟨y,hy⟩ : S))
      right_inv' := by
        intro z hz
        change f (if ht : z ∈ Set.range l then (er.symm ⟨z,ht⟩).val else p) = z
        rw [dite_eq_left hz]
        exact congrArg Subtype.val (er.apply_symm_apply ⟨z,hz⟩) }
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict e f.continuous.continuousOn ho.isOpenMap hS

theorem pointGermOfOpenRestriction_source (f : C(A,B)) (S : Set A) (hS : IsOpen S)
    (ho : IsOpenEmbedding (fun p : S => f p.val)) (p : A) :
    (pointGermOfOpenRestriction f S hS ho p).source = S := rfl

theorem pointGermOfOpenRestriction_apply (f : C(A,B)) (S : Set A) (hS : IsOpen S)
    (ho : IsOpenEmbedding (fun p : S => f p.val)) (p z : A) :
    pointGermOfOpenRestriction f S hS ho p z = f z := rfl
end OpenGerm

/-- True local excision for the same original pair, with the actual
continuous jW map exactly equal to an integral linear isomorphism. -/
theorem actual_CT04_retained_W_point_excision (n : ℕ) (q : W)
    (hq : q ∈ (J : Set W)ᶜ) :
    let := actualAmbientTopology x d G
    let jW := actualCT09WInX x d G
    ∃ (h : MapsTo jW ({q}:Set W)ᶜ ({jW q}:Set X)ᶜ)
      (e : integralLocalHomology n q ≃ₗ[ℤ] integralLocalHomology n (jW q)),
      e.toLinearMap = integralRelativeHomologyMap n jW h := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  let jW := actualCT09WInX x d G
  dsimp only
  let S : Set W := (J : Set W)ᶜ
  have hS : IsOpen S :=
    ((𝓡∂ 4).isClosed_boundary (n := ∞) (M := W) (by simp)).isOpen_compl
  let ho : IsOpenEmbedding (fun p : S => jW p.val) :=
    actual_CT04_retained_W_interior_openEmbedding x d G
  let e := pointGermOfOpenRestriction jW S hS ho q
  have hqp : q ∈ e.source := hq
  have hj : MapsTo jW ({q}:Set W)ᶜ ({jW q}:Set X)ᶜ := by
    intro z hz eq
    exact hz (actual_CT04_retained_W_injective x d G eq)
  exact ⟨hj,(integralLocalHomologyOpenPartialHomeomorphIso n e q hqp).toLinearEquiv,
    actualPointMap_eq_germ n e jW q hqp (fun _ _ => rfl) hj⟩

#print axioms actual_CT04_retained_W_injective
#print axioms actual_CT04_retained_W_interior_openEmbedding
#print axioms actual_CT04_retained_W_point_excision
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalPointExcision
