import CT01OutgoingSameSeamSupportedChain
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutSignedClosure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01OutgoingFixedClockCapAvoidance
open CT01OutgoingSameSeamSupportedChain
attribute [local instance] quotientTopology

private theorem push_comp {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] (f : C(A,B)) (g : C(B,Z)) (n : ℕ) (v : (chains A).X n) :
    (push (g.comp f)).f n v = (push g).f n ((push f).f n v) :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))) v

private theorem bd_push {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (v : (chains A).X 2) :
    (chains B).d 2 1 ((push f).f 2 v) = (push f).f 1 ((chains A).d 2 1 v) :=
  ConcreteCategory.congr_hom ((push f).comm 2 1) v

private theorem quotient_kills_inclusion {Y : Type} [TopologicalSpace Y] (S : Set Y)
    (z : (chains S).X 2) :
    ((cokernel.π (push (subtypeInclusion S))).f 2).hom
      ((push (subtypeInclusion S)).f 2 z) = 0 :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f 2) (cokernel.condition (push (subtypeInclusion S)))) z

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "O" => outgoingParameterOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "K" => outgoingAtCutCapDomain x d G

def retainedMap : C(R,Y) := ⟨retainedInDivisor x d G,(retainedInDivisor_open x d G).continuous⟩
def incomingMap : C(physicalIncomingDisk,Y) :=
  ⟨incomingDiskInDivisor x d G,(incomingDiskInDivisor_isOpenEmbedding x d G).continuous⟩

/-- With the original signed seam match and an exact outgoing seam fill as input,
one can replace only the outgoing fill. The new chain is closed, and in the
literal original pointed quotient its projection is exactly the retained term.
The result does not identify the new absolute class with any selected old class. -/
theorem cut_replacement_signed_cycle_and_projection
    (t c : T) (θ : Circle) (hc : c.val < t.val)
    (a : (chains Circle).X 1) (b : (chains O).X 2)
    (z : (chains R).X 2) (i : (chains physicalIncomingDisk).X 2)
    (hb : (chains O).d 2 1 b = (push (outgoingSeam x d G t)).f 1 a)
    (hm : (push (retainedMap x d G)).f 1 ((chains R).d 2 1 z) =
      (push (physicalCapMap x d G)).f 1 ((chains O).d 2 1 b) -
        (push (incomingMap x d G)).f 1 ((chains physicalIncomingDisk).d 2 1 i)) :
    let q := ct01CurrentOutgoingPhysicalProduct x d G (θ,c)
    let S : Set Y := ({q} : Set Y)ᶜ
    let P := cokernel.π (push (subtypeInclusion S))
    ∃ v : (chains (K t)).X 2,
      (chains (K t)).d 2 1 v = (push (outgoingAtCutCapSeam x d G t)).f 1 a ∧
      let Z := (push (retainedMap x d G)).f 2 z + (push (incomingMap x d G)).f 2 i -
        (push ((physicalCapMap x d G).comp (subtypeInclusion (K t)))).f 2 v
      (chains Y).d 2 1 Z = 0 ∧
      (P.f 2).hom Z = (P.f 2).hom ((push (retainedMap x d G)).f 2 z) := by
  dsimp only
  let q := ct01CurrentOutgoingPhysicalProduct x d G (θ,c)
  let S : Set Y := ({q} : Set Y)ᶜ
  let P := cokernel.π (push (subtypeInclusion S))
  obtain ⟨v,hv,hbd,w,hw⟩ := outgoing_same_seam_cut_supported x d G t c θ hc a b hb
  refine ⟨v,hv,?_,?_⟩
  · change ((chains Y).d 2 1).hom
      ((push (retainedMap x d G)).f 2 z + (push (incomingMap x d G)).f 2 i -
        (push ((physicalCapMap x d G).comp (subtypeInclusion (K t)))).f 2 v) = 0
    rw [map_sub,map_add]
    change (chains Y).d 2 1 ((push (retainedMap x d G)).f 2 z) +
        (chains Y).d 2 1 ((push (incomingMap x d G)).f 2 i) -
        (chains Y).d 2 1 ((push ((physicalCapMap x d G).comp (subtypeInclusion (K t)))).f 2 v) = 0
    rw [bd_push,bd_push,hbd,hm,hb,push_comp,sub_add_cancel,sub_self]
  · have avoid (s : physicalIncomingDisk) : incomingMap x d G s ∈ S :=
      (outgoingStrictLower_fullVsCutCap x d G θ c t hc).2.2.1 s
    let f : C(physicalIncomingDisk,↥S) :=
      ⟨fun s => ⟨incomingMap x d G s,avoid s⟩,(incomingMap x d G).continuous.subtype_mk _⟩
    have hIF : (subtypeInclusion S).comp f = incomingMap x d G := by
      apply ContinuousMap.ext
      intro s
      rfl
    have hi : (P.f 2).hom ((push (incomingMap x d G)).f 2 i) = 0 := by
      rw [←hIF, push_comp]
      exact quotient_kills_inclusion S ((push f).f 2 i)
    have ho : (P.f 2).hom
        ((push ((physicalCapMap x d G).comp (subtypeInclusion (K t)))).f 2 v) = 0 := by
      rw [←hw]
      exact quotient_kills_inclusion S w
    change (P.f 2).hom ((push (retainedMap x d G)).f 2 z +
      (push (incomingMap x d G)).f 2 i -
      (push ((physicalCapMap x d G).comp (subtypeInclusion (K t)))).f 2 v) = _
    rw [map_sub,map_add,hi,ho,add_zero,sub_zero]

#print axioms cut_replacement_signed_cycle_and_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingCutSignedClosure
