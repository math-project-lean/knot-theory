import CT01OutgoingCutClamp
import Mathlib.AlgebraicTopology.SingularHomology.Basic
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingSameSeamSupportedChain
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01OutgoingFixedClockCapAvoidance
open CT01OutgoingCutClamp
attribute [local instance] quotientTopology

abbrev integralFunctor :=
  (singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

abbrev chains (X : Type) [TopologicalSpace X] := integralFunctor.obj (TopCat.of X)

abbrev push {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A,B)) :=
  integralFunctor.map (TopCat.ofHom f)

private theorem push_comp {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] (f : C(A,B)) (g : C(B,Z)) (n : ℕ) (v : (chains A).X n) :
    (push (g.comp f)).f n v = (push g).f n ((push f).f n v) := by
  have h : push (g.comp f) = push f ≫ push g :=
    integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g)
  exact ConcreteCategory.congr_hom (congrArg (fun k => k.f n) h) v

private theorem boundary_push {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (v : (chains A).X 2) :
    (chains B).d 2 1 ((push f).f 2 v) = (push f).f 1 ((chains A).d 2 1 v) :=
  ConcreteCategory.congr_hom ((push f).comm 2 1) v

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "O" => outgoingParameterOpen x d
local notation "Y" => OriginalSigma x d G
local notation "F" => ct01_current_outgoing_physical_collar_model x d G
local notation "K" => outgoingAtCutCapDomain x d G

def outgoingSeam (t : T) : C(Circle,O) :=
  ⟨fun θ => (F (θ,t)).val,
    continuous_subtype_val.comp ((F).continuous.comp (continuous_id.prodMk continuous_const))⟩

def physicalCapMap : C(O,Y) :=
  ⟨pushedOutgoingToFull x d G,(pushedOutgoingToFull_isOpenEmbedding x d G).continuous⟩

def subtypeInclusion {Z : Type} [TopologicalSpace Z] (S : Set Z) : C(S,Z) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- Given an actual outgoing integral fill of the literal attaching chain at
time t, replace it by one on exact fixed-cut support, with *the same*
boundary after physical posting. Its posted chain factors through the
literal original complement of any strictly lower outgoing point of this cut.
No historical fill existence or equality with a selected old fill is assumed. -/
theorem outgoing_same_seam_cut_supported
    (t c : T) (θ : Circle) (hc : c.val < t.val)
    (a : (chains Circle).X 1) (b : (chains O).X 2)
    (hb : (chains O).d 2 1 b = (push (outgoingSeam x d G t)).f 1 a) :
    let q := ct01CurrentOutgoingPhysicalProduct x d G (θ,c)
    let i := subtypeInclusion (K t)
    let p := physicalCapMap x d G
    ∃ v : (chains (K t)).X 2,
      (chains (K t)).d 2 1 v = (push (outgoingAtCutCapSeam x d G t)).f 1 a ∧
      (chains Y).d 2 1 ((push (p.comp i)).f 2 v) =
        (push (p.comp (outgoingSeam x d G t))).f 1 a ∧
      ∃ w : (chains (↥(({q} : Set Y)ᶜ))).X 2,
        (push (subtypeInclusion (({q} : Set Y)ᶜ))).f 2 w = (push (p.comp i)).f 2 v := by
  dsimp only
  let r := outgoingCutClamp x d G t
  let k := outgoingAtCutCapSeam x d G t
  let f := outgoingSeam x d G t
  let i := subtypeInclusion (K t)
  let p := physicalCapMap x d G
  let q := ct01CurrentOutgoingPhysicalProduct x d G (θ,c)
  have rk : r.comp f = k := by
    apply ContinuousMap.ext
    intro s
    exact outgoingCutClamp_preserves_literal_seam x d G t s
  have ik : i.comp k = f := by
    apply ContinuousMap.ext
    intro s
    rfl
  let v := (push r).f 2 b
  have dv : (chains (K t)).d 2 1 v = (push k).f 1 a := by
    change (chains (K t)).d 2 1 ((push r).f 2 b) = _
    rw [boundary_push, hb]
    change (push r).f 1 ((push f).f 1 a) = _
    rw [←push_comp, rk]
  refine ⟨v,dv,?_,?_⟩
  · rw [boundary_push, dv, ←push_comp]
    have h : (p.comp i).comp k = p.comp f := by
      rw [ContinuousMap.comp_assoc, ik]
    rw [h]
  · have avoid (u : K t) : (p.comp i) u ∈ ({q} : Set Y)ᶜ :=
      (outgoingStrictLower_fullVsCutCap x d G θ c t hc).2.2.2 u
    let l : C(K t,↥(({q} : Set Y)ᶜ)) :=
      ⟨fun u => ⟨(p.comp i) u,avoid u⟩,(p.comp i).continuous.subtype_mk _⟩
    let j := subtypeInclusion (({q} : Set Y)ᶜ)
    have h : j.comp l = p.comp i := by
      apply ContinuousMap.ext
      intro u
      rfl
    refine ⟨(push l).f 2 v,?_⟩
    change (push j).f 2 ((push l).f 2 v) = _
    rw [←push_comp, h]

#print axioms outgoing_same_seam_cut_supported
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingSameSeamSupportedChain
