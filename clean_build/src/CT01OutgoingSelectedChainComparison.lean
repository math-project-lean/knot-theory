import CT01OutgoingCutSignedClosure
import CT01OutgoingCutHomotopy
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingSelectedChainComparison
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingFixedClockCapAvoidance CT01OutgoingCutClamp CT01OutgoingCutHomotopy
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology

private theorem push_comp {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] (f : C(A,B)) (g : C(B,Z)) (n : ℕ) (v : (chains A).X n) :
    (push (g.comp f)).f n v = (push g).f n ((push f).f n v) :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))) v

private theorem bd_push {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (n : ℕ) (v : (chains A).X (n+1)) :
    (chains B).d (n+1) n ((push f).f (n+1) v) =
      (push f).f n ((chains A).d (n+1) n v) :=
  ConcreteCategory.congr_hom ((push f).comm (n+1) n) v

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "O" => outgoingParameterOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "K" => outgoingAtCutCapDomain x d G

/-- For the originally supplied integral fill b and original signed chain,
the literal cut replacement differs by an explicit integral boundary in
the same original Sigma. In particular there is no change of absolute
class if the originally supplied signed chain was a cycle. -/
theorem selected_signed_chain_change_is_boundary
    (t : T) (a : (chains Circle).X 1) (b : (chains O).X 2)
    (z : (chains R).X 2) (i : (chains physicalIncomingDisk).X 2)
    (hb : (chains O).d 2 1 b = (push (outgoingSeam x d G t)).f 1 a) :
    let r := outgoingCutClamp x d G t
    let j := subtypeInclusion (K t)
    let p := physicalCapMap x d G
    let X := (push (retainedMap x d G)).f 2 z + (push (incomingMap x d G)).f 2 i
    let Z₀ := X - (push p).f 2 b
    let Z₁ := X - (push (p.comp j)).f 2 ((push r).f 2 b)
    ∃ w : (chains Y).X 3, (chains Y).d 3 2 w = Z₁ - Z₀ := by
  dsimp only
  let r := outgoingCutClamp x d G t
  let j := subtypeInclusion (K t)
  let p := physicalCapMap x d G
  let k := outgoingAtCutCapSeam x d G t
  let f := outgoingSeam x d G t
  have rj : r.comp j = ContinuousMap.id (K t) := by
    apply ContinuousMap.ext
    exact outgoingCutClamp_fixed x d G t
  have jf : (j.comp r).comp f = f := by
    apply ContinuousMap.ext
    intro θ
    exact congrArg Subtype.val (outgoingCutClamp_preserves_literal_seam x d G t θ)
  let E := push (j.comp r)
  let w := b - E.f 2 b
  have dw : (chains O).d 2 1 w = 0 := by
    change ((chains O).d 2 1).hom (b - E.f 2 b) = 0
    rw [map_sub]
    change (chains O).d 2 1 b - (chains O).d 2 1 (E.f 2 b) = 0
    rw [bd_push, hb]
    change (push f).f 1 a - (push (j.comp r)).f 1 ((push f).f 1 a) = 0
    rw [←push_comp, jf, sub_self]
  have ee : E.f 2 (E.f 2 b) = E.f 2 b := by
    have eq : (j.comp r).comp (j.comp r) = j.comp r := by
      apply ContinuousMap.ext
      intro u
      exact congrArg (fun a : K t => a.val) (outgoingCutClamp_fixed x d G t (r u))
    change (push (j.comp r)).f 2 ((push (j.comp r)).f 2 b) = _
    rw [←push_comp, eq]
  have ew : E.f 2 w = 0 := by
    change (E.f 2).hom (b-E.f 2 b) = 0
    rw [map_sub]
    change E.f 2 b - E.f 2 (E.f 2 b) = 0
    rw [ee,sub_self]
  let H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.id O)) (TopCat.ofHom (j.comp r)) :=
    { toContinuousMap := outgoingCutHomotopy x d G t
      map_zero_left := outgoingCutHomotopy_zero x d G t
      map_one_left := outgoingCutHomotopy_one x d G t }
  let L := H.singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  have h := L.comm 2
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] at h
  have hh := ConcreteCategory.congr_hom h w
  change (push (ContinuousMap.id O)).f 2 w =
      (L.hom 1 2) ((chains O).d 2 1 w) +
        (chains O).d 3 2 ((L.hom 2 3) w) + E.f 2 w at hh
  have hi : push (ContinuousMap.id O) = 𝟙 (chains O) := integralFunctor.map_id _
  rw [hi,dw,ew] at hh
  have dh : (chains O).d 3 2 ((L.hom 2 3) w) = w := by
    simpa using hh.symm
  refine ⟨(push p).f 3 ((L.hom 2 3) w),?_⟩
  rw [bd_push,dh]
  change (push p).f 2 (b - E.f 2 b) = _
  rw [map_sub]
  change (push p).f 2 b - (push p).f 2 (E.f 2 b) = _
  have po : (push p).f 2 (E.f 2 b) = (push (p.comp j)).f 2 ((push r).f 2 b) := by
    change (push p).f 2 ((push (j.comp r)).f 2 b) = _
    rw [←push_comp, ←push_comp, ContinuousMap.comp_assoc]
  rw [po]
  abel

#print axioms selected_signed_chain_change_is_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingSelectedChainComparison
