import CT01OutgoingSelectedChainComparison
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingSelectedCutProjection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingFixedClockCapAvoidance CT01OutgoingCutClamp CT01OutgoingCutHomotopy
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
open CT01CurrentOutgoingPhysicalProductCollar CT01OutgoingSelectedChainComparison

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "O" => outgoingParameterOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "K" => outgoingAtCutCapDomain x d G

private theorem projection_kills_posted {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (S : Set B) (f : C(A,B)) (hf : ∀ a, f a ∈ S) (v : (chains A).X 2) :
    ((cokernel.π (push (subtypeInclusion S))).f 2).hom ((push f).f 2 v) = 0 := by
  let g : C(A,↥S) := ⟨fun a => ⟨f a,hf a⟩,f.continuous.subtype_mk _⟩
  let j := subtypeInclusion S
  have eq : j.comp g = f := by apply ContinuousMap.ext; intro a; rfl
  have e : push f = push g ≫ push j := by
    rw [←eq]
    exact integralFunctor.map_comp (TopCat.ofHom g) (TopCat.ofHom j)
  have r := ConcreteCategory.congr_hom (congrArg (fun k => k.f 2) e) v
  change (push f).f 2 v = (push j).f 2 ((push g).f 2 v) at r
  rw [r]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => k.f 2) (cokernel.condition (push j))) ((push g).f 2 v)

/-- The *same explicit* replacement from the supplied absolute cycle has both
its unchanged absolute class (witnessed by an integral 3-boundary) and its
exact retained-only chain in the original pointed quotient. -/
theorem selected_cycle_exact_cut_projection
    (t c : T) (θ : Circle) (hc : c.val < t.val)
    (a : (chains Circle).X 1) (b : (chains O).X 2)
    (z : (chains R).X 2) (i : (chains physicalIncomingDisk).X 2)
    (hb : (chains O).d 2 1 b = (push (outgoingSeam x d G t)).f 1 a)
    (hcycle : (chains Y).d 2 1 ((push (retainedMap x d G)).f 2 z +
      (push (incomingMap x d G)).f 2 i - (push (physicalCapMap x d G)).f 2 b) = 0) :
    let q := ct01CurrentOutgoingPhysicalProduct x d G (θ,c)
    let S : Set Y := ({q} : Set Y)ᶜ
    let P := cokernel.π (push (subtypeInclusion S))
    let j := subtypeInclusion (K t)
    let r := outgoingCutClamp x d G t
    let p := physicalCapMap x d G
    let zr := (push (retainedMap x d G)).f 2 z
    let X := zr + (push (incomingMap x d G)).f 2 i
    let Z₀ := X - (push p).f 2 b
    let Z₁ := X - (push (p.comp j)).f 2 ((push r).f 2 b)
    (chains Y).d 2 1 Z₁ = 0 ∧
    ((P.f 2).hom Z₁ = (P.f 2).hom zr) ∧
    ∃ w : (chains Y).X 3, (chains Y).d 3 2 w = Z₁ - Z₀ := by
  dsimp only
  let q := ct01CurrentOutgoingPhysicalProduct x d G (θ,c)
  let S : Set Y := ({q} : Set Y)ᶜ
  let P := cokernel.π (push (subtypeInclusion S))
  let j := subtypeInclusion (K t)
  let r := outgoingCutClamp x d G t
  let p := physicalCapMap x d G
  let zr := (push (retainedMap x d G)).f 2 z
  let X := zr + (push (incomingMap x d G)).f 2 i
  let Z₀ := X - (push p).f 2 b
  let Z₁ := X - (push (p.comp j)).f 2 ((push r).f 2 b)
  obtain ⟨w,hw⟩ := selected_signed_chain_change_is_boundary x d G t a b z i hb
  have hw' : (chains Y).d 3 2 w = Z₁ - Z₀ := hw
  refine ⟨?_,?_,w,hw'⟩
  · have hD := ConcreteCategory.congr_hom ((chains Y).d_comp_d 3 2 1) w
    change (chains Y).d 2 1 ((chains Y).d 3 2 w) = 0 at hD
    rw [hw'] at hD
    change ((chains Y).d 2 1).hom (Z₁-Z₀) = 0 at hD
    rw [map_sub] at hD
    change (chains Y).d 2 1 Z₁ - (chains Y).d 2 1 Z₀ = 0 at hD
    have hzero : (chains Y).d 2 1 Z₀ = 0 := hcycle
    simpa only [hzero,sub_zero] using hD
  · have hi := projection_kills_posted S (incomingMap x d G)
      (fun u => (outgoingStrictLower_fullVsCutCap x d G θ c t hc).2.2.1 u) i
    have ho := projection_kills_posted S (p.comp j)
      (fun u => (outgoingStrictLower_fullVsCutCap x d G θ c t hc).2.2.2 u) ((push r).f 2 b)
    change (P.f 2).hom (zr + (push (incomingMap x d G)).f 2 i -
      (push (p.comp j)).f 2 ((push r).f 2 b)) = (P.f 2).hom zr
    rw [map_sub,map_add,hi,ho,add_zero,sub_zero]

#print axioms selected_cycle_exact_cut_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingSelectedCutProjection
