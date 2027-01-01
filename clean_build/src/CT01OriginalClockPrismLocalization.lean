import CT01OriginalFullClockPuncture
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory AlgebraicTopology Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalClockPrismLocalization
open CT01OutgoingSameSeamSupportedChain CT01OriginalFullClockRestriction
local notation "J" => unitInterval
local notation "B" => J × Circle

def earlyClock (a : J) : Set B := {p | p.1.val ≤ a.val}

def earlyIncl (a : J) : C(↥(earlyClock a), B) := ⟨Subtype.val,continuous_subtype_val⟩

def prismEnd (u : J) : C(Circle,B) := ⟨fun θ => (u,θ),continuous_const.prodMk continuous_id⟩

def earlyClamp (a : J) : C(B,↥(earlyClock a)) := by
  let F : C(B,B) :=
    ⟨fun p => (⟨min p.1.val a.val,le_min p.1.property.1 a.property.1,
      (min_le_left _ _).trans p.1.property.2⟩,p.2),
      (((continuous_subtype_val.comp continuous_fst).min continuous_const).subtype_mk _).prodMk continuous_snd⟩
  have hF (p : B) : F p ∈ earlyClock a := by
    change min p.1.val a.val ≤ a.val
    exact min_le_right _ _
  exact ⟨fun p => ⟨F p,hF p⟩,F.continuous.subtype_mk hF⟩

private theorem early_fixed (a : J) (p : ↥(earlyClock a)) :
    earlyClamp a p.val = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change min p.val.1.val a.val = p.val.1.val
    exact min_eq_left p.property
  · rfl

private def mixedClock (a : J) (q : J × J) : J :=
  ⟨(1-q.1.val)*q.2.val + q.1.val*min q.2.val a.val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr q.1.property.2) q.2.property.1)
      (mul_nonneg q.1.property.1 (le_min q.2.property.1 a.property.1)),
    by
      have h₁ := mul_le_mul_of_nonneg_left q.2.property.2 (sub_nonneg.mpr q.1.property.2)
      have h₂ := mul_le_mul_of_nonneg_left ((min_le_left q.2.val a.val).trans q.2.property.2) q.1.property.1
      linarith⟩

private theorem mixedClock_continuous (a : J) : Continuous (mixedClock a) := by
  have h₁ : Continuous fun p : J × J => p.1.val := continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous fun p : J × J => p.2.val := continuous_subtype_val.comp continuous_snd
  exact (((continuous_const.sub h₁).mul h₂).add (h₁.mul (h₂.min continuous_const))).subtype_mk _

private def earlyClockHomotopy (a : J) : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.id B))
    (TopCat.ofHom ((earlyIncl a).comp (earlyClamp a))) :=
  { toContinuousMap := ⟨fun p => (mixedClock a (p.1,p.2.1),p.2.2),
      ((mixedClock_continuous a).comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩
    map_zero_left := fun p => by
      apply Prod.ext
      · apply Subtype.ext
        change (1-(0:ℝ))*p.1.val + 0*min p.1.val a.val = p.1.val
        ring
      · rfl
    map_one_left := fun p => by
      apply Prod.ext
      · apply Subtype.ext
        change (1-(1:ℝ))*p.1.val + 1*min p.1.val a.val = min p.1.val a.val
        ring
      · rfl }

private theorem push_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (n : ℕ) (v : (chains X).X n) :
    (push (g.comp f)).f n v = (push g).f n ((push f).f n v) :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))) v

private theorem bd_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (n : ℕ) (v : (chains X).X (n+1)) :
    (chains Y).d (n+1) n ((push f).f (n+1) v) =
      (push f).f n ((chains X).d (n+1) n v) :=
  ConcreteCategory.congr_hom ((push f).comm (n+1) n) v

private theorem early_prismEnd_fixed (a u : J) (hu : u.val ≤ a.val) :
    ((earlyIncl a).comp (earlyClamp a)).comp (prismEnd u) = prismEnd u := by
  apply ContinuousMap.ext
  intro θ
  let p : ↥(earlyClock a) := ⟨(u,θ),hu⟩
  exact congrArg Subtype.val (early_fixed a p)

private theorem thin_endpoint (a : J) :
    (embedThinClock a).comp (prismEnd 0) = prismEnd a ∧
      (embedThinClock a).comp (prismEnd 1) = prismEnd 1 := by
  constructor
  · apply ContinuousMap.ext
    intro θ
    apply Prod.ext
    · apply Subtype.ext
      change a.val+(1-a.val)*0 = a.val
      ring
    · rfl
  · apply ContinuousMap.ext
    intro θ
    apply Prod.ext
    · apply Subtype.ext
      change a.val+(1-a.val)*1 = 1
      ring
    · rfl

/-- Independent of the prism implementation: the given original full-clock
product chain and any signed thin-clock chain on the SAME angular b differ
by an integral 3-boundary plus an error factoring through the lower clock.
Both chain boundary identities use the same literal two angular endpoint maps. -/
theorem original_full_prism_localizes_to_thin
    (a : J) (b : (chains Circle).X 1) (P T : (chains B).X 2)
    (hP : (chains B).d 2 1 P = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b)
    (hT : (chains B).d 2 1 T = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b) :
    ∃ u : (chains B).X 3, ∃ v : (chains (↥(earlyClock a))).X 2,
      P - (push (embedThinClock a)).f 2 T =
        (chains B).d 3 2 u + (push (earlyIncl a)).f 2 v := by
  let e := (earlyIncl a).comp (earlyClamp a)
  let E := push e
  let w := P - (push (embedThinClock a)).f 2 T
  have dw : (chains B).d 2 1 w =
      (push (prismEnd a)).f 1 b - (push (prismEnd 0)).f 1 b := by
    change ((chains B).d 2 1).hom (P - (push (embedThinClock a)).f 2 T) = _
    rw [map_sub]
    change (chains B).d 2 1 P - (chains B).d 2 1 ((push (embedThinClock a)).f 2 T) = _
    rw [hP,bd_push,hT]
    change _ - ((push (embedThinClock a)).f 1).hom _ = _
    rw [map_sub]
    change _ - ((push (embedThinClock a)).f 1 ((push (prismEnd 1)).f 1 b) -
      (push (embedThinClock a)).f 1 ((push (prismEnd 0)).f 1 b)) = _
    rw [←push_comp,←push_comp,(thin_endpoint a).1,(thin_endpoint a).2]
    abel
  let g := w - E.f 2 w
  have dg : (chains B).d 2 1 g = 0 := by
    change ((chains B).d 2 1).hom (w - E.f 2 w) = 0
    rw [map_sub]
    change (chains B).d 2 1 w - (chains B).d 2 1 ((push e).f 2 w) = 0
    rw [bd_push,dw]
    change _ - ((push e).f 1).hom _ = 0
    rw [map_sub]
    change _ - ((push e).f 1 ((push (prismEnd a)).f 1 b) -
      (push e).f 1 ((push (prismEnd 0)).f 1 b)) = 0
    rw [←push_comp,←push_comp,early_prismEnd_fixed a a le_rfl,
      early_prismEnd_fixed a 0 a.property.1,sub_self]
  have he : e.comp e = e := by
    apply ContinuousMap.ext
    intro p
    exact congrArg Subtype.val (early_fixed a (earlyClamp a p))
  have eg : E.f 2 g = 0 := by
    change (E.f 2).hom (w - E.f 2 w) = 0
    rw [map_sub]
    change (push e).f 2 w - (push e).f 2 ((push e).f 2 w) = 0
    rw [←push_comp,he,sub_self]
  let L := (earlyClockHomotopy a).singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  have h := L.comm 2
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] at h
  have hh := ConcreteCategory.congr_hom h g
  change (push (ContinuousMap.id B)).f 2 g = (L.hom 1 2) ((chains B).d 2 1 g) +
      (chains B).d 3 2 ((L.hom 2 3) g) + E.f 2 g at hh
  have hi : push (ContinuousMap.id B) = 𝟙 (chains B) := integralFunctor.map_id _
  rw [hi,dg,eg] at hh
  have dL : (chains B).d 3 2 ((L.hom 2 3) g) = g := by simpa using hh.symm
  refine ⟨(L.hom 2 3) g,(push (earlyClamp a)).f 2 w,?_⟩
  rw [dL,←push_comp]
  change w = (w-E.f 2 w)+E.f 2 w
  abel

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031050 GP031053 GP031055 GP031058
open CT01OriginalOutgoingPointedProduct CT01OriginalFullClockPuncture
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T0" => capAttachmentTimeOpen x d
local notation "Y0" => OriginalSigma x d G

/-- On the actual original posted carrier, the full clock product supplier
and the thin physical band represent the same pointed integral chain class.
All of the lower error factors into the literal complement of the posted q. -/
theorem original_posted_full_prism_localizes
    (t : T0) (η : ℝ) (hη : 0 < η) (hlt : η<t.val)
    (b : (chains Circle).X 1) (P T : (chains B).X 2)
    (hP : (chains B).d 2 1 P = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b)
    (hT : (chains B).d 2 1 T = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b) :
    let Q := (outwardBand x d G t η hη hlt) (bandMidClock,bandAnglePoint)
    let A : Set Y0 := ({Q} : Set Y0)ᶜ
    let j : C(↥A,Y0) := ⟨Subtype.val,continuous_subtype_val⟩
    ∃ u : (chains Y0).X 3, ∃ v : (chains (↥A)).X 2,
      (push (fullClockPost x d G t)).f 2 P - (push (outwardBand x d G t η hη hlt)).f 2 T =
        (chains Y0).d 3 2 u + (push j).f 2 v := by
  dsimp only
  let a := fullClockCut x d t η hη hlt
  let f := fullClockPost x d G t
  let Q := (outwardBand x d G t η hη hlt) (bandMidClock,bandAnglePoint)
  let A : Set Y0 := ({Q} : Set Y0)ᶜ
  let j : C(↥A,Y0) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨u,v,h⟩ := original_full_prism_localizes_to_thin a b P T hP hT
  have away (p : ↥(earlyClock a)) : f p.val ∈ A :=
    original_full_lower_clock_misses_posted_midpoint x d G t η hη hlt p.val p.property
  let g : C(↥(earlyClock a),↥A) :=
    ⟨fun p => ⟨f p.val,away p⟩,(f.continuous.comp continuous_subtype_val).subtype_mk away⟩
  have je : j.comp g = f.comp (earlyIncl a) := rfl
  refine ⟨(push f).f 3 u,(push g).f 2 v,?_⟩
  have H := congrArg ((push f).f 2).hom h
  rw [map_sub,map_add] at H
  change (push f).f 2 P - (push f).f 2 ((push (embedThinClock a)).f 2 T) =
    (push f).f 2 ((chains B).d 3 2 u) + (push f).f 2 ((push (earlyIncl a)).f 2 v) at H
  rw [←push_comp,fullClockPost_restricts_exact_thin,←bd_push,←push_comp,←je,push_comp] at H
  exact H

#print axioms original_full_prism_localizes_to_thin
#print axioms original_posted_full_prism_localizes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalClockPrismLocalization
