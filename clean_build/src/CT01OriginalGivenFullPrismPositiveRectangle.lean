import CT01OriginalThinClockThreeArcs
import CT01OriginalGivenAnnulusPositiveAngularEndpoint
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalGivenFullPrismPositiveRectangle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031050 GP031053 GP031055 GP031058
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01OriginalOutgoingPointedProduct CT01OriginalFullClockRestriction CT01OriginalClockPrismLocalization
open CT01OriginalIntegralClockRectangle CT01OriginalIntegralClockRectangleEdges CT01OriginalThinClockThreeArcs
open CT01OriginalGivenAnnulusPositiveAngularEndpoint CT01OriginalSourceIntegralAnnulusStrip
open CT01OriginalPositiveIntegralLoopClipping CT01ActualRetainedClockAngleSquare
attribute [local instance] quotientTopology
local notation "J" => unitInterval
local notation "Q" => J × J
local notation "B" => J × Circle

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

private theorem chain_factors_into {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set Y) (f : C(X,Y)) (h : ∀ u, f u ∈ A) (c : (chains X).X 2) :
    ∃ v : (chains (↥A)).X 2,
      (push (⟨Subtype.val,continuous_subtype_val⟩ : C(↥A,Y))).f 2 v = (push f).f 2 c := by
  let g : C(X,↥A) := ⟨fun u => ⟨f u,h u⟩,f.continuous.subtype_mk h⟩
  let j : C(↥A,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  exact ⟨(push g).f 2 c,(push_comp g j 2 c).symm⟩

private def f₀ := loopArc 0 quarter₁
private def f₁ := loopArc quarter₁ quarter₃
private def f₂ := loopArc quarter₃ 1

private def S := angularArcChain f₀ + angularArcChain f₁ + angularArcChain f₂
private def R (f : C(J,Circle)) := rectangleZ (rectangleMap f)

private theorem rectangle_sum_boundary :
    (chains B).d 2 1 (R f₀ + R f₁ + R f₂) =
      (push (prismEnd 1)).f 1 S - (push (prismEnd 0)).f 1 S := by
  change ((chains B).d 2 1).hom (R f₀ + R f₁ + R f₂) = _
  rw [map_add,map_add]
  change (chains B).d 2 1 (rectangleZ (rectangleMap f₀)) +
    (chains B).d 2 1 (rectangleZ (rectangleMap f₁)) +
    (chains B).d 2 1 (rectangleZ (rectangleMap f₂)) =
    ((push (prismEnd 1)).f 1).hom (angularArcChain f₀ + angularArcChain f₁ + angularArcChain f₂) -
    ((push (prismEnd 0)).f 1).hom (angularArcChain f₀ + angularArcChain f₁ + angularArcChain f₂)
  rw [rectangleZ_endpoint_formula,rectangleZ_endpoint_formula,rectangleZ_endpoint_formula,
    map_add,map_add,map_add,map_add]
  have h₀ : f₀ 1 = f₁ 0 := (loopArc_one 0 quarter₁).trans (loopArc_zero quarter₁ quarter₃).symm
  have h₁ : f₁ 1 = f₂ 0 := (loopArc_one quarter₁ quarter₃).trans (loopArc_zero quarter₃ 1).symm
  have h₂ : f₀ 0 = f₂ 1 :=
    (loopArc_zero 0 quarter₁).trans (native_positive_loop_closes.trans (loopArc_one quarter₃ 1).symm)
  rw [h₀,h₁,h₂]
  abel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "M" => PuncturedSource d.disk

/-- With the literal original full product supplier and its exact signed
boundary, the SAME arbitrary normalized z's original outgoing prism is
pointedly homologous to the actual positive retained B−A integral rectangle.
The historical source-only callsite supplies P on this exact product; this
theorem does not import or claim execution of that historical owner. -/
theorem original_given_full_prism_matches_positive_retained_rectangle
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val)
    (z : (chains M).X 2) (hz : SourceFundamentalCycle d.disk z)
    (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (a b : (chains Circle).X 1)
    (ha : (chains Circle).d 1 0 a = 0) (hb : (chains Circle).d 1 0 b = 0)
    (h : (chains M).d 2 1 z =
      (push (sourceAnnulusSlice d.disk 0)).f 1 a + (push (sourceAnnulusSlice d.disk 1)).f 1 b)
    (P : (chains B).X 2)
    (hP : (chains B).d 2 1 P = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b) :
    let q := (outwardBand x d G t η hη hlt) (bandMidClock,bandAnglePoint)
    let A : Set Y := ({q} : Set Y)ᶜ
    let j : C(↥A,Y) := ⟨Subtype.val,continuous_subtype_val⟩
    let F := (retainedMap x d G).comp (outgoingRetainedSquare x d G t η hη hlt)
    ∃ u : (chains Y).X 3, ∃ v : (chains (↥A)).X 2,
      (push (fullClockPost x d G t)).f 2 P - rectangleZ F =
        (chains Y).d 3 2 u + (push j).f 2 v := by
  dsimp only
  let H := outwardBand x d G t η hη hlt
  let q := H (bandMidClock,bandAnglePoint)
  let A : Set Y := ({q} : Set Y)ᶜ
  let j : C(↥A,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  let F := (retainedMap x d G).comp (outgoingRetainedSquare x d G t η hη hlt)
  obtain ⟨U,hU⟩ := given_source_outgoing_angular_chain_is_positive_class d.disk z hz p hp a b ha hb h
  obtain ⟨V,hV⟩ := native_positive_loop_three_arcs
  let W := U+V
  have hW : (chains Circle).d 2 1 W = b-S := by
    change ((chains Circle).d 2 1).hom (U+V) = _
    rw [map_add]
    change (chains Circle).d 2 1 U + (chains Circle).d 2 1 V = _
    rw [hU,hV]
    change b-originalPositiveCircleChain + (originalPositiveCircleChain-S) = b-S
    abel
  let E₀ := prismEnd 0
  let E₁ := prismEnd 1
  let thin := R f₀ + R f₁ + R f₂ + (push E₁).f 2 W - (push E₀).f 2 W
  have dThin : (chains B).d 2 1 thin = (push E₁).f 1 b - (push E₀).f 1 b := by
    change ((chains B).d 2 1).hom (_+_ - _) = _
    rw [map_sub,map_add]
    change (chains B).d 2 1 (R f₀+R f₁+R f₂) + (chains B).d 2 1 ((push E₁).f 2 W) -
      (chains B).d 2 1 ((push E₀).f 2 W) = _
    rw [rectangle_sum_boundary,bd_push,bd_push,hW]
    change _ + ((push E₁).f 1).hom (b-S) - ((push E₀).f 1).hom (b-S) = _
    rw [map_sub,map_sub]
    change (push E₁).f 1 S - (push E₀).f 1 S +
      ((push E₁).f 1 b - (push E₁).f 1 S) -
      ((push E₀).f 1 b - (push E₀).f 1 S) = _
    abel
  obtain ⟨u,v,hv⟩ := original_posted_full_prism_localizes x d G t η hη hlt b P thin hP dThin
  have inj := outwardBand_injective x d G t η hη hlt
  have hzero : (0:J) ≠ bandMidClock := by
    intro e
    have he := congrArg Subtype.val e
    change (0:ℝ) = 1/2 at he
    norm_num at he
  have hone : (1:J) ≠ bandMidClock := by
    intro e
    have he := congrArg Subtype.val e
    change (1:ℝ) = 1/2 at he
    norm_num at he
  have endAway (s : J) (hs : s ≠ bandMidClock) (θ : Circle) :
      (H.comp (prismEnd s)) θ ∈ A := by
    intro e
    exact hs (congrArg Prod.fst (inj e))
  obtain ⟨v₀,hv₀⟩ := chain_factors_into A (H.comp E₀) (endAway 0 hzero) W
  obtain ⟨v₁,hv₁⟩ := chain_factors_into A (H.comp E₁) (endAway 1 hone) W
  have rectAway (f : C(J,Circle)) (hf : ∀ s, f s ≠ bandAnglePoint) (r : Q) :
      (H.comp (rectangleMap f)) r ∈ A := by
    intro e
    exact hf r.2 (congrArg Prod.snd (inj e))
  obtain ⟨vL,hvL⟩ := chain_factors_into A (H.comp (rectangleMap f₀))
    (rectAway f₀ native_left_arc_avoids) (rectangleZ (ContinuousMap.id Q))
  obtain ⟨vR,hvR⟩ := chain_factors_into A (H.comp (rectangleMap f₂))
    (rectAway f₂ native_right_arc_avoids) (rectangleZ (ContinuousMap.id Q))
  change (push j).f 2 vL = _ at hvL
  change (push j).f 2 vR = _ at hvR
  change (push j).f 2 v₀ = _ at hv₀
  change (push j).f 2 v₁ = _ at hv₁
  rw [rectangleZ_push,ContinuousMap.comp_id,←rectangleZ_push] at hvL hvR
  rw [push_comp] at hv₀ hv₁
  have hmiddle : H.comp (rectangleMap f₁) = F := by
    have e : rectangleMap f₁ = outwardAngularArc := by
      change rectangleMap (loopArc quarter₁ quarter₃) = _
      rw [native_middle_arc_exact_physical_angle]
      rfl
    rw [e]
    exact outwardAngularArc_post x d G t η hη hlt
  have thinEq : (push H).f 2 thin =
      rectangleZ F + (push j).f 2 vL + (push j).f 2 vR +
        (push j).f 2 v₁ - (push j).f 2 v₀ := by
    change ((push H).f 2).hom (R f₀+R f₁+R f₂+(push E₁).f 2 W-(push E₀).f 2 W) = _
    rw [map_sub,map_add,map_add,map_add]
    change (push H).f 2 (R f₀)+(push H).f 2 (rectangleZ (rectangleMap f₁))+
      (push H).f 2 (R f₂)+(push H).f 2 ((push E₁).f 2 W)-
      (push H).f 2 ((push E₀).f 2 W) = _
    rw [rectangleZ_push _ H,hmiddle]
    change (push H).f 2 (rectangleZ (rectangleMap f₀)) + rectangleZ F +
      (push H).f 2 (rectangleZ (rectangleMap f₂)) + _ - _ = _
    rw [←hvL,←hvR,←hv₁,←hv₀]
    abel
  refine ⟨u,v+vL+vR+v₁-v₀,?_⟩
  change (push (fullClockPost x d G t)).f 2 P - rectangleZ F =
    (chains Y).d 3 2 u + ((push j).f 2).hom (v+vL+vR+v₁-v₀)
  rw [map_sub,map_add,map_add,map_add]
  change (push (fullClockPost x d G t)).f 2 P - rectangleZ F =
    (chains Y).d 3 2 u + ((push j).f 2 v+(push j).f 2 vL+(push j).f 2 vR+
      (push j).f 2 v₁-(push j).f 2 v₀)
  change (push (fullClockPost x d G t)).f 2 P - (push H).f 2 thin =
    (chains Y).d 3 2 u + (push j).f 2 v at hv
  rw [thinEq] at hv
  calc
    _ = ((push (fullClockPost x d G t)).f 2 P -
        (rectangleZ F + (push j).f 2 vL + (push j).f 2 vR +
          (push j).f 2 v₁ - (push j).f 2 v₀)) +
        (push j).f 2 vL + (push j).f 2 vR + (push j).f 2 v₁ - (push j).f 2 v₀ := by abel
    _ = _ := by rw [hv]; abel

#print axioms original_given_full_prism_matches_positive_retained_rectangle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalGivenFullPrismPositiveRectangle
