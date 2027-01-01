import CT01OriginalIntegralPlaneBoundary
import CT01OriginalIntegralAngularChain
import CT01OriginalPositiveIntegralLoopClipping

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalGivenAnnulusPositiveAngularEndpoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open CT01OutgoingSameSeamSupportedChain CT01OriginalSourceIntegralAnnulusStrip
open CT01OriginalCanonicalAnnulusLiteralPositiveEndpoint
open CT01OriginalIntegralPlaneNormalization CT01OriginalIntegralPlaneBoundary
open CT01OriginalSourceIntegralAnnulusDirections CT01OriginalIntegralAngularChain
open CT01OriginalPositiveIntegralLoopClipping

variable {K : Representative}
local notation "M" d => PuncturedSource d
local notation "A" => ({(0:E2)} : Set E2)ᶜ
local notation "B" => ↥A

private theorem push_comp {L N P : Type} [TopologicalSpace L] [TopologicalSpace N] [TopologicalSpace P]
    (f : C(L,N)) (g : C(N,P)) (n : ℕ) (v : (chains L).X n) :
    (push (g.comp f)).f n v = (push g).f n ((push f).f n v) :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))) v

/-- For the arbitrary given *original* z and its exact literal angular split,
the actual outgoing integral angular chain agrees with the native positive
loop modulo a literal 2-boundary. No canonical replacement of z. -/
theorem given_source_outgoing_angular_chain_is_positive_class
    (d : ImmersedDisk K) (z : (chains (M d)).X 2) (hz : SourceFundamentalCycle d z)
    (p : M d) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (a b : (chains Circle).X 1)
    (ha : (chains Circle).d 1 0 a = 0) (hb : (chains Circle).d 1 0 b = 0)
    (h : (chains (M d)).d 2 1 z =
      (push (sourceAnnulusSlice d 0)).f 1 a + (push (sourceAnnulusSlice d 1)).f 1 b) :
    ∃ W : (chains Circle).X 2, (chains Circle).d 2 1 W = b-originalPositiveCircleChain := by
  let j : C(B,E2) := singularSubspaceInclusion A
  let m := originalPlaneAt d p
  let z₀ := originalSourceAnnulusTwoChain d
  let c := originalPositiveCircleChain
  let E₀ : C(Circle,B) := actualTranslatedAnnulusEnd d p 0 (originalInnerTranslatedNonzero d p hp)
  let E₁ : C(Circle,B) := actualTranslatedAnnulusEnd d p 1 (originalOuterTranslatedNonzero d p hp)
  let D : C(B,Circle) := sourcePlaneDirection
  let innerPush := push (actualInnerAngularAt d p hp)
  let O := push (actualOuterAngularAt d p hp)
  have hj₀ : j.comp E₀ = m.comp (sourceAnnulusSlice d 0) := rfl
  have hj₁ : j.comp E₁ = m.comp (sourceAnnulusSlice d 1) := rfl
  have J₀ (v : (chains Circle).X 1) :
      (push j).f 1 ((push E₀).f 1 v) = (push m).f 1 ((push (sourceAnnulusSlice d 0)).f 1 v) := by
    rw [←push_comp,hj₀,push_comp]
  have J₁ (v : (chains Circle).X 1) :
      (push j).f 1 ((push E₁).f 1 v) = (push m).f 1 ((push (sourceAnnulusSlice d 1)).f 1 v) := by
    rw [←push_comp,hj₁,push_comp]
  have Dj₀ (v : (chains Circle).X 1) :
      (push D).f 1 ((push E₀).f 1 v) = innerPush.f 1 v := by
    rw [←push_comp]; rfl
  have Dj₁ (v : (chains Circle).X 1) :
      (push D).f 1 ((push E₁).f 1 v) = O.f 1 v := by
    rw [←push_comp]; rfl
  obtain ⟨v,hv⟩ := original_source_translated_boundary_agrees_canonical d z hz p hp
  change (push m).f 1 ((chains (M d)).d 2 1 z) -
    (push m).f 1 ((chains (M d)).d 2 1 z₀) = (push j).f 1 ((chains B).d 2 1 v) at hv
  rw [h] at hv
  change (push m).f 1 ((push (sourceAnnulusSlice d 0)).f 1 a + (push (sourceAnnulusSlice d 1)).f 1 b) -
    (push m).f 1 ((chains (M d)).d 2 1 (originalSourceAnnulusTwoChain d)) = _ at hv
  rw [canonical_original_integral_annulus_boundary] at hv
  have j_inj : Function.Injective ((push j).f 1).hom := by
    let f := (integralRelativeChainSequence A).f
    let _ : Mono f := (integralRelativeChainSequence_shortExact A).mono_f
    exact (ModuleCat.mono_iff_injective (f.f 1)).mp (by infer_instance)
  have H : ((chains B).d 2 1 v) =
      ((push E₀).f 1 a + (push E₁).f 1 b) - ((push E₀).f 1 (-c) + (push E₁).f 1 c) := by
    apply j_inj
    change (push j).f 1 ((chains B).d 2 1 v) =
      ((push j).f 1).hom (((push E₀).f 1 a + (push E₁).f 1 b) -
        ((push E₀).f 1 (-c) + (push E₁).f 1 c))
    rw [map_sub,map_add,map_add]
    change _ = ((push j).f 1 ((push E₀).f 1 a) + (push j).f 1 ((push E₁).f 1 b)) -
      ((push j).f 1 ((push E₀).f 1 (-c)) + (push j).f 1 ((push E₁).f 1 c))
    rw [J₀,J₁,J₀,J₁]
    change ((push m).f 1).hom _ - ((push m).f 1).hom _ = _ at hv
    rw [map_add,map_add] at hv
    exact hv.symm
  have Dv := ConcreteCategory.congr_hom ((push D).comm 2 1) v
  change (chains Circle).d 2 1 ((push D).f 2 v) = (push D).f 1 ((chains B).d 2 1 v) at Dv
  rw [H] at Dv
  change _ = ((push D).f 1).hom _ at Dv
  rw [map_sub,map_add,map_add] at Dv
  change _ = ((push D).f 1 ((push E₀).f 1 a) + (push D).f 1 ((push E₁).f 1 b)) -
      ((push D).f 1 ((push E₀).f 1 (-c)) + (push D).f 1 ((push E₁).f 1 c)) at Dv
  rw [Dj₀,Dj₁,Dj₀,Dj₁] at Dv
  have hpc : (chains Circle).d 1 0 c = 0 := originalPositiveCircleChain_cycle
  have hnc : (chains Circle).d 1 0 (-c) = 0 := by
    change ((chains Circle).d 1 0).hom (-c) = 0
    rw [map_neg,hpc,neg_zero]
  obtain ⟨Ua,hUa⟩ := original_inner_radial_integral_boundary d p hp a ha
  obtain ⟨Ub,hUb⟩ := original_outer_radial_keeps_integral_endpoint d p hp b hb
  obtain ⟨Up,hUp⟩ := original_outer_radial_keeps_integral_endpoint d p hp c hpc
  obtain ⟨Un,hUn⟩ := original_inner_radial_integral_boundary d p hp (-c) hnc
  refine ⟨(push D).f 2 v + Ub - Ua - Up + Un,?_⟩
  change ((chains Circle).d 2 1).hom ((push D).f 2 v + Ub - Ua - Up + Un) = _
  rw [map_add,map_sub,map_sub,map_add]
  change (chains Circle).d 2 1 ((push D).f 2 v) + (chains Circle).d 2 1 Ub -
    (chains Circle).d 2 1 Ua - (chains Circle).d 2 1 Up + (chains Circle).d 2 1 Un = _
  rw [Dv,hUb,hUa,hUp,hUn]
  change (innerPush.f 1 a + O.f 1 b) - (innerPush.f 1 (-c) + O.f 1 c) + (b-O.f 1 b) -
    innerPush.f 1 a - (c-O.f 1 c) + innerPush.f 1 (-c) = b-c
  abel

/-- The actual given b from any exact angular split of the original normalized
z matches the actual retained-square positive angular chain in the pointed
integral quotient at exp(iπ), with an explicit ∂u plus puncture error. -/
theorem given_source_outgoing_angular_chain_clips_positive
    (d : ImmersedDisk K) (z : (chains (M d)).X 2) (hz : SourceFundamentalCycle d z)
    (p : M d) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (a b : (chains Circle).X 1)
    (ha : (chains Circle).d 1 0 a = 0) (hb : (chains Circle).d 1 0 b = 0)
    (h : (chains (M d)).d 2 1 z =
      (push (sourceAnnulusSlice d 0)).f 1 a + (push (sourceAnnulusSlice d 1)).f 1 b) :
    ∃ u : (chains Circle).X 2, ∃ v : (chains (↥integralAngularComplement)).X 1,
      b - originalIntegralPositiveMiddleArc =
      (chains Circle).d 2 1 u +
      (push (singularSubspaceInclusion integralAngularComplement)).f 1 v := by
  obtain ⟨U,hU⟩ := given_source_outgoing_angular_chain_is_positive_class d z hz p hp a b ha hb h
  obtain ⟨V,v,hV⟩ := original_positive_integral_loop_clips_to_middle
  refine ⟨U+V,v,?_⟩
  change _ = ((chains Circle).d 2 1).hom (U+V) + _
  rw [map_add]
  change _ = (chains Circle).d 2 1 U + (chains Circle).d 2 1 V + _
  rw [hU,add_assoc,← hV]
  abel

#print axioms given_source_outgoing_angular_chain_is_positive_class
#print axioms given_source_outgoing_angular_chain_clips_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalGivenAnnulusPositiveAngularEndpoint
