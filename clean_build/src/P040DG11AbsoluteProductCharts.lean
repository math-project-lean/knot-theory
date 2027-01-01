import P040DG11CenteredProductClass
import P040DG11AbsoluteShuffle

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap PD04 PD05 TE03.PureAW

theorem absoluteShuffleClass22_positive_at (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : ((awQChains X).d 2 1).hom c = 0) (hd : ((awQChains Y).d 2 1).hom d = 0)
    (e : OpenPartialHomeomorph X (V 2)) (p : X) (hp : p ∈ e.source)
    (f : OpenPartialHomeomorph Y (V 2)) (q : Y) (hq : q ∈ f.source)
    (positiveL : (PD06.absoluteRestriction X 2 {p}).hom (absoluteCycleClass X 1 c hc) =
      chartPointClass 2 e p hp literalPlaneTwo)
    (positiveR : (PD06.absoluteRestriction Y 2 {q}).hom (absoluteCycleClass Y 1 d hd) =
      chartPointClass 2 f q hq literalPlaneTwo) :
    (PD06.absoluteRestriction (X × Y) 4 {(p,q)}).hom (absoluteShuffleClass22 X Y c d hc hd) =
      chartPointClass 4 (localSurfaceProductChart e f) (p,q)
        (localSurfaceProductChart_mem e p hp f q hq) literalFourClass := by
  have hl := (absoluteCycleClass_restrict X {p} 1 c hc).symm.trans positiveL
  have hr := (absoluteCycleClass_restrict Y {q} 1 d hd).symm.trans positiveR
  refine (absoluteCycleClass_restrict (actualProduct X Y) {(p,q)} 3
    (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)) (shuffle_absolute_cycle22 X Y c d hc hd)).trans ?_
  exact pointShuffle_positive22_at e p hp f q hq c d
    (absolute_cycle_relative X ({p}ᶜ) 1 c hc) (absolute_cycle_relative Y ({q}ᶜ) 1 d hd) hl hr

theorem absoluteShuffleClass22_positive_centered (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : ((awQChains X).d 2 1).hom c = 0) (hd : ((awQChains Y).d 2 1).hom d = 0)
    (e : OpenPartialHomeomorph X (V 2)) (p : X) (hp : p ∈ e.source)
    (f : OpenPartialHomeomorph Y (V 2)) (q : Y) (hq : q ∈ f.source)
    (positiveL : (PD06.absoluteRestriction X 2 {p}).hom (absoluteCycleClass X 1 c hc) =
      chartPointClass 2 e p hp literalPlaneTwo)
    (positiveR : (PD06.absoluteRestriction Y 2 {q}).hom (absoluteCycleClass Y 1 d hd) =
      chartPointClass 2 f q hq literalPlaneTwo) :
    (PD06.absoluteRestriction (X × Y) 4 {(p,q)}).hom (absoluteShuffleClass22 X Y c d hc hd) =
      chartPointClass 4 (recenteredLocalChart (localSurfaceProductChart e f) (p,q)) (p,q)
        (recenteredLocalChart_mem _ _ (localSurfaceProductChart_mem e p hp f q hq)) literalFourClass :=
  (absoluteShuffleClass22_positive_at X Y c d hc hd e p hp f q hq positiveL positiveR).trans
    (localSurfaceProductClass_centered e p hp f q hq).symm

#print axioms absoluteShuffleClass22_positive_centered
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
