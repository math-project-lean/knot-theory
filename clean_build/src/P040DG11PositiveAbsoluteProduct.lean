import P040DG11PositiveProductPoint
import P040DG11AbsoluteShuffle

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
open DG01 DG01.RationalCap PD04 P040DG11 P040DG06

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 4)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

include G in
/-- Actual absolute shuffle products of the independently normalized
factor classes have the fixed positive product local readback. -/
theorem absoluteShuffle_positive44
    (c d : (awQChains Y).X 4)
    (hc : ((awQChains Y).d 4 3).hom c = 0)
    (hd : ((awQChains Y).d 4 3).hom d = 0)
    (positiveL : ∀ p, (PD06.absoluteRestriction Y 4 {p}).hom (absoluteCycleClass Y 3 c hc) =
      PD05.primitivePointOrientation 4 literalFourClass e ec p)
    (positiveR : ∀ q, (PD06.absoluteRestriction Y 4 {q}).hom (absoluteCycleClass Y 3 d hd) =
      PD05.primitivePointOrientation 4 literalFourClass e ec q) (p q : Y) :
    (PD06.absoluteRestriction (Y × Y) 8 {(p,q)}).hom (absoluteShuffleClass44 Y Y c d hc hd) =
      PD05.primitivePointOrientation 8 literalEightClass
        (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,q) := by
  refine (absoluteCycleClass_restrict (TE03.PureAW.actualProduct Y Y) {(p,q)} 7
    (TE03.PureAW.actualShuffleBidegree Y Y 4 4 (c ⊗ₜ[ℚ] d))
    (shuffle_absolute_cycle44 Y Y c d hc hd)).trans ?_
  change pointShuffleClass44 Y Y p q c d
    (absolute_cycle_relative Y ({p}ᶜ) 3 c hc)
    (absolute_cycle_relative Y ({q}ᶜ) 3 d hd) = _
  apply pointShuffle_positive44 Y e ec G
  · exact (absoluteCycleClass_restrict Y {p} 3 c hc).symm.trans (positiveL p)
  · exact (absoluteCycleClass_restrict Y {q} 3 d hd).symm.trans (positiveR q)

#print axioms absoluteShuffle_positive44
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
