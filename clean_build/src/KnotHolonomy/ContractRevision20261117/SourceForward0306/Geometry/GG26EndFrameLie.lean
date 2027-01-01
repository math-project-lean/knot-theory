import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalLie
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open GG16 GG21EndFrame GG21PhysicalCoefficient GG21AdjointConjugation
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

theorem originalEndFrame_bracket (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (a b : Fiber E q) :
    originalAdjointEndFrame E side q hq (originalFibreBracket a b)=
      actualModelBracket (originalAdjointEndFrame E side q hq a) (originalAdjointEndFrame E side q hq b) := by
  apply Subtype.ext
  change conjugatedOperator (originalEndFrame E side q hq) (originalFibreBracket a b) =
    AdjointFiber.toEnd SU2Model (actualModelBracket
      (originalAdjointEndFrame E side q hq a) (originalAdjointEndFrame E side q hq b))
  rw [actualModelBracket_toEnd]
  apply ContinuousLinearMap.ext
  intro x
  change conjugatedOperator (originalEndFrame E side q hq) (originalFibreBracket a b) x =
    (conjugatedOperator (originalEndFrame E side q hq) a)
      (conjugatedOperator (originalEndFrame E side q hq) b x) -
    (conjugatedOperator (originalEndFrame E side q hq) b)
      (conjugatedOperator (originalEndFrame E side q hq) a x)
  simp [conjugatedOperator,originalFibreBracket_toEnd]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.originalEndFrame_bracket
