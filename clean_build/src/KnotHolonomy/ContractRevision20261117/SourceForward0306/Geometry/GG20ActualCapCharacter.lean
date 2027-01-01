import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20PrimitiveKernel
import KnotHolonomy.ContractRevision20261109.SourceCapPointMeridianCharacter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceCapPointMeridianCharacter SourcePositiveMeridianCharacter SourceActualCapMeridianClock
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Topology.CircleFundamentalGroup
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- Only the integral definition from the fixed actual cap inclusion is used.
No old real scalar period or real logarithm theorem is imported or consumed. -/
def originalBoundaryCapInteger (b : Complement d.representative) :
    FundamentalGroup (Complement d.representative) b →* Multiplicative ℤ :=
  (capLinkingCharacterAt x d (sourceCapBoundaryInclusion x d b)).comp
    (FundamentalGroup.map (sourceCapBoundaryInclusion x d) b)

theorem originalBoundaryCapInteger_positive :
    originalBoundaryCapInteger x d (capNativeMeridian x d 1 1)
      (FundamentalGroup.map (capNativeMeridian x d 1) 1 positiveClass) =
        Multiplicative.ofAdd (1 : ℤ) := by
  change capLinkingCharacterAt x d
    (((sourceCapBoundaryInclusion x d).comp (capNativeMeridian x d 1)) 1)
    (FundamentalGroup.map
      ((sourceCapBoundaryInclusion x d).comp (capNativeMeridian x d 1)) 1 positiveClass) = _
  rw [capPositiveMeridian_from_boundary]
  exact capLinkingCharacter_positive x d

theorem originalBoundaryCapInteger_basechange {a b : Complement d.representative}
    (p : Path a b) (g : FundamentalGroup (Complement d.representative) a) :
    originalBoundaryCapInteger x d b (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) =
      originalBoundaryCapInteger x d a g := by
  have hm : FundamentalGroup.map (sourceCapBoundaryInclusion x d) b
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath
        (p.map (sourceCapBoundaryInclusion x d).continuous)
        (FundamentalGroup.map (sourceCapBoundaryInclusion x d) a g) := by
    refine Quotient.inductionOn g ?_
    intro ell
    change Path.Homotopic.Quotient.mk ((p.symm.trans (ell.trans p)).map
      (sourceCapBoundaryInclusion x d).continuous) =
      Path.Homotopic.Quotient.mk
        ((p.map (sourceCapBoundaryInclusion x d).continuous).symm.trans
          ((ell.map (sourceCapBoundaryInclusion x d).continuous).trans
            (p.map (sourceCapBoundaryInclusion x d).continuous)))
    rw [Path.map_trans,Path.map_trans,←Path.map_symm]
  change capLinkingCharacterAt x d (sourceCapBoundaryInclusion x d b) _ = _
  rw [hm]
  exact capLinkingCharacterAt_baseChange x d (p.map (sourceCapBoundaryInclusion x d).continuous)
    (FundamentalGroup.map (sourceCapBoundaryInclusion x d) a g)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalBoundaryCapInteger
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalBoundaryCapInteger_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalBoundaryCapInteger_basechange
