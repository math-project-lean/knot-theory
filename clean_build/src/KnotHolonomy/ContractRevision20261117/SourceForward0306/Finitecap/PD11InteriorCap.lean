import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11CompactHomeomorph
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD08

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open PD07Reentry1056 PD08Reentry1057 DG01 DG01.RationalCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : T2Space (doubleTop x d n hn) := GC01.actualAuxiliaryDouble_hausdorff x d n hn

/-- The retained PD08 local compact cap on the actual positive copy in the
actual closed double, transported by its literal first-copy homeomorphism. -/
def originalInteriorCompactCap (p q : ℕ)
    (v : (awQChains (doubleTop x d n hn)).homology (p+q)) :
    compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff p →ₗ[ℚ]
      (awQChains (TopCat.of (OriginalInterior x d n hn))).homology q :=
  (originalPositiveCopyHomologyIso x d n hn q).inv.hom.comp
    ((actualLocalGradedCompactCap (doubleTop x d n hn)
      (originalPositiveCopyOpen x d n hn)
      (originalPositiveCopyOpen x d n hn).isOpen p q v).comp
        (originalPositiveCopyCompactIso x d n hn p).toLinearMap)

theorem originalInteriorCompactCap_readback (p q : ℕ)
    (v : (awQChains (doubleTop x d n hn)).homology (p+q))
    (a : compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff p) :
    (originalPositiveCopyHomologyMap x d n hn q).hom
      (originalInteriorCompactCap x d n hn p q v a) =
    actualLocalGradedCompactCap (doubleTop x d n hn)
      (originalPositiveCopyOpen x d n hn)
      (originalPositiveCopyOpen x d n hn).isOpen p q v
      (originalPositiveCopyCompactIso x d n hn p a) := by
  exact ConcreteCategory.congr_hom
    (originalPositiveCopyHomologyIso x d n hn q).inv_hom_id _

def originalInteriorD2 :
    compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff 2 →ₗ[ℚ]
      (awQChains (TopCat.of (OriginalInterior x d n hn))).homology 2 :=
  originalInteriorCompactCap x d n hn 2 2 (originalDoubleFundamentalClass x d n hn)

def originalInteriorD3 :
    compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff 3 →ₗ[ℚ]
      (awQChains (TopCat.of (OriginalInterior x d n hn))).homology 1 :=
  originalInteriorCompactCap x d n hn 3 1 (originalDoubleFundamentalClass x d n hn)

theorem originalInteriorCompactCap_firstCopy (p q : ℕ)
    (v : (awQChains (doubleTop x d n hn)).homology (p+q))
    (a : compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff p) :
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) q).hom
      ((originalInteriorHomologyMap x d n hn q).hom
        (originalInteriorCompactCap x d n hn p q v a)) =
    (HomologicalComplex.homologyMap (qPush (originalPositiveCopyInclusion x d n hn)) q).hom
      (actualLocalGradedCompactCap (doubleTop x d n hn)
        (originalPositiveCopyOpen x d n hn)
        (originalPositiveCopyOpen x d n hn).isOpen p q v
        (originalPositiveCopyCompactIso x d n hn p a)) := by
  rw [← originalInteriorCompactCap_readback x d n hn p q v a]
  exact (ConcreteCategory.congr_hom (originalPositiveCopy_homology_factor x d n hn q) _).symm

#print axioms originalInteriorCompactCap
#print axioms originalInteriorCompactCap_readback
#print axioms originalInteriorCompactCap_firstCopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
