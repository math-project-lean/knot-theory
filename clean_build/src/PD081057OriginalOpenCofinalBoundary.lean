import PD081057OriginalAmbientGeneratorCap
import PD081057FiniteFullGradedBoundary

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- Compatibility of the original open compact-cohomology boundary and
ordinary open homology boundary in unaugmented degree q ≥ 0. The exact
PD07 cofinal pair chooses one compact stage for both sides. -/
theorem actual_original_open_cofinal_boundary
    (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (p q : ℕ)
    (x : OpenCompactH Y (U ∪ V) p)
    (vY : (awQChains Y).homology (p+q+1)) :
    (actualOpenOrdinaryBoundary Y U V hU hV q).hom
      (actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) p (q+1) vY x) =
    ((-1 : ℤ)^(p+1)) •
      actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) (p+1) q
        ((actualAmbientHomologyDegreeCast Y (by omega : p+q+1=(p+1)+q)).hom vY)
        (openMVBoundary Y U V hU hV p x) := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  let E := pairUnionIntrinsicEquiv Y U V hU hV p
  obtain ⟨i,xi,hi⟩ := Module.DirectLimit.exists_of (E.symm x)
  change pairEndpointOf Y U V (U ∪ V) p (supportPairUnion Y U V) i xi = E.symm x at hi
  have hx : pairUnionIntrinsicEquiv Y U V hU hV p
      (pairEndpointOf Y U V (U ∪ V) p (supportPairUnion Y U V) i xi) = x :=
    (congrArg E hi).trans (E.apply_symm_apply x)
  rw [←hx, actual_open_graded_boundary_pair_generator Y U V hU hV p i xi]
  let K := i.1.val.val
  let L := i.2.val.val
  let hK := i.1.val.property.isClosed
  let hL := i.2.val.property.isClosed
  let hKU := i.1.property
  let hLV := i.2.property
  let vI := (actualAmbientHomologyDegreeCast Y (by omega : p+q+1=(p+1)+q)).hom vY
  have hUCap : actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) p (q+1) vY
      (pairUnionIntrinsicEquiv Y U V hU hV p
        (pairEndpointOf Y U V (U ∪ V) p (supportPairUnion Y U V) i xi)) =
      (actualLocalGradedSupportClass Y (K ∪ L) (U ∪ V) (hK.union hL)
        (hU.union hV) (Set.union_subset_union hKU hLV) p (q+1) xi).hom vY :=
    actual_local_graded_cap_pair_generator Y U V (U ∪ V) (hU.union hV) p (q+1) vY
      (supportPairUnion Y U V) (supportPairUnion_cofinal Y U V hU hV) i xi
  have hICap : actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) (p+1) q vI
      (pairInterIntrinsicEquiv Y U V hU hV (p+1)
        (pairEndpointOf Y U V (U ∩ V) (p+1) (supportPairInter Y U V) i
          (pairBoundary Y U V p i xi))) =
      (actualLocalGradedSupportClass Y (K ∩ L) (U ∩ V) (hK.inter hL)
        (hU.inter hV) (Set.inter_subset_inter hKU hLV) (p+1) q
          (supportCohomologyBoundary K L hK hL p xi)).hom vI :=
    actual_local_graded_cap_pair_generator Y U V (U ∩ V) (hU.inter hV) (p+1) q vI
      (supportPairInter Y U V) (supportPairInter_cofinal Y U V) i (pairBoundary Y U V p i xi)
  rw [hUCap,hICap]
  exact actual_finite_full_graded_boundary Y K L U V hK hL hU hV hKU hLV p q xi vY

#print axioms actual_original_open_cofinal_boundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
