import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10CohomologyMV
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10OrdinaryMVReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open DG01 DG01.RationalCap PD07Reentry1056 PD08Reentry1057

def originalCapProduct (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p q : ℕ)
    (v : (awQChains Y).homology (p+q)) :=
  (actualLocalGradedCompactCap Y U hU p q v).prodMap
    (actualLocalGradedCompactCap Y V hV p q v)

theorem original_cap_diagonal_square (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p q : ℕ)
    (v : (awQChains Y).homology (p+q)) (z : OpenCompactH Y (U ∩ V) p) :
    originalCapProduct Y U V hU hV p q v (signedCohomologyDiagonal Y U V hU hV p z) =
      ordinaryIntersectionMap Y U V q
        (actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) p q v z) := by
  rw [signedCohomologyDiagonal_components,ordinaryIntersectionMap_components]
  apply Prod.ext
  · exact (original_compact_cap_open Y inter_subset_left (hU.inter hV) hU p q v z).symm
  · change actualLocalGradedCompactCap Y V hV p q v
      (-(openSupportExtension Y inter_subset_right (hU.inter hV) hV p z)) = _
    rw [map_neg]
    exact congrArg Neg.neg
      (original_compact_cap_open Y inter_subset_right (hU.inter hV) hV p q v z).symm

theorem original_cap_union_square (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p q : ℕ)
    (v : (awQChains Y).homology (p+q)) (z : OpenCompactH Y U p × OpenCompactH Y V p) :
    actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) p q v
      (signedCohomologyUnion Y U V hU hV p z) =
    ordinaryUnionMap Y U V hU hV q (originalCapProduct Y U V hU hV p q v z) := by
  rw [signedCohomologyUnion_components,map_add,ordinaryUnionMap_components]
  exact congrArg₂ HAdd.hAdd
    (original_compact_cap_open Y subset_union_left hU (hU.union hV) p q v z.1).symm
    (original_compact_cap_open Y subset_union_right hV (hU.union hV) p q v z.2).symm

theorem originalCapProduct_bijective (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p q : ℕ)
    (v : (awQChains Y).homology (p+q))
    (hu : Function.Bijective (actualLocalGradedCompactCap Y U hU p q v))
    (hv : Function.Bijective (actualLocalGradedCompactCap Y V hV p q v)) :
    Function.Bijective (originalCapProduct Y U V hU hV p q v) := by
  constructor
  · intro a b hab
    exact Prod.ext (hu.1 (congrArg Prod.fst hab)) (hv.1 (congrArg Prod.snd hab))
  · intro z
    obtain ⟨a,ha⟩ := hu.2 z.1
    obtain ⟨b,hb⟩ := hv.2 z.2
    exact ⟨(a,b),Prod.ext ha hb⟩

theorem original_sign_bijective (A : Type) [AddCommGroup A] (k : ℕ) :
    Function.Bijective (fun a : A => ((-1 : ℤ)^k) • a) := by
  apply Function.Involutive.bijective
  intro a
  change ((-1 : ℤ)^k) • (((-1 : ℤ)^k) • a) = a
  rw [smul_smul,←mul_pow]
  simp

/-- The actual signed five-term chase, for the unchanged PD07/PD08
compact cohomology and ordinary singular homology rows. Local hypotheses
are exactly the induction hypotheses on U, V and their intersection. -/
theorem original_positive_open_glue (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p q : ℕ)
    (v : (awQChains Y).homology (p+q+1))
    (bI : Function.Bijective (actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) p (q+1) v))
    (bU : Function.Bijective (actualLocalGradedCompactCap Y U hU p (q+1) v))
    (bV : Function.Bijective (actualLocalGradedCompactCap Y V hV p (q+1) v))
    (bI' : Function.Bijective (actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) (p+1) q
      ((actualAmbientHomologyDegreeCast Y (by omega : p+q+1=(p+1)+q)).hom v)))
    (bU' : Function.Bijective (actualLocalGradedCompactCap Y U hU (p+1) q
      ((actualAmbientHomologyDegreeCast Y (by omega : p+q+1=(p+1)+q)).hom v)))
    (bV' : Function.Bijective (actualLocalGradedCompactCap Y V hV (p+1) q
      ((actualAmbientHomologyDegreeCast Y (by omega : p+q+1=(p+1)+q)).hom v))) :
    Function.Bijective (actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) p (q+1) v) := by
  let v' := (actualAmbientHomologyDegreeCast Y (by omega : p+q+1=(p+1)+q)).hom v
  let sign : ℤ := (-1)^(p+1)
  let dI := actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) (p+1) q v'
  let dUV := originalCapProduct Y U V hU hV (p+1) q v'
  apply five_term_bijective
    (signedCohomologyDiagonal Y U V hU hV p)
    (signedCohomologyUnion Y U V hU hV p)
    (openMVBoundary Y U V hU hV p)
    (signedCohomologyDiagonal Y U V hU hV (p+1))
    (ordinaryIntersectionMap Y U V (q+1))
    (ordinaryUnionMap Y U V hU hV (q+1))
    (actualOpenOrdinaryBoundary Y U V hU hV q).hom
    (ordinaryIntersectionMap Y U V q)
    (actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) p (q+1) v)
    (originalCapProduct Y U V hU hV p (q+1) v)
    (actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) p (q+1) v)
    (sign • dI) (sign • dUV)
    (original_cohomology_exact_middle Y U V hU hV p)
    (original_cohomology_exact_union Y U V hU hV p)
    (original_cohomology_exact_intersection Y U V hU hV p)
    (ordinary_open_exact_middle Y U V hU hV (q+1))
    (ordinary_open_exact_union Y U V hU hV q)
    (ordinary_open_exact_intersection Y U V hU hV q)
    (original_cap_diagonal_square Y U V hU hV p (q+1) v)
    (original_cap_union_square Y U V hU hV p (q+1) v)
    ?_ ?_ bI.2
    (originalCapProduct_bijective Y U V hU hV p (q+1) v bU bV) ?_ ?_
  · intro z
    exact (PD08Data.actual.{0}.signedOpenComparison Y U V hU hV p q z v).symm
  · intro z
    change sign • dUV (signedCohomologyDiagonal Y U V hU hV (p+1) z) =
      ordinaryIntersectionMap Y U V q (sign • dI z)
    rw [map_zsmul]
    exact congrArg (fun t => sign • t)
      (original_cap_diagonal_square Y U V hU hV (p+1) q v' z)
  · exact (original_sign_bijective _ (p+1)).comp bI'
  · exact ((original_sign_bijective _ (p+1)).comp
      (originalCapProduct_bijective Y U V hU hV (p+1) q v' bU' bV')).1

#print axioms original_cap_diagonal_square
#print axioms original_cap_union_square
#print axioms original_positive_open_glue
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
