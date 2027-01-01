import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD08
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10FiveTerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09SupportColimit

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open DG01 PD07Reentry1056

def signedCohomologyDiagonal (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :=
  (pd08CohomologyMiddleS Y U V p).toLinearMap.comp (openMVDiagonal Y U V hU hV p)

def signedCohomologyUnion (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :=
  (openMVDifference Y U V hU hV p).comp (pd08CohomologyMiddleS Y U V p).toLinearMap

theorem signedCohomologyDiagonal_components (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p : ℕ)
    (z : OpenCompactH Y (U ∩ V) p) :
    signedCohomologyDiagonal Y U V hU hV p z =
      (openSupportExtension Y (show U ∩ V ⊆ U from inter_subset_left) (hU.inter hV) hU p z,
       -(openSupportExtension Y (show U ∩ V ⊆ V from inter_subset_right) (hU.inter hV) hV p z)) :=
  (PD08Data.actual.{0}.cohomologyMiddle Y U V hU hV p).1 z

theorem signedCohomologyUnion_components (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p : ℕ)
    (z : OpenCompactH Y U p × OpenCompactH Y V p) :
    signedCohomologyUnion Y U V hU hV p z =
      openSupportExtension Y (show U ⊆ U ∪ V from subset_union_left) hU (hU.union hV) p z.1 +
      openSupportExtension Y (show V ⊆ U ∪ V from subset_union_right) hV (hU.union hV) p z.2 :=
  (PD08Data.actual.{0}.cohomologyMiddle Y U V hU hV p).2 z

theorem original_cohomology_middle_involutive (Y : TopCat.{0}) (U V : Set Y) (p : ℕ)
    (z : OpenCompactH Y U p × OpenCompactH Y V p) :
    pd08CohomologyMiddleS Y U V p (pd08CohomologyMiddleS Y U V p z) = z := by
  ext <;> simp [pd08CohomologyMiddleS]

theorem original_cohomology_exact_middle (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    ExactAt (signedCohomologyDiagonal Y U V hU hV p)
      (signedCohomologyUnion Y U V hU hV p) := by
  intro z
  constructor
  · intro hz
    change openMVDifference Y U V hU hV p (pd08CohomologyMiddleS Y U V p z) = 0 at hz
    obtain ⟨w,hw⟩ := PD07Data.actual.middle_kernel Y U V hU hV p
      (pd08CohomologyMiddleS Y U V p z) hz
    refine ⟨w,?_⟩
    change pd08CohomologyMiddleS Y U V p (openMVDiagonal Y U V hU hV p w) = z
    rw [hw,original_cohomology_middle_involutive]
  · rintro ⟨w,rfl⟩
    change openMVDifference Y U V hU hV p
      (pd08CohomologyMiddleS Y U V p
        (pd08CohomologyMiddleS Y U V p (openMVDiagonal Y U V hU hV p w))) = 0
    rw [original_cohomology_middle_involutive]
    exact PD07Data.actual.diagonal_difference_zero Y U V hU hV p w

theorem original_cohomology_exact_union (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    ExactAt (signedCohomologyUnion Y U V hU hV p)
      (openMVBoundary Y U V hU hV p) := by
  intro z
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := PD07Data.actual.union_kernel Y U V hU hV p z hz
    refine ⟨pd08CohomologyMiddleS Y U V p w,?_⟩
    change openMVDifference Y U V hU hV p
      (pd08CohomologyMiddleS Y U V p (pd08CohomologyMiddleS Y U V p w)) = z
    rwa [original_cohomology_middle_involutive]
  · rintro ⟨w,rfl⟩
    exact PD07Data.actual.difference_boundary_zero Y U V hU hV p
      (pd08CohomologyMiddleS Y U V p w)

theorem original_cohomology_exact_intersection (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) :
    ExactAt (openMVBoundary Y U V hU hV p)
      (signedCohomologyDiagonal Y U V hU hV (p+1)) := by
  intro z
  constructor
  · intro hz
    apply PD07Data.actual.intersection_kernel Y U V hU hV p z
    apply (pd08CohomologyMiddleS Y U V (p+1)).injective
    exact hz.trans (map_zero _).symm
  · rintro ⟨w,rfl⟩
    change pd08CohomologyMiddleS Y U V (p+1)
      (openMVDiagonal Y U V hU hV (p+1) (openMVBoundary Y U V hU hV p w)) = 0
    rw [PD07Data.actual.boundary_diagonal_zero,map_zero]

theorem original_cohomology_union_vanish (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (p : ℕ)
    (vu : Subsingleton (OpenCompactH Y U p))
    (vv : Subsingleton (OpenCompactH Y V p))
    (vi : Subsingleton (OpenCompactH Y (U ∩ V) (p+1))) :
    Subsingleton (OpenCompactH Y (U ∪ V) p) := by
  letI := vu
  letI := vv
  letI := vi
  have zero (z : OpenCompactH Y (U ∪ V) p) : z = 0 := by
    obtain ⟨w,hw⟩ := PD07Data.actual.union_kernel Y U V hU hV p z (Subsingleton.elim _ _)
    rw [←hw,Subsingleton.elim w 0,map_zero]
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem original_empty_compact_cohomology (Y : TopCat.{0}) (p : ℕ) :
    Subsingleton (OpenCompactH Y ∅ p) := by
  apply PD09.cofinal_homology_subsingleton
  intro K
  refine ⟨K,le_rfl,?_⟩
  have hK : (K : Set ↥(∅ : Set Y)) = ∅ := by
    ext x
    exact x.property.elim
  rw [hK]
  exact (PD04.actual.emptySupport ↥(∅ : Set Y) p).2

#print axioms original_cohomology_exact_middle
#print axioms original_cohomology_exact_union
#print axioms original_cohomology_exact_intersection
#print axioms original_cohomology_union_vanish
#print axioms original_empty_compact_cohomology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
