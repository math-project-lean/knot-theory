import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10SignedChase

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open DG01 DG01.RationalCap PD07Reentry1056 PD08Reentry1057

abbrev originalMinusOneH (Y : TopCat.{0}) (U : Set Y) :=
  (actualIntegerOrdinaryChains (TopCat.of U)).homology (-1 : ℤ)

theorem originalMinusOne_subsingleton (Y : TopCat.{0}) (U : Set Y) :
    Subsingleton (originalMinusOneH Y U) := by
  have h := actual_integer_ordinary_negative_homology_isZero (TopCat.of U) (-1) (by norm_num)
  have zero (a : originalMinusOneH Y U) : a = 0 :=
    ConcreteCategory.congr_hom (h.eq_of_src (𝟙 (originalMinusOneH Y U)) 0) a
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

/-- The actual terminal degree uses H₋₁ of the original integer-extended
ordinary chain complex. Its vanishing is inherited from that complex. -/
theorem original_top_open_glue (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (v : (awQChains Y).homology 4)
    (bI : Function.Bijective (actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) 4 0 v))
    (bU : Function.Bijective (actualLocalGradedCompactCap Y U hU 4 0 v))
    (bV : Function.Bijective (actualLocalGradedCompactCap Y V hV 4 0 v))
    (zI : Subsingleton (OpenCompactH Y (U ∩ V) 5))
    (zU : Subsingleton (OpenCompactH Y U 5))
    (zV : Subsingleton (OpenCompactH Y V 5)) :
    Function.Bijective (actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) 4 0 v) := by
  letI := zI
  letI := zU
  letI := zV
  letI := originalMinusOne_subsingleton Y (U ∩ V)
  letI := originalMinusOne_subsingleton Y U
  letI := originalMinusOne_subsingleton Y V
  apply five_term_bijective
    (signedCohomologyDiagonal Y U V hU hV 4)
    (signedCohomologyUnion Y U V hU hV 4)
    (openMVBoundary Y U V hU hV 4)
    (signedCohomologyDiagonal Y U V hU hV 5)
    (ordinaryIntersectionMap Y U V 0)
    (ordinaryUnionMap Y U V hU hV 0)
    (0 : ordinaryOpenH Y (U ∪ V) 0 →ₗ[ℚ] originalMinusOneH Y (U ∩ V))
    (0 : originalMinusOneH Y (U ∩ V) →ₗ[ℚ] (originalMinusOneH Y U × originalMinusOneH Y V))
    (actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) 4 0 v)
    (originalCapProduct Y U V hU hV 4 0 v)
    (actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) 4 0 v)
    (0 : OpenCompactH Y (U ∩ V) 5 →ₗ[ℚ] originalMinusOneH Y (U ∩ V))
    (0 : (OpenCompactH Y U 5 × OpenCompactH Y V 5) →ₗ[ℚ]
      (originalMinusOneH Y U × originalMinusOneH Y V))
    (original_cohomology_exact_middle Y U V hU hV 4)
    (original_cohomology_exact_union Y U V hU hV 4)
    (original_cohomology_exact_intersection Y U V hU hV 4)
    (ordinary_open_exact_middle Y U V hU hV 0)
    ?_ ?_
    (original_cap_diagonal_square Y U V hU hV 4 0 v)
    (original_cap_union_square Y U V hU hV 4 0 v)
    (by intro z; rfl) (by intro z; rfl) bI.2
    (originalCapProduct_bijective Y U V hU hV 4 0 v bU bV) ?_ ?_
  · intro z
    exact ⟨fun _ => ordinary_open_H0_surjective Y U V hU hV z,fun _ => rfl⟩
  · intro z
    exact ⟨fun _ => ⟨0,Subsingleton.elim _ _⟩,fun _ => rfl⟩
  · constructor
    · intro a b _
      exact Subsingleton.elim a b
    · intro a
      exact ⟨0,Subsingleton.elim _ _⟩
  · intro a b _
    exact Subsingleton.elim a b

/-- The property used in the actual finite/intersected native cover.
All three maps retain the same ambient fundamental class. -/
def OriginalOpenDuality (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 4) (U : Set Y) : Prop :=
  ∃ hU : IsOpen U,
    Function.Bijective (actualLocalGradedCompactCap Y U hU 2 2 v) ∧
    Function.Bijective (actualLocalGradedCompactCap Y U hU 3 1 v) ∧
    Function.Bijective (actualLocalGradedCompactCap Y U hU 4 0 v) ∧
    ∀ p : ℕ, 4 < p → Subsingleton (OpenCompactH Y U p)

theorem original_open_duality_union (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 4) (U V : Set Y)
    (du : OriginalOpenDuality Y v U) (dv : OriginalOpenDuality Y v V)
    (di : OriginalOpenDuality Y v (U ∩ V)) : OriginalOpenDuality Y v (U ∪ V) := by
  obtain ⟨hU,bu2,bu3,bu4,zu⟩ := du
  obtain ⟨hV,bv2,bv3,bv4,zv⟩ := dv
  obtain ⟨hI,bi2,bi3,bi4,zi⟩ := di
  refine ⟨hU.union hV,?_,?_,?_,?_⟩
  · apply original_positive_open_glue Y U V hU hV 2 1 v bi2 bu2 bv2
    · simpa [actualAmbientHomologyDegreeCast] using bi3
    · simpa [actualAmbientHomologyDegreeCast] using bu3
    · simpa [actualAmbientHomologyDegreeCast] using bv3
  · apply original_positive_open_glue Y U V hU hV 3 0 v bi3 bu3 bv3
    · simpa [actualAmbientHomologyDegreeCast] using bi4
    · simpa [actualAmbientHomologyDegreeCast] using bu4
    · simpa [actualAmbientHomologyDegreeCast] using bv4
  · exact original_top_open_glue Y U V hU hV v bi4 bu4 bv4
      (zi 5 (by omega)) (zu 5 (by omega)) (zv 5 (by omega))
  · intro p hp
    exact original_cohomology_union_vanish Y U V hU hV p
      (zu p hp) (zv p hp) (zi (p+1) (by omega))

#print axioms original_top_open_glue
#print axioms original_open_duality_union
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
