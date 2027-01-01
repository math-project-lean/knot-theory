import P040DG11NormalizedFaces

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap

/-- The explicit normalization has the same literal ordinary rational
cohomology class; the witness is the displayed degree-one correction. -/
theorem normalizedTwo_class (X : TopCat.{0}) (a : qCochain (TopCat.toSSet.obj X) 2)
    (closed : (awQChains X).d 3 2 ≫ a = 0) :
    Absolute.relCoclass X (normalizedTwo (TopCat.toSSet.obj X) a)
      (normalizedTwo_closed _ a closed) = Absolute.relCoclass X a closed := by
  apply ((Absolute.dualQ X).moduleCat_homologyπ_eq_iff
    (n:=2) (m:=1) (by simp) _ _).mpr
  refine ⟨-normalizationPrimitive (TopCat.toSSet.obj X) a,?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  change (awQChains X).d 2 1 ≫ (-normalizationPrimitive (TopCat.toSSet.obj X) a) =
    normalizedTwo (TopCat.toSSet.obj X) a - a
  rw [Preadditive.comp_neg]
  unfold normalizedTwo
  abel

/-- Normalization therefore preserves the actual original cap map on
the same fundamental homology class, without an extra duality premise. -/
theorem normalizedTwo_cap (X : TopCat.{0}) (a : qCochain (TopCat.toSSet.obj X) 2)
    (closed : (awQChains X).d 3 2 ≫ a = 0) (z : (awQChains X).homology 4) :
    Absolute.capH24 X (Absolute.relCoclass X (normalizedTwo (TopCat.toSSet.obj X) a)
      (normalizedTwo_closed _ a closed)) z =
      Absolute.capH24 X (Absolute.relCoclass X a closed) z := by
  rw [normalizedTwo_class]

#print axioms normalizedTwo_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
