import TE06OriginalRawCupCohomologous
import TE06OriginalFactorProjectionReadback
import TE06ActualDiagonalGraded

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.NormalizedProduct
open KnotHolonomy.Topology.SingularLoopClass

theorem originalFactorProjected_is_cocycle (X : TopCat.{0}) (r : ℕ)
    (a : RationalFunctional X r) (ha : OriginalRationalCocycle X r a) :
    OriginalRationalCocycle X r (originalFactorProjected X r a) := by
  intro z
  let P := originalAD07P X
  have h := congrArg (fun f : (chainComplexQ X).X (r+1) ⟶
    (chainComplexQ X).X r => f z) (P.comm (r+1) r)
  change (chainComplexQ X).d (r+1) r (P.f (r+1) z) =
    P.f r ((chainComplexQ X).d (r+1) r z) at h
  change a (P.f r ((chainComplexQ X).d (r+1) r z)) = 0
  rw [← h]
  exact ha _

theorem originalCohomologous_factorProjection (X : TopCat.{0}) (r : ℕ)
    (a : RationalFunctional X r) (ha : OriginalRationalCocycle X r a) :
    OriginalCohomologous X r a (originalFactorProjected X r a) := by
  cases r with
  | zero =>
    change a - originalFactorProjected X 0 a = 0
    rw [originalFactor_projection_zero_degree, sub_self]
  | succ m =>
    exact ⟨_, originalFactor_projection_diff_boundary X m a ha⟩

theorem originalCupAt_normalized_equals_projectedRaw (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) :
    originalCupAt X r c a b =
      originalRawCupAt X r c (originalFactorProjected X c.1.1 a) (originalFactorProjected X c.1.2 b) := by
  rcases c with ⟨⟨p,q⟩,h⟩
  change p+q=r at h
  subst r
  exact originalNormalizedCup_eq_raw_projected X p q a b

theorem originalCupAt_cohomologous_raw (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalRationalCocycle X c.1.2 b) :
    OriginalCohomologous X r (originalCupAt X r c a b) (originalRawCupAt X r c a b) := by
  let pa := originalFactorProjected X c.1.1 a
  let pb := originalFactorProjected X c.1.2 b
  have hp : OriginalCohomologous X c.1.1 pa a :=
    originalCohomologous_symm X c.1.1 a pa (originalCohomologous_factorProjection X c.1.1 a ha)
  have hq : OriginalCohomologous X c.1.2 pb b :=
    originalCohomologous_symm X c.1.2 b pb (originalCohomologous_factorProjection X c.1.2 b hb)
  rw [originalCupAt_normalized_equals_projectedRaw]
  exact originalCohomologous_trans X r
    (originalRawCupAt X r c pa pb) (originalRawCupAt X r c a pb) (originalRawCupAt X r c a b)
    (originalRawCupAt_cohomologous_left X r c pa a pb hp (originalFactorProjected_is_cocycle X c.1.2 b hb))
    (originalRawCupAt_cohomologous_right X r c a pb b ha hq)

theorem originalCupAt_cohomologous_reversal (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalRationalCocycle X c.1.2 b) :
    OriginalCohomologous X r (originalCupAt X r (originalReversedTag c) b a)
      (((-1 : ℤ)^(c.1.1*c.1.2)) • originalCupAt X r c a b) := by
  cases r with
  | zero => exact originalCupAt_reversed_zero_degree X c a b
  | succ m => exact ⟨_,originalCupAt_reversed_positive_degree X m c a b ha hb⟩

theorem originalRawCupAt_cohomologous_reversal (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalRationalCocycle X c.1.2 b) :
    OriginalCohomologous X r (originalRawCupAt X r (originalReversedTag c) b a)
      (((-1 : ℤ)^(c.1.1*c.1.2)) • originalRawCupAt X r c a b) := by
  let L := originalRawCupAt X r (originalReversedTag c) b a
  let L' := originalCupAt X r (originalReversedTag c) b a
  let R := ((-1 : ℤ)^(c.1.1*c.1.2)) • originalRawCupAt X r c a b
  let R' := ((-1 : ℤ)^(c.1.1*c.1.2)) • originalCupAt X r c a b
  have hL : OriginalCohomologous X r L L' :=
    originalCohomologous_symm X r L' L (originalCupAt_cohomologous_raw X r (originalReversedTag c) b a hb ha)
  have hm : OriginalCohomologous X r L' R' := originalCupAt_cohomologous_reversal X r c a b ha hb
  have hR : OriginalCohomologous X r R' R := originalCohomologous_zsmul X r ((-1 : ℤ)^(c.1.1*c.1.2))
    (originalCupAt X r c a b) (originalRawCupAt X r c a b) (originalCupAt_cohomologous_raw X r c a b ha hb)
  exact originalCohomologous_trans X r L R' R (originalCohomologous_trans X r L L' R' hL hm) hR

#print axioms originalFactorProjected_is_cocycle
#print axioms originalCohomologous_factorProjection
#print axioms originalCupAt_cohomologous_raw
#print axioms originalRawCupAt_cohomologous_reversal

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
