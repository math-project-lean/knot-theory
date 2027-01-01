import TE06OriginalRawCupBoundaries

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

def OriginalIsBoundary (X : TopCat.{0}) : (r : ℕ) → RationalFunctional X r → Prop
  | 0, a => a = 0
  | m+1, a => ∃ b : RationalFunctional X m, a = originalRationalDelta X m b

theorem originalRationalDelta_zsmul (X : TopCat.{0}) (m : ℕ) (e : ℤ)
    (a : RationalFunctional X m) :
    originalRationalDelta X m (e • a) = e • originalRationalDelta X m a := by
  apply LinearMap.ext
  intro z
  rfl

theorem originalRationalDelta_add (X : TopCat.{0}) (m : ℕ)
    (a b : RationalFunctional X m) :
    originalRationalDelta X m (a + b) = originalRationalDelta X m a + originalRationalDelta X m b := by
  apply LinearMap.ext
  intro z
  rfl

theorem originalBoundary_zero (X : TopCat.{0}) (r : ℕ) : OriginalIsBoundary X r 0 := by
  cases r with
  | zero => rfl
  | succ m => exact ⟨0, by rfl⟩

theorem originalBoundary_add (X : TopCat.{0}) (r : ℕ) (a b : RationalFunctional X r)
    (ha : OriginalIsBoundary X r a) (hb : OriginalIsBoundary X r b) :
    OriginalIsBoundary X r (a + b) := by
  cases r with
  | zero =>
    change a = 0 at ha
    change b = 0 at hb
    change a + b = 0
    rw [ha,hb,zero_add]
  | succ m =>
    rcases ha with ⟨u,rfl⟩
    rcases hb with ⟨v,rfl⟩
    exact ⟨u+v,(originalRationalDelta_add X m u v).symm⟩

theorem originalBoundary_zsmul (X : TopCat.{0}) (r : ℕ) (e : ℤ) (a : RationalFunctional X r)
    (ha : OriginalIsBoundary X r a) : OriginalIsBoundary X r (e • a) := by
  cases r with
  | zero =>
    change a = 0 at ha
    change e • a = 0
    rw [ha,smul_zero]
  | succ m =>
    rcases ha with ⟨u,rfl⟩
    exact ⟨e • u,(originalRationalDelta_zsmul X m e u).symm⟩

def OriginalCohomologous (X : TopCat.{0}) (r : ℕ) (a b : RationalFunctional X r) : Prop :=
  OriginalIsBoundary X r (a-b)

theorem originalCohomologous_refl (X : TopCat.{0}) (r : ℕ) (a : RationalFunctional X r) :
    OriginalCohomologous X r a a := by
  change OriginalIsBoundary X r (a-a)
  rw [sub_self]
  exact originalBoundary_zero X r

theorem originalCohomologous_symm (X : TopCat.{0}) (r : ℕ) (a b : RationalFunctional X r)
    (h : OriginalCohomologous X r a b) : OriginalCohomologous X r b a := by
  have hh := originalBoundary_zsmul X r (-1) (a-b) h
  change OriginalIsBoundary X r (b-a)
  simpa only [neg_one_zsmul, neg_sub] using hh

theorem originalCohomologous_trans (X : TopCat.{0}) (r : ℕ)
    (a b c : RationalFunctional X r)
    (h : OriginalCohomologous X r a b) (h' : OriginalCohomologous X r b c) :
    OriginalCohomologous X r a c := by
  have hh := originalBoundary_add X r (a-b) (b-c) h h'
  change OriginalIsBoundary X r (a-c)
  simpa only [sub_add_sub_cancel] using hh

theorem originalCohomologous_zsmul (X : TopCat.{0}) (r : ℕ) (e : ℤ)
    (a b : RationalFunctional X r) (h : OriginalCohomologous X r a b) :
    OriginalCohomologous X r (e • a) (e • b) := by
  have hh := originalBoundary_zsmul X r e (a-b) h
  change OriginalIsBoundary X r (e • a-e • b)
  simpa only [smul_sub] using hh

theorem originalRawCupAt_isBoundary_left (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (ha : OriginalIsBoundary X c.1.1 a) (hb : OriginalRationalCocycle X c.1.2 b) :
    OriginalIsBoundary X r (originalRawCupAt X r c a b) := by
  rcases c with ⟨⟨p,q⟩,h⟩
  change p+q=r at h
  cases p with
  | zero =>
    change a = 0 at ha
    subst a
    rw [originalRawCupAt_zero_left]
    exact originalBoundary_zero X r
  | succ m =>
    have hr : r = m+q+1 := by omega
    cases hr
    rcases ha with ⟨u,rfl⟩
    let d : Bidegree (m+q) := ⟨(m,q),rfl⟩
    exact ⟨originalRawCupAt X (m+q) d u b, originalRawCupAt_boundary_left X (m+q) d u b hb⟩

theorem originalRawCupAt_isBoundary_right (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalIsBoundary X c.1.2 b) :
    OriginalIsBoundary X r (originalRawCupAt X r c a b) := by
  rcases c with ⟨⟨p,q⟩,h⟩
  change p+q=r at h
  cases q with
  | zero =>
    change b = 0 at hb
    subst b
    rw [originalRawCupAt_zero_right]
    exact originalBoundary_zero X r
  | succ m =>
    have hr : r = p+m+1 := by omega
    cases hr
    rcases hb with ⟨u,rfl⟩
    let d : Bidegree (p+m) := ⟨(p,m),rfl⟩
    refine ⟨((-1 : ℤ)^p) • originalRawCupAt X (p+m) d a u, ?_⟩
    rw [originalRationalDelta_zsmul]
    exact originalRawCupAt_boundary_right X (p+m) d a u ha

theorem originalRawCupAt_cohomologous_left (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a a' : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (ha : OriginalCohomologous X c.1.1 a a') (hb : OriginalRationalCocycle X c.1.2 b) :
    OriginalCohomologous X r (originalRawCupAt X r c a b) (originalRawCupAt X r c a' b) := by
  change OriginalIsBoundary X r (originalRawCupAt X r c a b - originalRawCupAt X r c a' b)
  rw [← originalRawCupAt_sub_left]
  exact originalRawCupAt_isBoundary_left X r c (a-a') b ha hb

theorem originalRawCupAt_cohomologous_right (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b b' : RationalFunctional X c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalCohomologous X c.1.2 b b') :
    OriginalCohomologous X r (originalRawCupAt X r c a b) (originalRawCupAt X r c a b') := by
  change OriginalIsBoundary X r (originalRawCupAt X r c a b - originalRawCupAt X r c a b')
  rw [← originalRawCupAt_sub_right]
  exact originalRawCupAt_isBoundary_right X r c a (b-b') ha hb

#print axioms originalCohomologous_trans
#print axioms originalCohomologous_zsmul
#print axioms originalRawCupAt_cohomologous_left
#print axioms originalRawCupAt_cohomologous_right

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
