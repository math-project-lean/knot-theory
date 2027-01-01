import TE06OriginalMixedKoszul

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW

theorem originalPull_zero {X Y : TopCat.{0}} (f : X ⟶ Y) (p : ℕ) :
    originalRationalPull f p 0 = 0 := LinearMap.zero_comp _

theorem originalPull_isBoundary {X Y : TopCat.{0}} (f : X ⟶ Y) (p : ℕ)
    (a : RationalFunctional Y p) (ha : OriginalIsBoundary Y p a) :
    OriginalIsBoundary X p (originalRationalPull f p a) := by
  cases p with
  | zero =>
    change a = 0 at ha
    change originalRationalPull f 0 a = 0
    exact (congrArg (originalRationalPull f 0) ha).trans (originalPull_zero f 0)
  | succ n =>
    rcases ha with ⟨b,rfl⟩
    exact ⟨originalRationalPull f n b,originalRationalPull_delta f n b⟩

theorem originalPull_cohomologous {X Y : TopCat.{0}} (f : X ⟶ Y) (p : ℕ)
    (a b : RationalFunctional Y p) (ha : OriginalCohomologous Y p a b) :
    OriginalCohomologous X p (originalRationalPull f p a) (originalRationalPull f p b) := by
  change OriginalIsBoundary X p (originalRationalPull f p a - originalRationalPull f p b)
  have h : originalRationalPull f p a - originalRationalPull f p b =
      originalRationalPull f p (a-b) := LinearMap.ext fun _ => rfl
  rw [h]
  exact originalPull_isBoundary f p (a-b) ha

theorem originalGradedPull_cohomologous {X Y : TopCat.{0}} (f : X ⟶ Y)
    {a b : OriginalGradedCochain Y} (h : originalGradedCohomologous Y a b) :
    originalGradedCohomologous X (originalGradedPull f a) (originalGradedPull f b) := by
  rcases a with ⟨p,a⟩
  rcases b with ⟨q,b⟩
  rcases h with ⟨e,h⟩
  change q=p at e
  subst q
  exact ⟨rfl,originalPull_cohomologous f p a b h⟩

theorem originalGradedCup_cohomologous_of_pair (X : TopCat.{0})
    {a a' b b' : OriginalGradedCochain X}
    (h : originalGradedCohomologous X a a') (k : originalGradedCohomologous X b b')
    (ha' : originalGradedCocycle X a') (hb : originalGradedCocycle X b) :
    originalGradedCohomologous X (originalGradedCup X a b) (originalGradedCup X a' b') :=
  originalGradedCohomologous_trans X (originalGradedCup_congr_left X h hb)
    (originalGradedCup_congr_right X ha' k)

theorem originalGradedRawCross_cohomologous_of_pair (X Y : TopCat.{0})
    {a a' : OriginalGradedCochain X} {b b' : OriginalGradedCochain Y}
    (h : originalGradedCohomologous X a a') (k : originalGradedCohomologous Y b b')
    (ha' : originalGradedCocycle X a') (hb : originalGradedCocycle Y b) :
    originalGradedCohomologous (actualProduct X Y)
      (originalGradedRawCross X Y a b) (originalGradedRawCross X Y a' b') := by
  rw [originalGradedRawCross_proj, originalGradedRawCross_proj]
  exact originalGradedCup_cohomologous_of_pair _
    (originalGradedPull_cohomologous (actualProductFst X Y) h)
    (originalGradedPull_cohomologous (actualProductSnd X Y) k)
    (originalGradedPull_cocycle (actualProductFst X Y) a' ha')
    (originalGradedPull_cocycle (actualProductSnd X Y) b hb)

#print axioms originalPull_isBoundary
#print axioms originalGradedRawCross_cohomologous_of_pair

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
