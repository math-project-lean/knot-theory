import TE06OriginalGradedCupLaws

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

theorem originalGradedCup_middle_exchange (X : TopCat.{0})
    (a b c d : OriginalGradedCochain X)
    (ha : originalGradedCocycle X a) (hb : originalGradedCocycle X b)
    (hc : originalGradedCocycle X c) (hd : originalGradedCocycle X d) :
    originalGradedCohomologous X
      (originalGradedCup X (originalGradedCup X a b) (originalGradedCup X c d))
      (originalGradedScale X ((-1 : ℤ)^(b.1*c.1))
        (originalGradedCup X (originalGradedCup X a c) (originalGradedCup X b d))) := by
  let P := originalGradedCup X
  let e : ℤ := (-1)^(b.1*c.1)
  let S := originalGradedScale X e
  let R := originalGradedCohomologous X
  have H₁ : R (P (P a b) (P c d)) (P a (P b (P c d))) :=
    originalGradedCup_assoc X a b (P c d)
  have H₂ : R (P a (P b (P c d))) (P a (P (P b c) d)) :=
    originalGradedCup_congr_right X ha
      (originalGradedCohomologous_symm X (originalGradedCup_assoc X b c d))
  have H₃ : R (P b c) (S (P c b)) := by
    have h := originalGradedCup_swap X c b hc hb
    simpa only [S,e,Nat.mul_comm c.1 b.1] using h
  have H₄ : R (P a (P (P b c) d)) (P a (P (S (P c b)) d)) :=
    originalGradedCup_congr_right X ha (originalGradedCup_congr_left X H₃ hd)
  have H₅ : R (P a (P (S (P c b)) d)) (S (P a (P (P c b) d))) :=
    originalGradedSameCochain X
      ((congrArg (P a) (originalGradedCup_scale_left X e (P c b) d)).trans
        (originalGradedCup_scale_right X e a (P (P c b) d)))
  have H₆ : R (P a (P (P c b) d)) (P a (P c (P b d))) :=
    originalGradedCup_congr_right X ha (originalGradedCup_assoc X c b d)
  have H₇ : R (P a (P c (P b d))) (P (P a c) (P b d)) :=
    originalGradedCohomologous_symm X (originalGradedCup_assoc X a c (P b d))
  exact originalGradedCohomologous_trans X H₁ <|
    originalGradedCohomologous_trans X H₂ <|
    originalGradedCohomologous_trans X H₄ <|
    originalGradedCohomologous_trans X H₅ <|
    originalGradedCohomologous_scale X e (originalGradedCohomologous_trans X H₆ H₇)

def originalGradedPull {X Y : TopCat.{0}} (f : X ⟶ Y) (a : OriginalGradedCochain Y) :
    OriginalGradedCochain X := ⟨a.1, originalRationalPull f a.1 a.2⟩

theorem originalGradedPull_cocycle {X Y : TopCat.{0}} (f : X ⟶ Y)
    (a : OriginalGradedCochain Y) (ha : originalGradedCocycle Y a) :
    originalGradedCocycle X (originalGradedPull f a) := by
  exact originalRationalPull_cocycle f a.1 a.2 ha

theorem originalGradedPull_cup {X Y : TopCat.{0}} (f : X ⟶ Y)
    (a b : OriginalGradedCochain Y) :
    originalGradedPull f (originalGradedCup Y a b) =
      originalGradedCup X (originalGradedPull f a) (originalGradedPull f b) :=
  congrArg (fun g : RationalFunctional X (a.1+b.1) =>
    (⟨a.1+b.1,g⟩ : OriginalGradedCochain X))
    (originalRawCup_pull f a.1 b.1 a.2 b.2)

def originalGradedRawCross (X Y : TopCat.{0}) (a : OriginalGradedCochain X)
    (b : OriginalGradedCochain Y) : OriginalGradedCochain (actualProduct X Y) :=
  ⟨a.1+b.1,originalRawCrossFunctional X Y a.1 b.1 a.2 b.2⟩

theorem originalGradedRawCross_proj (X Y : TopCat.{0})
    (a : OriginalGradedCochain X) (b : OriginalGradedCochain Y) :
    originalGradedRawCross X Y a b =
      originalGradedCup (actualProduct X Y) (originalGradedPull (actualProductFst X Y) a)
        (originalGradedPull (actualProductSnd X Y) b) :=
  congrArg (fun g : RationalFunctional (actualProduct X Y) (a.1+b.1) =>
    (⟨a.1+b.1,g⟩ : OriginalGradedCochain (actualProduct X Y)))
    (originalRawCross_eq_proj_cup X Y a.1 b.1 a.2 b.2)

theorem originalGradedRawCross_cup_Koszul (X Y : TopCat.{0})
    (a c : OriginalGradedCochain X) (b d : OriginalGradedCochain Y)
    (ha : originalGradedCocycle X a) (hb : originalGradedCocycle Y b)
    (hc : originalGradedCocycle X c) (hd : originalGradedCocycle Y d) :
    originalGradedCohomologous (actualProduct X Y)
      (originalGradedCup (actualProduct X Y) (originalGradedRawCross X Y a b)
        (originalGradedRawCross X Y c d))
      (originalGradedScale (actualProduct X Y) ((-1 : ℤ)^(b.1*c.1))
        (originalGradedRawCross X Y (originalGradedCup X a c) (originalGradedCup Y b d))) := by
  rw [originalGradedRawCross_proj X Y a b, originalGradedRawCross_proj X Y c d,
    originalGradedRawCross_proj X Y (originalGradedCup X a c) (originalGradedCup Y b d),
    originalGradedPull_cup, originalGradedPull_cup]
  exact originalGradedCup_middle_exchange (actualProduct X Y)
    (originalGradedPull (actualProductFst X Y) a) (originalGradedPull (actualProductSnd X Y) b)
    (originalGradedPull (actualProductFst X Y) c) (originalGradedPull (actualProductSnd X Y) d)
    (originalGradedPull_cocycle _ a ha) (originalGradedPull_cocycle _ b hb)
    (originalGradedPull_cocycle _ c hc) (originalGradedPull_cocycle _ d hd)

#print axioms originalGradedCup_middle_exchange
#print axioms originalGradedPull_cocycle
#print axioms originalGradedRawCross_cup_Koszul

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
