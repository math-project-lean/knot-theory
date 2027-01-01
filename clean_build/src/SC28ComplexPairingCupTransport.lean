import SC28ComplexPairingRelativeCup

/-! Explicit cup evaluation invariance under the two cochain coboundaries.
This is the algebra needed for the actual AD06 split-cone inverse. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open SC20Actual SC22 SC24

theorem relativeCup_exact_left (P : SSetPair.{0})
    (H : RelativeCochain P 1) (B : Cochain P.right 2)
    (hb : (P.right.chainComplex rationalCoeff).d 3 2 ≫ B = 0)
    (z : (relChains P).X 4) (hz : ((relChains P).d 4 3).hom z = 0) :
    (relativeAWCup P 2 2 ((relChains P).d 2 1 ≫ H) B).hom z = 0 := by
  have h := ConcreteCategory.congr_hom (relativeCupLeibniz12 P H B) z
  rw [hb, relativeCup_zero_right, sub_zero] at h
  change (relativeAWCup P 1 2 H B).hom (((relChains P).d 4 3).hom z) = _ at h
  rw [hz, map_zero] at h
  exact h.symm

theorem relativeCup_exact_right (P : SSetPair.{0})
    (A : RelativeCochain P 2) (H : Cochain P.right 1)
    (ha : (relChains P).d 3 2 ≫ A = 0)
    (z : (relChains P).X 4) (hz : ((relChains P).d 4 3).hom z = 0) :
    (relativeAWCup P 2 2 A ((P.right.chainComplex rationalCoeff).d 2 1 ≫ H)).hom z = 0 := by
  have h := ConcreteCategory.congr_hom (relativeCupLeibniz21 P A H) z
  rw [ha, relativeCup_zero_left, zero_add] at h
  change (relativeAWCup P 2 1 A H).hom (((relChains P).d 4 3).hom z) = _ at h
  rw [hz, map_zero] at h
  exact h.symm

theorem cup_evaluation_cohomologous (P : SSetPair.{0})
    (A A' : RelativeCochain P 2) (B B' : Cochain P.right 2)
    (ha' : (relChains P).d 3 2 ≫ A' = 0)
    (hb : (P.right.chainComplex rationalCoeff).d 3 2 ≫ B = 0)
    (H : RelativeCochain P 1) (K : Cochain P.right 1)
    (hA : A-A' = (relChains P).d 2 1 ≫ H)
    (hB : B-B' = (P.right.chainComplex rationalCoeff).d 2 1 ≫ K)
    (z : (relChains P).X 4) (hz : ((relChains P).d 4 3).hom z = 0) :
    (relativeAWCup P 2 2 A B).hom z = (relativeAWCup P 2 2 A' B').hom z := by
  have h₁ := relativeCup_exact_left P H B hb z hz
  rw [← hA, relativeCup_sub_left] at h₁
  change (relativeAWCup P 2 2 A B).hom z - (relativeAWCup P 2 2 A' B).hom z = 0 at h₁
  have h₂ := relativeCup_exact_right P A' K ha' z hz
  rw [← hB, relativeCup_sub_right] at h₂
  change (relativeAWCup P 2 2 A' B).hom z - (relativeAWCup P 2 2 A' B').hom z = 0 at h₂
  exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂)

theorem firstCup_evaluation_cohomologous (P : SSetPair.{0})
    (A A' B B' : RelativeCochain P 2)
    (ha' : (relChains P).d 3 2 ≫ A' = 0)
    (hb : (relChains P).d 3 2 ≫ B = 0)
    (H K : RelativeCochain P 1)
    (hA : A-A' = (relChains P).d 2 1 ≫ H)
    (hB : B-B' = (relChains P).d 2 1 ≫ K)
    (z : (relChains P).X 4) (hz : ((relChains P).d 4 3).hom z = 0) :
    (firstAWCup P 2 2 A (relativeForget P 2 B)).hom z =
      (firstAWCup P 2 2 A' (relativeForget P 2 B')).hom z := by
  have hca : conjugateRelativeCochain P 2 A - conjugateRelativeCochain P 2 A' =
      (relChains P).d 2 1 ≫ conjugateRelativeCochain P 1 H := by
    simpa only [conjugateRelative_sub, conjugateRelative_boundary] using
      congrArg (conjugateRelativeCochain P 2) hA
  have hfb : relativeForget P 2 B - relativeForget P 2 B' =
      (P.right.chainComplex rationalCoeff).d 2 1 ≫ relativeForget P 1 K := by
    have h := congrArg (relativeForget P 2) hB
    change relativeForget P 2 B - relativeForget P 2 B' =
      relativeForget P 2 ((relChains P).d 2 1 ≫ K) at h
    exact h.trans (relativeForget_boundary P 1 K)
  have hbc : (P.right.chainComplex rationalCoeff).d 3 2 ≫ relativeForget P 2 B = 0 := by
    rw [← relativeForget_boundary P 2 B, hb]
    rfl
  exact cup_evaluation_cohomologous P _ _ _ _ (conjugateRelative_closed P A' ha') hbc
    (conjugateRelativeCochain P 1 H) (relativeForget P 1 K) hca hfb z hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
