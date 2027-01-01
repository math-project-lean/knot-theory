import TE06OriginalPullCohomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW

def originalGradedNormalizedCup (X : TopCat.{0}) (a b : OriginalGradedCochain X) :
    OriginalGradedCochain X :=
  ⟨a.1+b.1,originalCupAt X (a.1+b.1) ⟨(a.1,b.1),rfl⟩ a.2 b.2⟩

def originalGradedNormalizedCross (X Y : TopCat.{0}) (a : OriginalGradedCochain X)
    (b : OriginalGradedCochain Y) : OriginalGradedCochain (actualProduct X Y) :=
  ⟨a.1+b.1,originalCrossAt X Y (a.1+b.1) ⟨(a.1,b.1),rfl⟩ a.2 b.2⟩

theorem originalGradedNormalizedCup_cohomologous_raw (X : TopCat.{0})
    (a b : OriginalGradedCochain X) (ha : originalGradedCocycle X a)
    (hb : originalGradedCocycle X b) :
    originalGradedCohomologous X (originalGradedNormalizedCup X a b) (originalGradedCup X a b) :=
  ⟨rfl,originalCupAt_cohomologous_raw X (a.1+b.1) ⟨(a.1,b.1),rfl⟩ a.2 b.2 ha hb⟩

theorem originalGradedNormalizedCup_cocycle (X : TopCat.{0})
    (a b : OriginalGradedCochain X) (ha : originalGradedCocycle X a)
    (hb : originalGradedCocycle X b) :
    originalGradedCocycle X (originalGradedNormalizedCup X a b) := by
  change OriginalRationalCocycle X (a.1+b.1) (originalCupAt X (a.1+b.1) ⟨(a.1,b.1),rfl⟩ a.2 b.2)
  rw [originalCupAt_normalized_equals_projectedRaw]
  exact originalRawCupAt_cocycle X (a.1+b.1) ⟨(a.1,b.1),rfl⟩ _ _
    (originalFactorProjected_is_cocycle X a.1 a.2 ha)
    (originalFactorProjected_is_cocycle X b.1 b.2 hb)

theorem originalGradedNormalizedCross_cocycle (X Y : TopCat.{0})
    (a : OriginalGradedCochain X) (b : OriginalGradedCochain Y)
    (ha : originalGradedCocycle X a) (hb : originalGradedCocycle Y b) :
    originalGradedCocycle (actualProduct X Y) (originalGradedNormalizedCross X Y a b) :=
  originalCrossAt_is_cocycle X Y (a.1+b.1) ⟨(a.1,b.1),rfl⟩ a.2 b.2 ha hb

theorem originalGradedNormalizedCross_cohomologous_raw (X Y : TopCat.{0})
    (a : OriginalGradedCochain X) (b : OriginalGradedCochain Y)
    (ha : originalGradedCocycle X a) (hb : originalGradedCocycle Y b) :
    originalGradedCohomologous (actualProduct X Y)
      (originalGradedNormalizedCross X Y a b) (originalGradedRawCross X Y a b) := by
  let a' : OriginalGradedCochain X := ⟨a.1,originalFactorProjected X a.1 a.2⟩
  let b' : OriginalGradedCochain Y := ⟨b.1,originalFactorProjected Y b.1 b.2⟩
  have h : originalGradedNormalizedCross X Y a b = originalGradedRawCross X Y a' b' :=
    congrArg (fun g : RationalFunctional (actualProduct X Y) (a.1+b.1) =>
      (⟨a.1+b.1,g⟩ : OriginalGradedCochain (actualProduct X Y)))
      (originalNormalizedCross_eq_raw_projected X Y a.1 b.1 a.2 b.2)
  rw [h]
  have hA : originalGradedCohomologous X a a' :=
    ⟨rfl,originalCohomologous_factorProjection X a.1 a.2 ha⟩
  have hB : originalGradedCohomologous Y b b' :=
    ⟨rfl,originalCohomologous_factorProjection Y b.1 b.2 hb⟩
  exact originalGradedRawCross_cohomologous_of_pair X Y
    (originalGradedCohomologous_symm X hA) (originalGradedCohomologous_symm Y hB)
    ha (originalFactorProjected_is_cocycle Y b.1 b.2 hb)

#print axioms originalGradedNormalizedCup_cohomologous_raw
#print axioms originalGradedNormalizedCup_cocycle
#print axioms originalGradedNormalizedCross_cohomologous_raw

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
