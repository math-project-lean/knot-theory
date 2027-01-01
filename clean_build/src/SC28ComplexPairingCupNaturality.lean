import SC28ComplexPairingRelativeCup

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open SC20Actual SC22 SC24

variable {P Q : SSetPair.{0}} (f : P.right ⟶ Q.right) (F : relChains P ⟶ relChains Q)
variable (square : ∀ k, relProjection P k ≫ F.f k =
  (SSet.chainComplexMap f rationalCoeff).f k ≫ relProjection Q k)

include square in
theorem relativeForget_pullback (k : ℕ) (A : RelativeCochain Q k) :
    relativeForget P k (F.f k ≫ A) =
      (SSet.chainComplexMap f rationalCoeff).f k ≫ relativeForget Q k A := by
  change relProjection P k ≫ F.f k ≫ A = _
  rw [← Category.assoc, square k]
  rfl

include square in
theorem relativeCup_pullback (p q : ℕ) (A : RelativeCochain Q p) (B : Cochain Q.right q) :
    F.f (p+q) ≫ relativeAWCup Q p q A B =
      relativeAWCup P p q (F.f p ≫ A) ((SSet.chainComplexMap f rationalCoeff).f q ≫ B) := by
  apply relativeForget_injective P (p+q)
  rw [relativeForget_pullback f F square (p+q) (relativeAWCup Q p q A B),
    relativeAWCup_forget Q p q A B,
    relativeAWCup_forget P p q (F.f p ≫ A) ((SSet.chainComplexMap f rationalCoeff).f q ≫ B),
    relativeForget_pullback f F square p A]
  exact awCup_natural f p q (relativeForget Q p A) B

theorem conjugateRelative_pullback (k : ℕ) (A : RelativeCochain Q k) :
    conjugateRelativeCochain P k (F.f k ≫ A) = F.f k ≫ conjugateRelativeCochain Q k A := rfl

include square in
theorem firstCup_pullback (p q : ℕ) (A : RelativeCochain Q p) (B : RelativeCochain Q q) :
    F.f (p+q) ≫ firstAWCup Q p q A (relativeForget Q q B) =
      firstAWCup P p q (F.f p ≫ A) (relativeForget P q (F.f q ≫ B)) := by
  unfold firstAWCup
  rw [relativeCup_pullback f F square p q,
    conjugateRelative_pullback F p A, relativeForget_pullback f F square q B]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
