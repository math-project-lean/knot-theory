import SC28ComplexPairingCupBoundary

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open SC20Actual SC22 SC24 DG01

abbrev relChains (P : SSetPair.{0}) := P.chainComplex rationalCoeff
abbrev relProjection (P : SSetPair.{0}) (k : ℕ) := (P.chainComplexπ rationalCoeff).f k

theorem relProjection_epi (P : SSetPair.{0}) (k : ℕ) : Epi (relProjection P k) := by
  let G := (evaluation (ModuleCat.{0} ℚ) (SSetPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj rationalCoeff ⋙
    (evaluation SSetPair.{0} (ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj P ⋙
    HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) k
  change Epi (G.map (cokernel.π _))
  infer_instance

theorem relativeForget_injective (P : SSetPair.{0}) (k : ℕ) :
    Function.Injective (relativeForget P k) := by
  intro A B h
  letI := relProjection_epi P k
  exact (cancel_epi (relProjection P k)).mp h

theorem relative_cochain_ext (P : SSetPair.{0}) (k : ℕ) (A B : RelativeCochain P k)
    (h : ∀ s, A.hom ((relProjection P k).hom
      ((P.right.ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ)))) =
      B.hom ((relProjection P k).hom
      ((P.right.ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ))))) : A = B := by
  apply relativeForget_injective P k
  exact cochain_ext_simplex P.right k _ _ h

theorem relativeForget_boundary (P : SSetPair.{0}) (k : ℕ) (A : RelativeCochain P k) :
    relativeForget P (k+1) ((relChains P).d (k+1) k ≫ A) =
      (P.right.chainComplex rationalCoeff).d (k+1) k ≫ relativeForget P k A := by
  change relProjection P (k+1) ≫ (relChains P).d (k+1) k ≫ A = _
  rw [← Category.assoc, (P.chainComplexπ rationalCoeff).comm]
  rfl

theorem relativeCup_sub_left (P : SSetPair.{0}) (p q : ℕ)
    (A A' : RelativeCochain P p) (B : Cochain P.right q) :
    relativeAWCup P p q (A-A') B = relativeAWCup P p q A B - relativeAWCup P p q A' B := by
  apply relative_cochain_ext P (p+q)
  intro s
  change _ = (relativeAWCup P p q A B).hom _ - (relativeAWCup P p q A' B).hom _
  rw [relativeAWCup_simplex, relativeAWCup_simplex, relativeAWCup_simplex]
  exact sub_mul _ _ _

theorem relativeCup_sub_right (P : SSetPair.{0}) (p q : ℕ)
    (A : RelativeCochain P p) (B B' : Cochain P.right q) :
    relativeAWCup P p q A (B-B') = relativeAWCup P p q A B - relativeAWCup P p q A B' := by
  apply relative_cochain_ext P (p+q)
  intro s
  change _ = (relativeAWCup P p q A B).hom _ - (relativeAWCup P p q A B').hom _
  rw [relativeAWCup_simplex, relativeAWCup_simplex, relativeAWCup_simplex]
  exact mul_sub _ _ _

@[simp] theorem relativeCup_zero_left (P : SSetPair.{0}) (p q : ℕ) (B : Cochain P.right q) :
    relativeAWCup P p q 0 B = 0 := by
  apply relative_cochain_ext P (p+q)
  intro s
  rw [relativeAWCup_simplex]
  change (0 : ℂ) * _ = 0
  exact zero_mul _

@[simp] theorem relativeCup_zero_right (P : SSetPair.{0}) (p q : ℕ) (A : RelativeCochain P p) :
    relativeAWCup P p q A 0 = 0 := by
  apply relative_cochain_ext P (p+q)
  intro s
  rw [relativeAWCup_simplex]
  change _ * (0 : ℂ) = 0
  exact mul_zero _

theorem relativeCupLeibniz21 (P : SSetPair.{0}) (A : RelativeCochain P 2) (B : Cochain P.right 1) :
    (relChains P).d 4 3 ≫ relativeAWCup P 2 1 A B =
      relativeAWCup P 3 1 ((relChains P).d 3 2 ≫ A) B +
      relativeAWCup P 2 2 A ((P.right.chainComplex rationalCoeff).d 2 1 ≫ B) := by
  apply relativeForget_injective P 4
  change relativeForget P 4 ((relChains P).d 4 3 ≫ relativeAWCup P 2 1 A B) =
    relativeForget P 4 (relativeAWCup P 3 1 ((relChains P).d 3 2 ≫ A) B) +
    relativeForget P 4 (relativeAWCup P 2 2 A ((P.right.chainComplex rationalCoeff).d 2 1 ≫ B))
  rw [relativeForget_boundary P 3 (relativeAWCup P 2 1 A B),
    relativeAWCup_forget P 2 1 A B,
    relativeAWCup_forget P 3 1 ((relChains P).d 3 2 ≫ A) B,
    relativeAWCup_forget P 2 2 A ((P.right.chainComplex rationalCoeff).d 2 1 ≫ B),
    relativeForget_boundary P 2 A]
  exact cupLeibniz21 P.right _ B

theorem relativeCupLeibniz22 (P : SSetPair.{0}) (A : RelativeCochain P 2) (B : Cochain P.right 2) :
    (relChains P).d 5 4 ≫ relativeAWCup P 2 2 A B =
      relativeAWCup P 3 2 ((relChains P).d 3 2 ≫ A) B +
      relativeAWCup P 2 3 A ((P.right.chainComplex rationalCoeff).d 3 2 ≫ B) := by
  apply relativeForget_injective P 5
  change relativeForget P 5 ((relChains P).d 5 4 ≫ relativeAWCup P 2 2 A B) =
    relativeForget P 5 (relativeAWCup P 3 2 ((relChains P).d 3 2 ≫ A) B) +
    relativeForget P 5 (relativeAWCup P 2 3 A ((P.right.chainComplex rationalCoeff).d 3 2 ≫ B))
  rw [relativeForget_boundary P 4 (relativeAWCup P 2 2 A B),
    relativeAWCup_forget P 2 2 A B,
    relativeAWCup_forget P 3 2 ((relChains P).d 3 2 ≫ A) B,
    relativeAWCup_forget P 2 3 A ((P.right.chainComplex rationalCoeff).d 3 2 ≫ B),
    relativeForget_boundary P 2 A]
  exact cupLeibniz22 P.right _ B

theorem relativeCupLeibniz12 (P : SSetPair.{0}) (A : RelativeCochain P 1) (B : Cochain P.right 2) :
    (relChains P).d 4 3 ≫ relativeAWCup P 1 2 A B =
      relativeAWCup P 2 2 ((relChains P).d 2 1 ≫ A) B -
      relativeAWCup P 1 3 A ((P.right.chainComplex rationalCoeff).d 3 2 ≫ B) := by
  apply relativeForget_injective P 4
  change relativeForget P 4 ((relChains P).d 4 3 ≫ relativeAWCup P 1 2 A B) =
    relativeForget P 4 (relativeAWCup P 2 2 ((relChains P).d 2 1 ≫ A) B) -
    relativeForget P 4 (relativeAWCup P 1 3 A ((P.right.chainComplex rationalCoeff).d 3 2 ≫ B))
  rw [relativeForget_boundary P 3 (relativeAWCup P 1 2 A B),
    relativeAWCup_forget P 1 2 A B,
    relativeAWCup_forget P 2 2 ((relChains P).d 2 1 ≫ A) B,
    relativeAWCup_forget P 1 3 A ((P.right.chainComplex rationalCoeff).d 3 2 ≫ B),
    relativeForget_boundary P 1 A]
  exact cupLeibniz12 P.right _ B

theorem conjugateRelative_boundary (P : SSetPair.{0}) (k : ℕ) (A : RelativeCochain P k) :
    conjugateRelativeCochain P (k+1) ((relChains P).d (k+1) k ≫ A) =
      (relChains P).d (k+1) k ≫ conjugateRelativeCochain P k A := rfl

theorem conjugateRelative_sub (P : SSetPair.{0}) (k : ℕ) (A B : RelativeCochain P k) :
    conjugateRelativeCochain P k (A-B) =
      conjugateRelativeCochain P k A - conjugateRelativeCochain P k B := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact star_sub _ _

@[simp] theorem conjugateRelative_zero (P : SSetPair.{0}) (k : ℕ) :
    conjugateRelativeCochain P k 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact star_zero _

theorem conjugateRelative_closed (P : SSetPair.{0}) (A : RelativeCochain P 2)
    (ha : (relChains P).d 3 2 ≫ A = 0) :
    (relChains P).d 3 2 ≫ conjugateRelativeCochain P 2 A = 0 := by
  rw [← conjugateRelative_boundary, ha, conjugateRelative_zero]

theorem firstCup_closed (P : SSetPair.{0}) (A B : RelativeCochain P 2)
    (ha : (relChains P).d 3 2 ≫ A = 0) (hb : (relChains P).d 3 2 ≫ B = 0) :
    (relChains P).d 5 4 ≫ firstAWCup P 2 2 A (relativeForget P 2 B) = 0 := by
  unfold firstAWCup
  rw [relativeCupLeibniz22, conjugateRelative_closed P A ha,
    ← relativeForget_boundary, hb]
  change relativeAWCup P 3 2 0 _ + relativeAWCup P 2 3 _ 0 = 0
  simp only [relativeCup_zero_left, relativeCup_zero_right, add_zero]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
