import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10GlobalCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11InteriorCap

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap PD07Reentry1056 PD08Reentry1057

namespace PD10

/-- The equivalence is literally the specified original map, with both
inverse identities on the original source and target singular classes. -/
def ExactLinearIsomorphism {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : A →ₗ[ℚ] B) : Prop :=
  ∃ D : A ≃ₗ[ℚ] B, D.toLinearMap = f ∧
    Function.LeftInverse D.symm f ∧ Function.RightInverse D.symm f

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : T2Space (doubleTop x d n hn) :=
  PD06.censusCapT2 (GC01.actualGC01Data x d n hn)

theorem originalCapD2_bijective : Function.Bijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) := by
  obtain ⟨hU,h2,h3,h4,hgt⟩ := original_cap_open_duality x d n hn
  exact h2

/-- The unchanged physical cap from the actual signed finite/intersected
native cover. The Double branch is the closed FOUR-dimensional double. -/
def originalCapD2 :
    compactSupportCohomology (TopCat.of (PD11.originalPositiveCopyOpen x d n hn)) coeff 2 ≃ₗ[ℚ] (awQChains (TopCat.of (PD11.originalPositiveCopyOpen x d n hn))).homology 2 :=
  LinearEquiv.ofBijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) (originalCapD2_bijective x d n hn)

theorem originalCapD2_readback :
    (originalCapD2 x d n hn).toLinearMap = actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 2 2
      (PD11.originalDoubleFundamentalClass x d n hn) := rfl

theorem originalCapD2_left_inverse :
    Function.LeftInverse (originalCapD2 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalCapD2 x d n hn).left_inv

theorem originalCapD2_right_inverse :
    Function.RightInverse (originalCapD2 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalCapD2 x d n hn).right_inv

theorem originalCapD3_bijective : Function.Bijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) := by
  obtain ⟨hU,h2,h3,h4,hgt⟩ := original_cap_open_duality x d n hn
  exact h3

/-- The unchanged physical cap from the actual signed finite/intersected
native cover. The Double branch is the closed FOUR-dimensional double. -/
def originalCapD3 :
    compactSupportCohomology (TopCat.of (PD11.originalPositiveCopyOpen x d n hn)) coeff 3 ≃ₗ[ℚ] (awQChains (TopCat.of (PD11.originalPositiveCopyOpen x d n hn))).homology 1 :=
  LinearEquiv.ofBijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) (originalCapD3_bijective x d n hn)

theorem originalCapD3_readback :
    (originalCapD3 x d n hn).toLinearMap = actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 3 1
      (PD11.originalDoubleFundamentalClass x d n hn) := rfl

theorem originalCapD3_left_inverse :
    Function.LeftInverse (originalCapD3 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalCapD3 x d n hn).left_inv

theorem originalCapD3_right_inverse :
    Function.RightInverse (originalCapD3 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalCapD3 x d n hn).right_inv

theorem originalCapD4_bijective : Function.Bijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) := by
  obtain ⟨hU,h2,h3,h4,hgt⟩ := original_cap_open_duality x d n hn
  exact h4

/-- The unchanged physical cap from the actual signed finite/intersected
native cover. The Double branch is the closed FOUR-dimensional double. -/
def originalCapD4 :
    compactSupportCohomology (TopCat.of (PD11.originalPositiveCopyOpen x d n hn)) coeff 4 ≃ₗ[ℚ] (awQChains (TopCat.of (PD11.originalPositiveCopyOpen x d n hn))).homology 0 :=
  LinearEquiv.ofBijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) (originalCapD4_bijective x d n hn)

theorem originalCapD4_readback :
    (originalCapD4 x d n hn).toLinearMap = actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 4 0
      (PD11.originalDoubleFundamentalClass x d n hn) := rfl

theorem originalCapD4_left_inverse :
    Function.LeftInverse (originalCapD4 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalCapD4 x d n hn).left_inv

theorem originalCapD4_right_inverse :
    Function.RightInverse (originalCapD4 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalCapD4 x d n hn).right_inv

theorem originalCap_above_four (p : ℕ) (hp : 4 < p) :
    Subsingleton (compactSupportCohomology (TopCat.of (PD11.originalPositiveCopyOpen x d n hn)) coeff p) := by
  obtain ⟨hU,h2,h3,h4,hgt⟩ := original_cap_open_duality x d n hn
  exact hgt p hp

theorem originalDoubleD2_bijective : Function.Bijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) := by
  obtain ⟨hU,h2,h3,h4,hgt⟩ := original_double_open_duality x d n hn
  exact h2

/-- The unchanged physical cap from the actual signed finite/intersected
native cover. The Double branch is the closed FOUR-dimensional double. -/
def originalDoubleD2 :
    compactSupportCohomology (TopCat.of (Set.univ : Set (doubleTop x d n hn))) coeff 2 ≃ₗ[ℚ] (awQChains (TopCat.of (Set.univ : Set (doubleTop x d n hn)))).homology 2 :=
  LinearEquiv.ofBijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) (originalDoubleD2_bijective x d n hn)

theorem originalDoubleD2_readback :
    (originalDoubleD2 x d n hn).toLinearMap = actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 2 2
      (PD11.originalDoubleFundamentalClass x d n hn) := rfl

theorem originalDoubleD2_left_inverse :
    Function.LeftInverse (originalDoubleD2 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalDoubleD2 x d n hn).left_inv

theorem originalDoubleD2_right_inverse :
    Function.RightInverse (originalDoubleD2 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalDoubleD2 x d n hn).right_inv

theorem originalDoubleD3_bijective : Function.Bijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) := by
  obtain ⟨hU,h2,h3,h4,hgt⟩ := original_double_open_duality x d n hn
  exact h3

/-- The unchanged physical cap from the actual signed finite/intersected
native cover. The Double branch is the closed FOUR-dimensional double. -/
def originalDoubleD3 :
    compactSupportCohomology (TopCat.of (Set.univ : Set (doubleTop x d n hn))) coeff 3 ≃ₗ[ℚ] (awQChains (TopCat.of (Set.univ : Set (doubleTop x d n hn)))).homology 1 :=
  LinearEquiv.ofBijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) (originalDoubleD3_bijective x d n hn)

theorem originalDoubleD3_readback :
    (originalDoubleD3 x d n hn).toLinearMap = actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 3 1
      (PD11.originalDoubleFundamentalClass x d n hn) := rfl

theorem originalDoubleD3_left_inverse :
    Function.LeftInverse (originalDoubleD3 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalDoubleD3 x d n hn).left_inv

theorem originalDoubleD3_right_inverse :
    Function.RightInverse (originalDoubleD3 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalDoubleD3 x d n hn).right_inv

theorem originalDoubleD4_bijective : Function.Bijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) := by
  obtain ⟨hU,h2,h3,h4,hgt⟩ := original_double_open_duality x d n hn
  exact h4

/-- The unchanged physical cap from the actual signed finite/intersected
native cover. The Double branch is the closed FOUR-dimensional double. -/
def originalDoubleD4 :
    compactSupportCohomology (TopCat.of (Set.univ : Set (doubleTop x d n hn))) coeff 4 ≃ₗ[ℚ] (awQChains (TopCat.of (Set.univ : Set (doubleTop x d n hn)))).homology 0 :=
  LinearEquiv.ofBijective (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) (originalDoubleD4_bijective x d n hn)

theorem originalDoubleD4_readback :
    (originalDoubleD4 x d n hn).toLinearMap = actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 4 0
      (PD11.originalDoubleFundamentalClass x d n hn) := rfl

theorem originalDoubleD4_left_inverse :
    Function.LeftInverse (originalDoubleD4 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalDoubleD4 x d n hn).left_inv

theorem originalDoubleD4_right_inverse :
    Function.RightInverse (originalDoubleD4 x d n hn).symm (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalDoubleD4 x d n hn).right_inv

theorem originalDouble_above_four (p : ℕ) (hp : 4 < p) :
    Subsingleton (compactSupportCohomology (TopCat.of (Set.univ : Set (doubleTop x d n hn))) coeff p) := by
  obtain ⟨hU,h2,h3,h4,hgt⟩ := original_double_open_duality x d n hn
  exact hgt p hp

/-- The same physical cap on the literal original interior, transported
through the actual first-copy homeomorphism. -/
def originalInteriorD2 :
    compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 2 ≃ₗ[ℚ] (awQChains (TopCat.of (PD11.OriginalInterior x d n hn))).homology 2 :=
  ((PD11.originalPositiveCopyCompactIso x d n hn 2).trans
    (originalCapD2 x d n hn)).trans
    (PD11.originalPositiveCopyHomologyIso x d n hn 2).symm.toLinearEquiv

theorem originalInteriorD2_readback :
    (originalInteriorD2 x d n hn).toLinearMap = PD11.originalInteriorCompactCap x d n hn 2 2
      (PD11.originalDoubleFundamentalClass x d n hn) := rfl

theorem originalInteriorD2_left_inverse :
    Function.LeftInverse (originalInteriorD2 x d n hn).symm (PD11.originalInteriorCompactCap x d n hn 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalInteriorD2 x d n hn).left_inv

theorem originalInteriorD2_right_inverse :
    Function.RightInverse (originalInteriorD2 x d n hn).symm (PD11.originalInteriorCompactCap x d n hn 2 2
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalInteriorD2 x d n hn).right_inv

/-- The same physical cap on the literal original interior, transported
through the actual first-copy homeomorphism. -/
def originalInteriorD3 :
    compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 3 ≃ₗ[ℚ] (awQChains (TopCat.of (PD11.OriginalInterior x d n hn))).homology 1 :=
  ((PD11.originalPositiveCopyCompactIso x d n hn 3).trans
    (originalCapD3 x d n hn)).trans
    (PD11.originalPositiveCopyHomologyIso x d n hn 1).symm.toLinearEquiv

theorem originalInteriorD3_readback :
    (originalInteriorD3 x d n hn).toLinearMap = PD11.originalInteriorCompactCap x d n hn 3 1
      (PD11.originalDoubleFundamentalClass x d n hn) := rfl

theorem originalInteriorD3_left_inverse :
    Function.LeftInverse (originalInteriorD3 x d n hn).symm (PD11.originalInteriorCompactCap x d n hn 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalInteriorD3 x d n hn).left_inv

theorem originalInteriorD3_right_inverse :
    Function.RightInverse (originalInteriorD3 x d n hn).symm (PD11.originalInteriorCompactCap x d n hn 3 1
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalInteriorD3 x d n hn).right_inv

/-- The same physical cap on the literal original interior, transported
through the actual first-copy homeomorphism. -/
def originalInteriorD4 :
    compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 4 ≃ₗ[ℚ] (awQChains (TopCat.of (PD11.OriginalInterior x d n hn))).homology 0 :=
  ((PD11.originalPositiveCopyCompactIso x d n hn 4).trans
    (originalCapD4 x d n hn)).trans
    (PD11.originalPositiveCopyHomologyIso x d n hn 0).symm.toLinearEquiv

theorem originalInteriorD4_readback :
    (originalInteriorD4 x d n hn).toLinearMap = PD11.originalInteriorCompactCap x d n hn 4 0
      (PD11.originalDoubleFundamentalClass x d n hn) := rfl

theorem originalInteriorD4_left_inverse :
    Function.LeftInverse (originalInteriorD4 x d n hn).symm (PD11.originalInteriorCompactCap x d n hn 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalInteriorD4 x d n hn).left_inv

theorem originalInteriorD4_right_inverse :
    Function.RightInverse (originalInteriorD4 x d n hn).symm (PD11.originalInteriorCompactCap x d n hn 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (originalInteriorD4 x d n hn).right_inv

theorem originalInterior_above_four (p : ℕ) (hp : 4 < p) :
    Subsingleton (compactSupportCohomology
      (TopCat.of (PD11.OriginalInterior x d n hn)) coeff p) := by
  letI := originalCap_above_four x d n hn p hp
  exact ⟨fun a b => (PD11.originalPositiveCopyCompactIso x d n hn p).injective
    (Subsingleton.elim _ _)⟩

end PD10

/-- Original P028 finite-cover output. The original cap, its literal
interior, and its closed four-dimensional double use the SAME physical
class. Each field includes exact cap readback and both inverse equations. -/
structure PD10Data : Prop where
  signed_finite_cover (Y : TopCat.{0}) [T2Space Y]
      (v : (awQChains Y).homology 4) (U V : Set Y)
      (hU : PD10.OriginalOpenDuality Y v U)
      (hV : PD10.OriginalOpenDuality Y v V)
      (hI : PD10.OriginalOpenDuality Y v (U ∩ V)) :
    PD10.OriginalOpenDuality Y v (U ∪ V)
  actual_native_cover (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) (U : Set (doubleTop x d n hn))
      (cover : PD10.NativeStarCover (doubleTop x d n hn) U) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    PD10.OriginalOpenDuality (doubleTop x d n hn)
      (PD11.originalDoubleFundamentalClass x d n hn) U
  cap_D2 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    PD10.ExactLinearIsomorphism (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 2 2
      (PD11.originalDoubleFundamentalClass x d n hn))
  cap_D3 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    PD10.ExactLinearIsomorphism (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 3 1
      (PD11.originalDoubleFundamentalClass x d n hn))
  cap_D4 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    PD10.ExactLinearIsomorphism (actualLocalGradedCompactCap (doubleTop x d n hn)
      (PD11.originalPositiveCopyOpen x d n hn) (PD11.originalPositiveCopyOpen x d n hn).isOpen 4 0
      (PD11.originalDoubleFundamentalClass x d n hn))
  cap_above_four (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) (p : ℕ) (hp : 4 < p) :
    Subsingleton (compactSupportCohomology (TopCat.of (PD11.originalPositiveCopyOpen x d n hn)) coeff p)
  closed_four_D2 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    PD10.ExactLinearIsomorphism (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 2 2
      (PD11.originalDoubleFundamentalClass x d n hn))
  closed_four_D3 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    PD10.ExactLinearIsomorphism (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 3 1
      (PD11.originalDoubleFundamentalClass x d n hn))
  closed_four_D4 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    PD10.ExactLinearIsomorphism (actualLocalGradedCompactCap (doubleTop x d n hn)
      (Set.univ : Set (doubleTop x d n hn)) isOpen_univ 4 0
      (PD11.originalDoubleFundamentalClass x d n hn))
  closed_four_above_four (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) (p : ℕ) (hp : 4 < p) :
    Subsingleton (compactSupportCohomology (TopCat.of (Set.univ : Set (doubleTop x d n hn))) coeff p)
  interior_D2 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) :
    PD10.ExactLinearIsomorphism
      (PD11.originalInteriorCompactCap x d n hn 2 2
        (PD11.originalDoubleFundamentalClass x d n hn))
  interior_D3 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) :
    PD10.ExactLinearIsomorphism
      (PD11.originalInteriorCompactCap x d n hn 3 1
        (PD11.originalDoubleFundamentalClass x d n hn))
  interior_D4 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) :
    PD10.ExactLinearIsomorphism
      (PD11.originalInteriorCompactCap x d n hn 4 0
        (PD11.originalDoubleFundamentalClass x d n hn))
  interior_above_four (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (hn : 0 < n) (p : ℕ) (hp : 4 < p) :
    Subsingleton (compactSupportCohomology
      (TopCat.of (PD11.OriginalInterior x d n hn)) coeff p)

namespace PD10

theorem actual : PD10Data := by
  constructor
  · exact original_open_duality_union
  · exact original_physical_native_cover_duality
  · intro x d n hn
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    exact ⟨originalCapD2 x d n hn,rfl,
      originalCapD2_left_inverse x d n hn,originalCapD2_right_inverse x d n hn⟩
  · intro x d n hn
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    exact ⟨originalCapD3 x d n hn,rfl,
      originalCapD3_left_inverse x d n hn,originalCapD3_right_inverse x d n hn⟩
  · intro x d n hn
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    exact ⟨originalCapD4 x d n hn,rfl,
      originalCapD4_left_inverse x d n hn,originalCapD4_right_inverse x d n hn⟩
  · exact originalCap_above_four
  · intro x d n hn
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    exact ⟨originalDoubleD2 x d n hn,rfl,
      originalDoubleD2_left_inverse x d n hn,originalDoubleD2_right_inverse x d n hn⟩
  · intro x d n hn
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    exact ⟨originalDoubleD3 x d n hn,rfl,
      originalDoubleD3_left_inverse x d n hn,originalDoubleD3_right_inverse x d n hn⟩
  · intro x d n hn
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    exact ⟨originalDoubleD4 x d n hn,rfl,
      originalDoubleD4_left_inverse x d n hn,originalDoubleD4_right_inverse x d n hn⟩
  · exact originalDouble_above_four
  · intro x d n hn
    exact ⟨originalInteriorD2 x d n hn,rfl,
      originalInteriorD2_left_inverse x d n hn,originalInteriorD2_right_inverse x d n hn⟩
  · intro x d n hn
    exact ⟨originalInteriorD3 x d n hn,rfl,
      originalInteriorD3_left_inverse x d n hn,originalInteriorD3_right_inverse x d n hn⟩
  · intro x d n hn
    exact ⟨originalInteriorD4 x d n hn,rfl,
      originalInteriorD4_left_inverse x d n hn,originalInteriorD4_right_inverse x d n hn⟩
  · exact originalInterior_above_four

#print axioms actual
#print axioms originalCapD3
#print axioms originalDoubleD3
#print axioms originalInteriorD3
end PD10
end KnotHolonomy.ContractRevision20261117.SourceForward0306
