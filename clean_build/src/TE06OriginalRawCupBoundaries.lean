import TE06OriginalRawCupBilinearity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

theorem originalDelta_eq_zero_of_cocycle (X : TopCat.{0}) (r : ℕ)
    (a : RationalFunctional X r) (ha : OriginalRationalCocycle X r a) :
    originalRationalDelta X r a = 0 := LinearMap.ext ha

theorem originalRawCupAt_zero_left (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (b : RationalFunctional X c.1.2) : originalRawCupAt X r c 0 b = 0 :=
  map_zero (originalRawCupAt_leftLinear X r c b)

theorem originalRawCupAt_zero_right (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) : originalRawCupAt X r c a 0 = 0 :=
  map_zero (originalRawCupAt_rightLinear X r c a)

theorem originalRawCupAt_boundary_left (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (hb : OriginalRationalCocycle X c.1.2 b) :
    originalRawCupAt X (r+1) (leftSourceIndex c) (originalRationalDelta X c.1.1 a) b =
      originalRationalDelta X r (originalRawCupAt X r c a b) := by
  have h := originalRawCupAt_leibniz X r c a b
  have hz : originalRationalDelta X c.1.2 b = 0 := originalDelta_eq_zero_of_cocycle X c.1.2 b hb
  have hv := originalRawCupAt_zero_right X (r+1) (rightSourceIndex c) a
  let L : RationalFunctional X (r+1) :=
    originalRawCupAt X (r+1) (leftSourceIndex c) (originalRationalDelta X c.1.1 a) b
  let e : ℤ := (-1)^c.1.1
  have hr : originalRawCupAt X (r+1) (rightSourceIndex c) a
      (originalRationalDelta X c.1.2 b) = 0 :=
    (congrArg (fun k : RationalFunctional X (c.1.2+1) =>
      originalRawCupAt X (r+1) (rightSourceIndex c) a k) hz).trans hv
  symm
  calc
    _ = L + e • originalRawCupAt X (r+1) (rightSourceIndex c) a
        (originalRationalDelta X c.1.2 b) := h
    _ = L + e • 0 :=
      congrArg (fun R : RationalFunctional X (r+1) => L + e • R) hr
    _ = L := by simp

private theorem koszul_square (d : ℕ) : ((-1 : ℤ)^d) * ((-1 : ℤ)^d) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem originalRawCupAt_boundary_right (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) :
    originalRawCupAt X (r+1) (rightSourceIndex c) a (originalRationalDelta X c.1.2 b) =
      ((-1 : ℤ)^c.1.1) • originalRationalDelta X r (originalRawCupAt X r c a b) := by
  have h := originalRawCupAt_leibniz X r c a b
  have hz : originalRationalDelta X c.1.1 a = 0 := originalDelta_eq_zero_of_cocycle X c.1.1 a ha
  have hv := originalRawCupAt_zero_left X (r+1) (leftSourceIndex c) b
  let R : RationalFunctional X (r+1) :=
    originalRawCupAt X (r+1) (rightSourceIndex c) a (originalRationalDelta X c.1.2 b)
  let e : ℤ := (-1)^c.1.1
  have hl : originalRawCupAt X (r+1) (leftSourceIndex c)
      (originalRationalDelta X c.1.1 a) b = 0 :=
    (congrArg (fun k : RationalFunctional X (c.1.1+1) =>
      originalRawCupAt X (r+1) (leftSourceIndex c) k b) hz).trans hv
  have hD : originalRationalDelta X r (originalRawCupAt X r c a b) = e • R := by
    calc
      _ = originalRawCupAt X (r+1) (leftSourceIndex c)
          (originalRationalDelta X c.1.1 a) b + e • R := h
      _ = 0 + e • R :=
        congrArg (fun L : RationalFunctional X (r+1) => L + e • R) hl
      _ = e • R := zero_add _
  change R = e • originalRationalDelta X r (originalRawCupAt X r c a b)
  calc
    R = (1 : ℤ) • R := (one_zsmul _).symm
    _ = (e * e) • R := congrArg (fun i : ℤ => i • R) (koszul_square c.1.1).symm
    _ = e • (e • R) := mul_smul e e R
    _ = e • originalRationalDelta X r (originalRawCupAt X r c a b) :=
      congrArg (fun P : RationalFunctional X (r+1) => e • P) hD.symm

theorem originalRawCupAt_cocycle (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalRationalCocycle X c.1.2 b) :
    OriginalRationalCocycle X r (originalRawCupAt X r c a b) := by
  have h := originalRawCupAt_leibniz X r c a b
  have hl := originalDelta_eq_zero_of_cocycle X c.1.1 a ha
  have hr := originalDelta_eq_zero_of_cocycle X c.1.2 b hb
  have hL := originalRawCupAt_zero_left X (r+1) (leftSourceIndex c) b
  have hR := originalRawCupAt_zero_right X (r+1) (rightSourceIndex c) a
  let e : ℤ := (-1)^c.1.1
  have h₁ : originalRawCupAt X (r+1) (leftSourceIndex c)
      (originalRationalDelta X c.1.1 a) b = 0 :=
    (congrArg (fun k : RationalFunctional X (c.1.1+1) =>
      originalRawCupAt X (r+1) (leftSourceIndex c) k b) hl).trans hL
  have h₂ : originalRawCupAt X (r+1) (rightSourceIndex c) a
      (originalRationalDelta X c.1.2 b) = 0 :=
    (congrArg (fun k : RationalFunctional X (c.1.2+1) =>
      originalRawCupAt X (r+1) (rightSourceIndex c) a k) hr).trans hR
  have hD : originalRationalDelta X r (originalRawCupAt X r c a b) = 0 := by
    calc
      _ = originalRawCupAt X (r+1) (leftSourceIndex c)
          (originalRationalDelta X c.1.1 a) b +
          e • originalRawCupAt X (r+1) (rightSourceIndex c) a
          (originalRationalDelta X c.1.2 b) := h
      _ = 0 + e • (0 : RationalFunctional X (r+1)) :=
        congrArg₂ (fun L R : RationalFunctional X (r+1) => L + e • R) h₁ h₂
      _ = 0 := by simp
  intro z
  exact congrArg (fun F : RationalFunctional X (r+1) => F z) hD

#print axioms originalDelta_eq_zero_of_cocycle
#print axioms originalRawCupAt_boundary_left
#print axioms originalRawCupAt_boundary_right
#print axioms originalRawCupAt_cocycle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
