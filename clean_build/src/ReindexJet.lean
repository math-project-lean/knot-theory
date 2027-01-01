import DiagonalBundle

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 900000

open scoped BigOperators

namespace Knot036.Gaussian

variable {I J : Type*}

def Jet.rename (K : Jet J) (e : I ≃ J) : Jet I where
  second r i j k l := K.second r (e i) (e j) k l
  first r i j k := K.first r (e i) (e j) k
  potential r i j := K.potential r (e i) (e j)

def renameMatrix (e : I ≃ J) (U : ℕ → KernelMatrix J) (m : ℕ) : KernelMatrix I :=
  fun i j => U m (e i) (e j)

variable [Fintype I] [Fintype J]

private theorem correct_rename (K : Jet J) (e : I ≃ J) (r : ℕ) (p : J → Poly) (i : I) :
    (K.rename e).correct r (fun j => p (e j)) i = K.correct r p (e i) := by
  unfold Jet.correct
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem matrixSolved.rename [DecidableEq I] [DecidableEq J]
    {K : Jet J} {a : ℝ} {U : ℕ → KernelMatrix J}
    (h : matrixSolved K.correct a U) (e : I ≃ J) :
    matrixSolved (K.rename e).correct a (renameMatrix e U) := by
  intro j
  constructor
  · funext i
    have hInit : U 0 (e i) (e j) = MvPolynomial.C (if e i = e j then a else 0) :=
      congrFun (h (e j)).1 (e i)
    change U 0 (e i) (e j) = MvPolynomial.C (if i = j then a else 0)
    simpa only [e.injective.eq_iff] using hInit
  · intro m hm
    funext i
    have hStep := congrFun ((h (e j)).2 m hm) (e i)
    have hSum :
        (∑ k ∈ Finset.range m, (K.rename e).correct (m - k - 1) (fun l => U k (e l) (e j)) i) =
          ∑ k ∈ Finset.range m, K.correct (m - k - 1) (fun l => U k l (e j)) (e i) :=
      Finset.sum_congr rfl (fun k _ => correct_rename K e _ (fun l => U k l (e j)) i)
    simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, vectorTransport, renameMatrix] at hStep ⊢
    exact (congrArg (fun z => transport m (U m (e i) (e j)) + z) hSum).trans hStep

theorem diagonal_rename (e : I ≃ J) (U : ℕ → KernelMatrix J) (m : ℕ) :
    diagonalCoeff (renameMatrix e U) m = diagonalCoeff U m := by
  unfold diagonalCoeff
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem smoothJet_rename (e : I ≃ J)
    (A : J → J → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (B : J → J → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (C : J → J → (Fin 4 → ℝ) → ℝ) :
    (smoothJet A B C).rename e =
      smoothJet (fun i j => A (e i) (e j)) (fun i j => B (e i) (e j)) (fun i j => C (e i) (e j)) :=
  rfl

#print axioms Jet.rename
#print axioms renameMatrix
#print axioms matrixSolved.rename
#print axioms diagonal_rename
#print axioms smoothJet_rename

end Knot036.Gaussian
