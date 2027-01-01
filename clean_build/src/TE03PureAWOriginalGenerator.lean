import TE03PureAWFaces
import KnotHolonomy.Topology.SingularLoopClass
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

abbrev originalSimplex (X : TopCat.{0}) (n : ℕ) :=
  (TopCat.toSSet.obj X) _⦋n⦌

/-- A restriction of an actual singular simplex, reinserted as the basis
generator of the original unnormalized rational singular chains. -/
def originalFaceGenerator (X : TopCat.{0}) {r n : ℕ}
    (s : originalSimplex X n) (f : ⦋r⦌ ⟶ ⦋n⦌) :
    (chainComplexQ X).X r :=
  ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient)
    ((TopCat.toSSet.obj X).map f.op s)) (ULift.up (1 : ℚ))

def originalFaceTensor (X Y : TopCat.{0}) {r t n : ℕ}
    (s : originalSimplex X n) (u : originalSimplex Y n)
    (a : ⦋r⦌ ⟶ ⦋n⦌) (b : ⦋t⦌ ⟶ ⦋n⦌) :
    TensorProduct ℚ ((chainComplexQ X).X r) ((chainComplexQ Y).X t) :=
  originalFaceGenerator X s a ⊗ₜ[ℚ] originalFaceGenerator Y u b

private theorem finiteSplice {V : Type*} [AddCommGroup V] (p q : ℕ)
    (I : Fin (p+q+2) → V) (L : Fin (p+2) → V) (R : Fin (q+2) → V)
    (hl : ∀ i : Fin (p+1), I ⟨i.val,by omega⟩ = L i.castSucc)
    (hr : ∀ i : Fin (q+1), I ⟨p+1+i.val,by omega⟩ = R i.succ)
    (hj : L (Fin.last (p+1)) = R 0) :
    (∑ i, ((-1:ℤ)^i.val) • I i) =
    (∑ i, ((-1:ℤ)^i.val) • L i) + ((-1:ℤ)^p) • (∑ i, ((-1:ℤ)^i.val) • R i) := by
  have e : p+q+2=(p+1)+(q+1) := by omega
  have hs : (∑ i, ((-1:ℤ)^i.val) • I i) =
      ∑ i : Fin ((p+1)+(q+1)), ((-1:ℤ)^i.val) • I ⟨i.val,by omega⟩ := by
    apply Fintype.sum_equiv (finCongr e)
    intro i
    rfl
  rw [hs,Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,hl,hr]
  rw [Fin.sum_univ_castSucc (fun i : Fin (p+2) => ((-1:ℤ)^i.val) • L i)]
  rw [Fin.sum_univ_succ (fun i : Fin (q+2) => ((-1:ℤ)^i.val) • R i)]
  simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ,pow_zero,one_smul,hj,smul_add]
  have ht : (∑ i : Fin (q+1), ((-1:ℤ)^(p+1+i.val)) • R i.succ) =
      ((-1:ℤ)^p) • ∑ i : Fin (q+1), ((-1:ℤ)^(i.val+1)) • R i.succ := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul,←pow_add]
    congr 2
    omega
  rw [ht]
  simp only [pow_succ,mul_neg_one,neg_smul]
  abel

/-- Generator-level AW boundary comparison in bidegree (p,q), on actual
rational singular chain tensor factors. The two input simplices may be
the projections of any single genuine product simplex; no normalization
or restriction to nondegenerate simplices enters the proof. -/
theorem originalGeneratorSplice (X Y : TopCat.{0}) (p q : ℕ)
    (s : originalSimplex X (p+q+1)) (u : originalSimplex Y (p+q+1)) :
    (∑ i : Fin (p+q+2), ((-1:ℤ)^i.val) •
      originalFaceTensor X Y s u
        (awFront p q ≫ SimplexCategory.δ i) (awBack p q ≫ SimplexCategory.δ i)) =
    (∑ i : Fin (p+2), ((-1:ℤ)^i.val) •
      originalFaceTensor X Y s u
        (SimplexCategory.δ i ≫ raisedFront p q) (raisedBack p q)) +
    ((-1:ℤ)^p) • (∑ i : Fin (q+2), ((-1:ℤ)^i.val) •
      originalFaceTensor X Y s u
        (awFront p (q+1)) (SimplexCategory.δ i ≫ awBack p (q+1))) := by
  apply finiteSplice p q
  · intro i
    rw [low_front,low_back]
  · intro i
    rw [high_front,high_back]
  · rw [junction_front,junction_back]

#print axioms originalGeneratorSplice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
