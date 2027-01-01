import P032TE05TensorAlgebra

/-! Constructed homology tensor contraction. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped DirectSum TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

private theorem tensorH_zero_eq (X Y : TopCat.{0}) :
    homologyTensorHAdj X Y 0 ≫ awTotalBoundary X Y 0 =
      𝟙 (awTotal X Y 0) - homologyTensorPTotal X Y 0 := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext ℚ
  intro c
  apply TensorProduct.ext'
  intro u v
  rcases c with ⟨⟨p,q⟩, h⟩
  change p + q = 0 at h
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst p
  subst q
  exact homologyTensorH_zero_pure X Y u v

private theorem tensorH_succ_eq (X Y : TopCat.{0}) (n : ℕ) :
    awTotalBoundary X Y n ≫ homologyTensorHAdj X Y n +
      homologyTensorHAdj X Y (n + 1) ≫ awTotalBoundary X Y (n + 1) =
        𝟙 (awTotal X Y (n + 1)) - homologyTensorPTotal X Y (n + 1) := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext ℚ
  intro c
  apply TensorProduct.ext'
  intro u v
  exact homologyTensorH_succ_pure X Y n c.1.1 c.1.2 c.property u v

def homologyTensorH (X Y : TopCat.{0}) (i j : ℕ) :
    (awTotalComplex X Y).X i ⟶ (awTotalComplex X Y).X j :=
  if h : i + 1 = j then
    homologyTensorHAdj X Y i ≫ eqToHom (congrArg (awTotalComplex X Y).X h)
  else 0

@[simp] theorem homologyTensorH_succ (X Y : TopCat.{0}) (i : ℕ) :
    homologyTensorH X Y i (i + 1) = homologyTensorHAdj X Y i := by
  rw [homologyTensorH, dif_pos rfl]
  change homologyTensorHAdj X Y i ≫ 𝟙 (awTotal X Y (i + 1)) = _
  exact Category.comp_id _

def homologyTensorProjectionHomotopy (X Y : TopCat.{0}) :
    Homotopy (𝟙 (awTotalComplex X Y)) (homologyTensorP X Y) where
  hom := homologyTensorH X Y
  zero i j h := by simp [homologyTensorH, show i + 1 ≠ j from h]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
        homologyTensorH_succ, awTotalComplex_d]
      exact sub_eq_iff_eq_add.mp (tensorH_zero_eq X Y).symm
    | succ i =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
        homologyTensorH_succ, homologyTensorH_succ, awTotalComplex_d, awTotalComplex_d]
      exact sub_eq_iff_eq_add.mp (tensorH_succ_eq X Y i).symm

theorem homologyTensorContraction_succ (X Y : TopCat.{0}) (n : ℕ) (z : awTotal X Y (n+1)) :
    homologyTensorHAdj X Y n (awTotalBoundary X Y n z) +
      awTotalBoundary X Y (n+1) (homologyTensorHAdj X Y (n+1) z) =
        z - homologyTensorPTotal X Y (n+1) z :=
  congrArg (fun M : awTotal X Y (n+1) ⟶ awTotal X Y (n+1) => M z)
    (tensorH_succ_eq X Y n)

#print axioms homologyTensorProjectionHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
