import TE03PureShuffleTotalCommute
import P040DG11RationalCup

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW

/-- The actual signed product differential on every positive bidegree,
retaining explicit degree identifications until specialization. -/
theorem shuffle_boundary_at_grade (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y (p+1) (q+1)) :
    (awQChains (actualProduct X Y)).d (p+q+2) (p+q+1)
      (shuffleBidegreeAtGrade X Y (p+q+2) ⟨(p+1,q+1),by omega⟩ z) =
      shuffleBidegreeAtGrade X Y (p+q+1) ⟨(p,q+1),rfl⟩ (leftTensorBoundary X Y p (q+1) z) +
      ((-1:ℤ)^(p+1)) • shuffleBidegreeAtGrade X Y (p+q+1) ⟨(p+1,q),by omega⟩
        (rightTensorBoundary X Y (p+1) q z) := by
  have h := ConcreteCategory.congr_hom (shuffleTotalMap_commutes X Y (p+q+1))
    (awTotalInclusion X Y (p+q+2) ⟨(p+1,q+1),by omega⟩ z)
  change (awQChains (actualProduct X Y)).d (p+q+2) (p+q+1)
      (shuffleTotalMap X Y (p+q+2) (awTotalInclusion X Y (p+q+2) ⟨(p+1,q+1),by omega⟩ z)) =
    shuffleTotalMap X Y (p+q+1)
      (awTotalBoundary X Y (p+q+1) (awTotalInclusion X Y (p+q+2) ⟨(p+1,q+1),by omega⟩ z)) at h
  rw [awTotalBoundary_inclusion_both,map_add,map_zsmul] at h
  have hs := shuffleTotalMap_lof X Y (p+q+2) ⟨(p+1,q+1),by omega⟩ z
  have hl := shuffleTotalMap_lof X Y (p+q+1) ⟨(p,q+1),rfl⟩ (leftTensorBoundary X Y p (q+1) z)
  have hr := shuffleTotalMap_lof X Y (p+q+1) ⟨(p+1,q),by omega⟩ (rightTensorBoundary X Y (p+1) q z)
  exact (congrArg (fun v => (awQChains (actualProduct X Y)).d (p+q+2) (p+q+1) v) hs.symm).trans
    (h.trans (congrArg₂ (fun a b => a + ((-1:ℤ)^(p+1)) • b) hl hr))

/-- Literal (2,2) differential, including the original Koszul sign. -/
theorem shuffle_boundary_22 (X Y : TopCat.{0})
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2) :
    (awQChains (actualProduct X Y)).d 4 3
      (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)) =
      actualShuffleBidegree X Y 1 2 (((awQChains X).d 2 1 c) ⊗ₜ[ℚ] d) +
      ((-1:ℤ)^2) • actualShuffleBidegree X Y 2 1 (c ⊗ₜ[ℚ] ((awQChains Y).d 2 1 d)) := by
  have h := shuffle_boundary_at_grade X Y 1 1 (c ⊗ₜ[ℚ] d)
  rw [shuffleBidegreeAtGrade_canonical X Y 2 2,
    shuffleBidegreeAtGrade_canonical X Y 1 2,
    shuffleBidegreeAtGrade_canonical X Y 2 1] at h
  exact h

/-- Literal (3,2) differential, including the original Koszul sign. -/
theorem shuffle_boundary_32 (X Y : TopCat.{0})
    (c : (awQChains X).X 3) (d : (awQChains Y).X 2) :
    (awQChains (actualProduct X Y)).d 5 4
      (actualShuffleBidegree X Y 3 2 (c ⊗ₜ[ℚ] d)) =
      actualShuffleBidegree X Y 2 2 (((awQChains X).d 3 2 c) ⊗ₜ[ℚ] d) +
      ((-1:ℤ)^3) • actualShuffleBidegree X Y 3 1 (c ⊗ₜ[ℚ] ((awQChains Y).d 2 1 d)) := by
  have h := shuffle_boundary_at_grade X Y 2 1 (c ⊗ₜ[ℚ] d)
  rw [shuffleBidegreeAtGrade_canonical X Y 3 2,
    shuffleBidegreeAtGrade_canonical X Y 2 2,
    shuffleBidegreeAtGrade_canonical X Y 3 1] at h
  exact h

/-- Literal (2,3) differential, including the original Koszul sign. -/
theorem shuffle_boundary_23 (X Y : TopCat.{0})
    (c : (awQChains X).X 2) (d : (awQChains Y).X 3) :
    (awQChains (actualProduct X Y)).d 5 4
      (actualShuffleBidegree X Y 2 3 (c ⊗ₜ[ℚ] d)) =
      actualShuffleBidegree X Y 1 3 (((awQChains X).d 2 1 c) ⊗ₜ[ℚ] d) +
      ((-1:ℤ)^2) • actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] ((awQChains Y).d 3 2 d)) := by
  have h := shuffle_boundary_at_grade X Y 1 2 (c ⊗ₜ[ℚ] d)
  rw [shuffleBidegreeAtGrade_canonical X Y 2 3,
    shuffleBidegreeAtGrade_canonical X Y 1 3,
    shuffleBidegreeAtGrade_canonical X Y 2 2] at h
  exact h

/-- Literal (4,4) differential, including the original Koszul sign. -/
theorem shuffle_boundary_44 (X Y : TopCat.{0})
    (c : (awQChains X).X 4) (d : (awQChains Y).X 4) :
    (awQChains (actualProduct X Y)).d 8 7
      (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d)) =
      actualShuffleBidegree X Y 3 4 (((awQChains X).d 4 3 c) ⊗ₜ[ℚ] d) +
      ((-1:ℤ)^4) • actualShuffleBidegree X Y 4 3 (c ⊗ₜ[ℚ] ((awQChains Y).d 4 3 d)) := by
  have h := shuffle_boundary_at_grade X Y 3 3 (c ⊗ₜ[ℚ] d)
  rw [shuffleBidegreeAtGrade_canonical X Y 4 4,
    shuffleBidegreeAtGrade_canonical X Y 3 4,
    shuffleBidegreeAtGrade_canonical X Y 4 3] at h
  exact h

/-- Literal (5,4) differential, including the original Koszul sign. -/
theorem shuffle_boundary_54 (X Y : TopCat.{0})
    (c : (awQChains X).X 5) (d : (awQChains Y).X 4) :
    (awQChains (actualProduct X Y)).d 9 8
      (actualShuffleBidegree X Y 5 4 (c ⊗ₜ[ℚ] d)) =
      actualShuffleBidegree X Y 4 4 (((awQChains X).d 5 4 c) ⊗ₜ[ℚ] d) +
      ((-1:ℤ)^5) • actualShuffleBidegree X Y 5 3 (c ⊗ₜ[ℚ] ((awQChains Y).d 4 3 d)) := by
  have h := shuffle_boundary_at_grade X Y 4 3 (c ⊗ₜ[ℚ] d)
  rw [shuffleBidegreeAtGrade_canonical X Y 5 4,
    shuffleBidegreeAtGrade_canonical X Y 4 4,
    shuffleBidegreeAtGrade_canonical X Y 5 3] at h
  exact h

/-- Literal (4,5) differential, including the original Koszul sign. -/
theorem shuffle_boundary_45 (X Y : TopCat.{0})
    (c : (awQChains X).X 4) (d : (awQChains Y).X 5) :
    (awQChains (actualProduct X Y)).d 9 8
      (actualShuffleBidegree X Y 4 5 (c ⊗ₜ[ℚ] d)) =
      actualShuffleBidegree X Y 3 5 (((awQChains X).d 4 3 c) ⊗ₜ[ℚ] d) +
      ((-1:ℤ)^4) • actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] ((awQChains Y).d 5 4 d)) := by
  have h := shuffle_boundary_at_grade X Y 3 4 (c ⊗ₜ[ℚ] d)
  rw [shuffleBidegreeAtGrade_canonical X Y 4 5,
    shuffleBidegreeAtGrade_canonical X Y 3 5,
    shuffleBidegreeAtGrade_canonical X Y 4 4] at h
  exact h

#print axioms shuffle_boundary_44
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
