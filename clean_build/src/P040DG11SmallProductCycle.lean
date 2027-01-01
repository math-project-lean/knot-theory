import P040DG11SmallProductSupport
import P040DG11ShuffleBoundary

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW PD03Reentry1024

/-- Exactness of the original relative quotient lifts the actual boundary
of a literal relative cycle to its actual supporting subspace. -/
theorem relative_boundary_supported (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (c : (awQChains X).X (n+1))
    (hc : (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ A).f (n+1)).hom c) = 0) :
    ∃ u, ((originalChainPush (originalSubspaceInclusion X A)).f n).hom u =
      ((awQChains X).d (n+1) n).hom c := by
  have h := ConcreteCategory.congr_hom ((qSubsetπ A).comm (n+1) n) c
  change (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ A).f (n+1)).hom c) =
    ((qSubsetπ A).f n).hom (((awQChains X).d (n+1) n).hom c) at h
  exact PD04.actual_q_rel_zero A n _ (h.symm.trans hc)

/-- The actual shuffle of two original relative 2-cycles is closed in
the original small product support quotient; no product-cycle premise. -/
theorem shuffle_small_cycle_22 (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom
      (((qSubsetπ A).f 2).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom
      (((qSubsetπ B).f 2).hom d) = 0) :
    (((unionSmallPair Z U V).chainComplex coeff).d 4 3).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 4).hom
        (((originalChainPush F).f 4).hom
          (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)))) = 0 := by
  obtain ⟨u,hu⟩ := relative_boundary_supported X A 1 c hc
  obtain ⟨v,hv⟩ := relative_boundary_supported Y B 1 d hd
  have hπ := ConcreteCategory.congr_hom (((unionSmallPair Z U V).chainComplexπ coeff).comm 4 3)
    (((originalChainPush F).f 4).hom (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)))
  change (((unionSmallPair Z U V).chainComplex coeff).d 4 3).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 4).hom _) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 3).hom
      (((awQChains Z).d 4 3).hom _) at hπ
  rw [hπ]
  have hF := ConcreteCategory.congr_hom ((originalChainPush F).comm 4 3)
    (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d))
  change ((awQChains Z).d 4 3).hom (((originalChainPush F).f 4).hom _) =
    ((originalChainPush F).f 3).hom
      (((awQChains (actualProduct X Y)).d 4 3).hom _) at hF
  rw [hF,shuffle_boundary_22,←hu,←hv]
  simp only [map_add,map_zsmul]
  rw [shuffle_small_left_zero X Y Z A U V F insideL 1 2 u d,
      shuffle_small_right_zero X Y Z B U V F insideR 2 1 c v]
  simp

/-- The actual shuffle of two original relative 4-cycles is closed in
the original small product support quotient; no product-cycle premise. -/
theorem shuffle_small_cycle_44 (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : (((qSubsetPair A).chainComplex coeff).d 4 3).hom
      (((qSubsetπ A).f 4).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 4 3).hom
      (((qSubsetπ B).f 4).hom d) = 0) :
    (((unionSmallPair Z U V).chainComplex coeff).d 8 7).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 8).hom
        (((originalChainPush F).f 8).hom
          (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d)))) = 0 := by
  obtain ⟨u,hu⟩ := relative_boundary_supported X A 3 c hc
  obtain ⟨v,hv⟩ := relative_boundary_supported Y B 3 d hd
  have hπ := ConcreteCategory.congr_hom (((unionSmallPair Z U V).chainComplexπ coeff).comm 8 7)
    (((originalChainPush F).f 8).hom (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d)))
  change (((unionSmallPair Z U V).chainComplex coeff).d 8 7).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 8).hom _) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 7).hom
      (((awQChains Z).d 8 7).hom _) at hπ
  rw [hπ]
  have hF := ConcreteCategory.congr_hom ((originalChainPush F).comm 8 7)
    (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d))
  change ((awQChains Z).d 8 7).hom (((originalChainPush F).f 8).hom _) =
    ((originalChainPush F).f 7).hom
      (((awQChains (actualProduct X Y)).d 8 7).hom _) at hF
  rw [hF,shuffle_boundary_44,←hu,←hv]
  simp only [map_add,map_zsmul]
  rw [shuffle_small_left_zero X Y Z A U V F insideL 3 4 u d,
      shuffle_small_right_zero X Y Z B U V F insideR 4 3 c v]
  simp

#print axioms shuffle_small_cycle_44
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
