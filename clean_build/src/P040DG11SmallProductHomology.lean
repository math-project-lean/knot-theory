import P040DG11SmallProductCycle
import P040DG11RelativeRepresentatives

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW PD03Reentry1024

def smallShuffleClass22 (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom
      (((qSubsetπ A).f 2).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom
      (((qSubsetπ B).f 2).hom d) = 0) :
    ((unionSmallPair Z U V).chainComplex coeff).homology 4 :=
  (((unionSmallPair Z U V).chainComplex coeff).homologyπ 4).hom
    (((unionSmallPair Z U V).chainComplex coeff).moduleCatCyclesMk
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 4).hom
        (((originalChainPush F).f 4).hom
          (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)))) 3 (by simp)
      (shuffle_small_cycle_22 X Y Z A B U V F insideL insideR c d hc hd))

 theorem shuffle_small_boundary_left22 (X Y Z : TopCat.{0}) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (u : (awQChains X).X 3) (d : (awQChains Y).X 2)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom
      (((qSubsetπ B).f 2).hom d) = 0) :
    (((unionSmallPair Z U V).chainComplex coeff).d 5 4).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 5).hom
        (((originalChainPush F).f 5).hom
          (actualShuffleBidegree X Y 3 2 (u ⊗ₜ[ℚ] d)))) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 4).hom
      (((originalChainPush F).f 4).hom
        (actualShuffleBidegree X Y 2 2 ((((awQChains X).d 3 2).hom u) ⊗ₜ[ℚ] d))) := by
  obtain ⟨v,hv⟩ := relative_boundary_supported Y B 1 d hd
  have hπ := ConcreteCategory.congr_hom (((unionSmallPair Z U V).chainComplexπ coeff).comm 5 4)
    (((originalChainPush F).f 5).hom (actualShuffleBidegree X Y 3 2 (u ⊗ₜ[ℚ] d)))
  change (((unionSmallPair Z U V).chainComplex coeff).d 5 4).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 5).hom _) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 4).hom
      (((awQChains Z).d 5 4).hom _) at hπ
  rw [hπ]
  have hF := ConcreteCategory.congr_hom ((originalChainPush F).comm 5 4)
    (actualShuffleBidegree X Y 3 2 (u ⊗ₜ[ℚ] d))
  change ((awQChains Z).d 5 4).hom (((originalChainPush F).f 5).hom _) =
    ((originalChainPush F).f 4).hom
      (((awQChains (actualProduct X Y)).d 5 4).hom _) at hF
  rw [hF,shuffle_boundary_32,←hv]
  simp only [map_add,map_zsmul]
  rw [shuffle_small_right_zero X Y Z B U V F insideR 3 1 u v]
  simp

 theorem shuffle_small_boundary_right22 (X Y Z : TopCat.{0}) (A : Set X)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (c : (awQChains X).X 2) (v : (awQChains Y).X 3)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom
      (((qSubsetπ A).f 2).hom c) = 0) :
    (((unionSmallPair Z U V).chainComplex coeff).d 5 4).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 5).hom
        (((originalChainPush F).f 5).hom
          (actualShuffleBidegree X Y 2 3 (c ⊗ₜ[ℚ] v)))) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 4).hom
      (((originalChainPush F).f 4).hom
        (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] (((awQChains Y).d 3 2).hom v)))) := by
  obtain ⟨u,hu⟩ := relative_boundary_supported X A 1 c hc
  have hπ := ConcreteCategory.congr_hom (((unionSmallPair Z U V).chainComplexπ coeff).comm 5 4)
    (((originalChainPush F).f 5).hom (actualShuffleBidegree X Y 2 3 (c ⊗ₜ[ℚ] v)))
  change (((unionSmallPair Z U V).chainComplex coeff).d 5 4).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 5).hom _) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 4).hom
      (((awQChains Z).d 5 4).hom _) at hπ
  rw [hπ]
  have hF := ConcreteCategory.congr_hom ((originalChainPush F).comm 5 4)
    (actualShuffleBidegree X Y 2 3 (c ⊗ₜ[ℚ] v))
  change ((awQChains Z).d 5 4).hom (((originalChainPush F).f 5).hom _) =
    ((originalChainPush F).f 4).hom
      (((awQChains (actualProduct X Y)).d 5 4).hom _) at hF
  rw [hF,shuffle_boundary_23,←hu]
  simp only [map_add,map_zsmul]
  rw [shuffle_small_left_zero X Y Z A U V F insideL 1 3 u v]
  simp

/-- A change of the first literal relative representative by an actual
relative boundary does not change the actual small shuffle class. -/
theorem smallShuffleClass22_left (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c c' : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom (((qSubsetπ A).f 2).hom c) = 0)
    (hc' : (((qSubsetPair A).chainComplex coeff).d 2 1).hom (((qSubsetπ A).f 2).hom c') = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom (((qSubsetπ B).f 2).hom d) = 0)
    (same : quotientCycleClass X A 1 c hc = quotientCycleClass X A 1 c' hc') :
    smallShuffleClass22 X Y Z A B U V F insideL insideR c d hc hd =
    smallShuffleClass22 X Y Z A B U V F insideL insideR c' d hc' hd := by
  obtain ⟨u,v,hu⟩ := relative_representatives_difference X A 1 c c' hc hc' same
  apply (((unionSmallPair Z U V).chainComplex coeff).moduleCat_homologyπ_eq_iff
    (n:=4) (m:=5) (by simp) _ _).mpr
  refine ⟨(((unionSmallPair Z U V).chainComplexπ coeff).f 5).hom
    (((originalChainPush F).f 5).hom (actualShuffleBidegree X Y 3 2 (u ⊗ₜ[ℚ] d))),?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [shuffle_small_boundary_left22 X Y Z B U V F insideR u d hd]
  have he := congrArg (fun t => (((unionSmallPair Z U V).chainComplexπ coeff).f 4).hom
    (((originalChainPush F).f 4).hom (actualShuffleBidegree X Y 2 2 (t ⊗ₜ[ℚ] d)))) hu
  simp only [TensorProduct.sub_tmul,TensorProduct.add_tmul,map_sub,map_add] at he
  rw [shuffle_small_left_zero X Y Z A U V F insideL 2 2 v d,add_zero] at he
  exact he.symm

/-- The corresponding invariance in the second actual relative factor. -/
theorem smallShuffleClass22_right (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c : (awQChains X).X 2) (d d' : (awQChains Y).X 2)
    (hc : (((qSubsetPair A).chainComplex coeff).d 2 1).hom (((qSubsetπ A).f 2).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 2 1).hom (((qSubsetπ B).f 2).hom d) = 0)
    (hd' : (((qSubsetPair B).chainComplex coeff).d 2 1).hom (((qSubsetπ B).f 2).hom d') = 0)
    (same : quotientCycleClass Y B 1 d hd = quotientCycleClass Y B 1 d' hd') :
    smallShuffleClass22 X Y Z A B U V F insideL insideR c d hc hd =
    smallShuffleClass22 X Y Z A B U V F insideL insideR c d' hc hd' := by
  obtain ⟨u,v,hu⟩ := relative_representatives_difference Y B 1 d d' hd hd' same
  apply (((unionSmallPair Z U V).chainComplex coeff).moduleCat_homologyπ_eq_iff
    (n:=4) (m:=5) (by simp) _ _).mpr
  refine ⟨(((unionSmallPair Z U V).chainComplexπ coeff).f 5).hom
    (((originalChainPush F).f 5).hom (actualShuffleBidegree X Y 2 3 (c ⊗ₜ[ℚ] u))),?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [shuffle_small_boundary_right22 X Y Z A U V F insideL c u hc]
  have he := congrArg (fun t => (((unionSmallPair Z U V).chainComplexπ coeff).f 4).hom
    (((originalChainPush F).f 4).hom (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] t)))) hu
  simp only [TensorProduct.tmul_sub,TensorProduct.tmul_add,map_sub,map_add] at he
  rw [shuffle_small_right_zero X Y Z B U V F insideR 2 2 c v,add_zero] at he
  exact he.symm

def smallShuffleClass44 (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : (((qSubsetPair A).chainComplex coeff).d 4 3).hom
      (((qSubsetπ A).f 4).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 4 3).hom
      (((qSubsetπ B).f 4).hom d) = 0) :
    ((unionSmallPair Z U V).chainComplex coeff).homology 8 :=
  (((unionSmallPair Z U V).chainComplex coeff).homologyπ 8).hom
    (((unionSmallPair Z U V).chainComplex coeff).moduleCatCyclesMk
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 8).hom
        (((originalChainPush F).f 8).hom
          (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d)))) 7 (by simp)
      (shuffle_small_cycle_44 X Y Z A B U V F insideL insideR c d hc hd))

 theorem shuffle_small_boundary_left44 (X Y Z : TopCat.{0}) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (u : (awQChains X).X 5) (d : (awQChains Y).X 4)
    (hd : (((qSubsetPair B).chainComplex coeff).d 4 3).hom
      (((qSubsetπ B).f 4).hom d) = 0) :
    (((unionSmallPair Z U V).chainComplex coeff).d 9 8).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 9).hom
        (((originalChainPush F).f 9).hom
          (actualShuffleBidegree X Y 5 4 (u ⊗ₜ[ℚ] d)))) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 8).hom
      (((originalChainPush F).f 8).hom
        (actualShuffleBidegree X Y 4 4 ((((awQChains X).d 5 4).hom u) ⊗ₜ[ℚ] d))) := by
  obtain ⟨v,hv⟩ := relative_boundary_supported Y B 3 d hd
  have hπ := ConcreteCategory.congr_hom (((unionSmallPair Z U V).chainComplexπ coeff).comm 9 8)
    (((originalChainPush F).f 9).hom (actualShuffleBidegree X Y 5 4 (u ⊗ₜ[ℚ] d)))
  change (((unionSmallPair Z U V).chainComplex coeff).d 9 8).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 9).hom _) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 8).hom
      (((awQChains Z).d 9 8).hom _) at hπ
  rw [hπ]
  have hF := ConcreteCategory.congr_hom ((originalChainPush F).comm 9 8)
    (actualShuffleBidegree X Y 5 4 (u ⊗ₜ[ℚ] d))
  change ((awQChains Z).d 9 8).hom (((originalChainPush F).f 9).hom _) =
    ((originalChainPush F).f 8).hom
      (((awQChains (actualProduct X Y)).d 9 8).hom _) at hF
  rw [hF,shuffle_boundary_54,←hv]
  simp only [map_add,map_zsmul]
  rw [shuffle_small_right_zero X Y Z B U V F insideR 5 3 u v]
  simp

 theorem shuffle_small_boundary_right44 (X Y Z : TopCat.{0}) (A : Set X)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (c : (awQChains X).X 4) (v : (awQChains Y).X 5)
    (hc : (((qSubsetPair A).chainComplex coeff).d 4 3).hom
      (((qSubsetπ A).f 4).hom c) = 0) :
    (((unionSmallPair Z U V).chainComplex coeff).d 9 8).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 9).hom
        (((originalChainPush F).f 9).hom
          (actualShuffleBidegree X Y 4 5 (c ⊗ₜ[ℚ] v)))) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 8).hom
      (((originalChainPush F).f 8).hom
        (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] (((awQChains Y).d 5 4).hom v)))) := by
  obtain ⟨u,hu⟩ := relative_boundary_supported X A 3 c hc
  have hπ := ConcreteCategory.congr_hom (((unionSmallPair Z U V).chainComplexπ coeff).comm 9 8)
    (((originalChainPush F).f 9).hom (actualShuffleBidegree X Y 4 5 (c ⊗ₜ[ℚ] v)))
  change (((unionSmallPair Z U V).chainComplex coeff).d 9 8).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f 9).hom _) =
    (((unionSmallPair Z U V).chainComplexπ coeff).f 8).hom
      (((awQChains Z).d 9 8).hom _) at hπ
  rw [hπ]
  have hF := ConcreteCategory.congr_hom ((originalChainPush F).comm 9 8)
    (actualShuffleBidegree X Y 4 5 (c ⊗ₜ[ℚ] v))
  change ((awQChains Z).d 9 8).hom (((originalChainPush F).f 9).hom _) =
    ((originalChainPush F).f 8).hom
      (((awQChains (actualProduct X Y)).d 9 8).hom _) at hF
  rw [hF,shuffle_boundary_45,←hu]
  simp only [map_add,map_zsmul]
  rw [shuffle_small_left_zero X Y Z A U V F insideL 3 5 u v]
  simp

/-- A change of the first literal relative representative by an actual
relative boundary does not change the actual small shuffle class. -/
theorem smallShuffleClass44_left (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c c' : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : (((qSubsetPair A).chainComplex coeff).d 4 3).hom (((qSubsetπ A).f 4).hom c) = 0)
    (hc' : (((qSubsetPair A).chainComplex coeff).d 4 3).hom (((qSubsetπ A).f 4).hom c') = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 4 3).hom (((qSubsetπ B).f 4).hom d) = 0)
    (same : quotientCycleClass X A 3 c hc = quotientCycleClass X A 3 c' hc') :
    smallShuffleClass44 X Y Z A B U V F insideL insideR c d hc hd =
    smallShuffleClass44 X Y Z A B U V F insideL insideR c' d hc' hd := by
  obtain ⟨u,v,hu⟩ := relative_representatives_difference X A 3 c c' hc hc' same
  apply (((unionSmallPair Z U V).chainComplex coeff).moduleCat_homologyπ_eq_iff
    (n:=8) (m:=9) (by simp) _ _).mpr
  refine ⟨(((unionSmallPair Z U V).chainComplexπ coeff).f 9).hom
    (((originalChainPush F).f 9).hom (actualShuffleBidegree X Y 5 4 (u ⊗ₜ[ℚ] d))),?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [shuffle_small_boundary_left44 X Y Z B U V F insideR u d hd]
  have he := congrArg (fun t => (((unionSmallPair Z U V).chainComplexπ coeff).f 8).hom
    (((originalChainPush F).f 8).hom (actualShuffleBidegree X Y 4 4 (t ⊗ₜ[ℚ] d)))) hu
  simp only [TensorProduct.sub_tmul,TensorProduct.add_tmul,map_sub,map_add] at he
  rw [shuffle_small_left_zero X Y Z A U V F insideL 4 4 v d,add_zero] at he
  exact he.symm

/-- The corresponding invariance in the second actual relative factor. -/
theorem smallShuffleClass44_right (X Y Z : TopCat.{0}) (A : Set X) (B : Set Y)
    (U V : Set Z) (F : actualProduct X Y ⟶ Z)
    (insideL : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (insideR : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (c : (awQChains X).X 4) (d d' : (awQChains Y).X 4)
    (hc : (((qSubsetPair A).chainComplex coeff).d 4 3).hom (((qSubsetπ A).f 4).hom c) = 0)
    (hd : (((qSubsetPair B).chainComplex coeff).d 4 3).hom (((qSubsetπ B).f 4).hom d) = 0)
    (hd' : (((qSubsetPair B).chainComplex coeff).d 4 3).hom (((qSubsetπ B).f 4).hom d') = 0)
    (same : quotientCycleClass Y B 3 d hd = quotientCycleClass Y B 3 d' hd') :
    smallShuffleClass44 X Y Z A B U V F insideL insideR c d hc hd =
    smallShuffleClass44 X Y Z A B U V F insideL insideR c d' hc hd' := by
  obtain ⟨u,v,hu⟩ := relative_representatives_difference Y B 3 d d' hd hd' same
  apply (((unionSmallPair Z U V).chainComplex coeff).moduleCat_homologyπ_eq_iff
    (n:=8) (m:=9) (by simp) _ _).mpr
  refine ⟨(((unionSmallPair Z U V).chainComplexπ coeff).f 9).hom
    (((originalChainPush F).f 9).hom (actualShuffleBidegree X Y 4 5 (c ⊗ₜ[ℚ] u))),?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [shuffle_small_boundary_right44 X Y Z A U V F insideL c u hc]
  have he := congrArg (fun t => (((unionSmallPair Z U V).chainComplexπ coeff).f 8).hom
    (((originalChainPush F).f 8).hom (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] t)))) hu
  simp only [TensorProduct.tmul_sub,TensorProduct.tmul_add,map_sub,map_add] at he
  rw [shuffle_small_right_zero X Y Z B U V F insideR 4 4 c v,add_zero] at he
  exact he.symm

#print axioms smallShuffleClass44_left
#print axioms smallShuffleClass44_right
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
