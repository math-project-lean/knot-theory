import P040DG11ShuffleBoundary
import P040DG11AbsoluteRestriction

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW

theorem absolute_push_closed {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : (awQChains X).X (n+1)) (hc : ((awQChains X).d (n+1) n).hom c = 0) :
    ((awQChains Y).d (n+1) n).hom (((originalChainPush f).f (n+1)).hom c) = 0 := by
  have h := ConcreteCategory.congr_hom ((originalChainPush f).comm (n+1) n) c
  change ((awQChains Y).d (n+1) n).hom (((originalChainPush f).f (n+1)).hom c) =
    ((originalChainPush f).f n).hom (((awQChains X).d (n+1) n).hom c) at h
  rw [h,hc,map_zero]

theorem absoluteCycleClass_push {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : (awQChains X).X (n+1)) (hc : ((awQChains X).d (n+1) n).hom c = 0) :
    (HomologicalComplex.homologyMap (originalChainPush f) (n+1)).hom (absoluteCycleClass X n c hc) =
      absoluteCycleClass Y n (((originalChainPush f).f (n+1)).hom c)
        (absolute_push_closed f n c hc) := by
  exact HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (originalChainPush f) c n (by simp) hc

theorem shuffle_absolute_cycle22 (X Y : TopCat.{0})
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : ((awQChains X).d 2 1).hom c = 0) (hd : ((awQChains Y).d 2 1).hom d = 0) :
    ((awQChains (actualProduct X Y)).d 4 3).hom
      (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)) = 0 := by
  rw [shuffle_boundary_22,hc,hd]
  simp

def absoluteShuffleClass22 (X Y : TopCat.{0})
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : ((awQChains X).d 2 1).hom c = 0) (hd : ((awQChains Y).d 2 1).hom d = 0) :
    (awQChains (actualProduct X Y)).homology 4 :=
  absoluteCycleClass (actualProduct X Y) 3
    (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)) (shuffle_absolute_cycle22 X Y c d hc hd)

theorem absoluteShuffleClass22_left (X Y : TopCat.{0})
    (c c' : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : ((awQChains X).d 2 1).hom c = 0) (hc' : ((awQChains X).d 2 1).hom c' = 0)
    (hd : ((awQChains Y).d 2 1).hom d = 0)
    (same : absoluteCycleClass X 1 c hc = absoluteCycleClass X 1 c' hc') :
    absoluteShuffleClass22 X Y c d hc hd = absoluteShuffleClass22 X Y c' d hc' hd := by
  obtain ⟨u,hu⟩ := ((awQChains X).moduleCat_homologyπ_eq_iff
    (n:=2) (m:=3) (by simp) _ _).mp same
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hu
  apply ((awQChains (actualProduct X Y)).moduleCat_homologyπ_eq_iff
    (n:=4) (m:=5) (by simp) _ _).mpr
  refine ⟨actualShuffleBidegree X Y 3 2 (u ⊗ₜ[ℚ] d),?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [shuffle_boundary_32,hu,hd]
  simp [TensorProduct.sub_tmul]

theorem absoluteShuffleClass22_right (X Y : TopCat.{0})
    (c : (awQChains X).X 2) (d d' : (awQChains Y).X 2)
    (hc : ((awQChains X).d 2 1).hom c = 0)
    (hd : ((awQChains Y).d 2 1).hom d = 0) (hd' : ((awQChains Y).d 2 1).hom d' = 0)
    (same : absoluteCycleClass Y 1 d hd = absoluteCycleClass Y 1 d' hd') :
    absoluteShuffleClass22 X Y c d hc hd = absoluteShuffleClass22 X Y c d' hc hd' := by
  obtain ⟨v,hv⟩ := ((awQChains Y).moduleCat_homologyπ_eq_iff
    (n:=2) (m:=3) (by simp) _ _).mp same
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hv
  apply ((awQChains (actualProduct X Y)).moduleCat_homologyπ_eq_iff
    (n:=4) (m:=5) (by simp) _ _).mpr
  refine ⟨actualShuffleBidegree X Y 2 3 (c ⊗ₜ[ℚ] v),?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [shuffle_boundary_23,hv,hc]
  simp [TensorProduct.tmul_sub]

theorem absoluteShuffleClass22_natural {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y')
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : ((awQChains X).d 2 1).hom c = 0) (hd : ((awQChains Y).d 2 1).hom d = 0) :
    (HomologicalComplex.homologyMap (originalChainPush (actualProductMap f g)) 4).hom
      (absoluteShuffleClass22 X Y c d hc hd) =
    absoluteShuffleClass22 X' Y' (((originalChainPush f).f 2).hom c)
      (((originalChainPush g).f 2).hom d) (absolute_push_closed f 1 c hc) (absolute_push_closed g 1 d hd) := by
  unfold absoluteShuffleClass22
  rw [absoluteCycleClass_push]
  congr 1
  exact shuffle_map_pure f g 2 2 c d

theorem shuffle_absolute_cycle44 (X Y : TopCat.{0})
    (c : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : ((awQChains X).d 4 3).hom c = 0) (hd : ((awQChains Y).d 4 3).hom d = 0) :
    ((awQChains (actualProduct X Y)).d 8 7).hom
      (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d)) = 0 := by
  rw [shuffle_boundary_44,hc,hd]
  simp

def absoluteShuffleClass44 (X Y : TopCat.{0})
    (c : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : ((awQChains X).d 4 3).hom c = 0) (hd : ((awQChains Y).d 4 3).hom d = 0) :
    (awQChains (actualProduct X Y)).homology 8 :=
  absoluteCycleClass (actualProduct X Y) 7
    (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d)) (shuffle_absolute_cycle44 X Y c d hc hd)

theorem absoluteShuffleClass44_left (X Y : TopCat.{0})
    (c c' : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : ((awQChains X).d 4 3).hom c = 0) (hc' : ((awQChains X).d 4 3).hom c' = 0)
    (hd : ((awQChains Y).d 4 3).hom d = 0)
    (same : absoluteCycleClass X 3 c hc = absoluteCycleClass X 3 c' hc') :
    absoluteShuffleClass44 X Y c d hc hd = absoluteShuffleClass44 X Y c' d hc' hd := by
  obtain ⟨u,hu⟩ := ((awQChains X).moduleCat_homologyπ_eq_iff
    (n:=4) (m:=5) (by simp) _ _).mp same
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hu
  apply ((awQChains (actualProduct X Y)).moduleCat_homologyπ_eq_iff
    (n:=8) (m:=9) (by simp) _ _).mpr
  refine ⟨actualShuffleBidegree X Y 5 4 (u ⊗ₜ[ℚ] d),?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [shuffle_boundary_54,hu,hd]
  simp [TensorProduct.sub_tmul]

theorem absoluteShuffleClass44_right (X Y : TopCat.{0})
    (c : (awQChains X).X 4) (d d' : (awQChains Y).X 4)
    (hc : ((awQChains X).d 4 3).hom c = 0)
    (hd : ((awQChains Y).d 4 3).hom d = 0) (hd' : ((awQChains Y).d 4 3).hom d' = 0)
    (same : absoluteCycleClass Y 3 d hd = absoluteCycleClass Y 3 d' hd') :
    absoluteShuffleClass44 X Y c d hc hd = absoluteShuffleClass44 X Y c d' hc hd' := by
  obtain ⟨v,hv⟩ := ((awQChains Y).moduleCat_homologyπ_eq_iff
    (n:=4) (m:=5) (by simp) _ _).mp same
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hv
  apply ((awQChains (actualProduct X Y)).moduleCat_homologyπ_eq_iff
    (n:=8) (m:=9) (by simp) _ _).mpr
  refine ⟨actualShuffleBidegree X Y 4 5 (c ⊗ₜ[ℚ] v),?_⟩
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [shuffle_boundary_45,hv,hc]
  simp [TensorProduct.tmul_sub]

theorem absoluteShuffleClass44_natural {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y')
    (c : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : ((awQChains X).d 4 3).hom c = 0) (hd : ((awQChains Y).d 4 3).hom d = 0) :
    (HomologicalComplex.homologyMap (originalChainPush (actualProductMap f g)) 8).hom
      (absoluteShuffleClass44 X Y c d hc hd) =
    absoluteShuffleClass44 X' Y' (((originalChainPush f).f 4).hom c)
      (((originalChainPush g).f 4).hom d) (absolute_push_closed f 3 c hc) (absolute_push_closed g 3 d hd) := by
  unfold absoluteShuffleClass44
  rw [absoluteCycleClass_push]
  congr 1
  exact shuffle_map_pure f g 4 4 c d

#print axioms absoluteShuffleClass22_left
#print axioms absoluteShuffleClass44_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
