import P040DG11RationalCup

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW PD03Reentry1024

/-- The original small-union quotient kills each simplex contained in
one of its two actual subspaces. -/
theorem smallProjection_kills (Y : TopCat.{0}) (A B : Set Y) (n : ℕ)
    (s : originalSimplex Y n)
    (hs : s ∈ (Y.smallSingularSubcomplex ![A,B]).obj (Opposite.op ⦋n⦌)) :
    (((unionSmallPair Y A B).chainComplexπ coeff).f n).hom (originalUnit Y s) = 0 := by
  let P := unionSmallPair Y A B
  let t : P.left.obj (Opposite.op ⦋n⦌) := ⟨s,hs⟩
  have h := SSet.ι_chainComplexMap_f P.left P.right P.hom coeff t
  have v := ConcreteCategory.congr_hom h (ULift.up (1:ℚ))
  have z := ConcreteCategory.congr_hom
    (congrArg (fun f => HomologicalComplex.Hom.f f n) (P.cokernelCoforkChainComplex coeff).condition)
    ((P.left.ιChainComplex t (R:=coeff)).hom (ULift.up (1:ℚ)))
  exact (congrArg ((P.chainComplexπ coeff).f n).hom v.symm).trans z

theorem smallProjection_map_zero (W Y : TopCat.{0}) (A B : Set Y)
    (f : W ⟶ Y) (i : Fin 2) (inside : ∀ w, f w ∈ (![A,B] : Fin 2 → Set Y) i) (n : ℕ) :
    (originalChainPush f).f n ≫ ((unionSmallPair Y A B).chainComplexπ coeff).f n = 0 := by
  apply shuffleOriginalChainHom_ext_units W n
  intro s
  change (((unionSmallPair Y A B).chainComplexπ coeff).f n).hom
    ((originalChainPush f).f n (originalUnit W s)) = 0
  rw [originalChainPush_unit]
  apply smallProjection_kills
  apply (TopCat.mem_smallSingularSubcomplex_iff Y _ _).mpr
  refine ⟨i,?_⟩
  rintro y ⟨t,rfl⟩
  exact inside ((TopCat.toSSetObjEquiv W (Opposite.op ⦋n⦌)) s t)

/-- Naturality at arbitrary pure tensors, without selecting singular
representatives or changing the product carrier. -/
theorem shuffle_map_pure {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (p q : ℕ) (c : (awQChains X).X p) (d : (awQChains Y).X q) :
    (originalChainPush (actualProductMap f g)).f (p+q)
      (actualShuffleBidegree X Y p q (c ⊗ₜ[ℚ] d)) =
      actualShuffleBidegree X' Y' p q
        (((originalChainPush f).f p c) ⊗ₜ[ℚ] ((originalChainPush g).f q d)) :=
  ConcreteCategory.congr_hom (actualShuffleBidegree_chainPush f g p q) (c ⊗ₜ[ℚ] d)

/-- A literal left-supported factor makes the genuine shuffle vanish
in any small product target whose first denominator contains its image. -/
theorem shuffle_small_left_zero (X Y Z : TopCat.{0}) (A : Set X) (U V : Set Z)
    (F : actualProduct X Y ⟶ Z)
    (inside : ∀ (a : A) (y : Y), F (a.val,y) ∈ U)
    (p q : ℕ) (c : (awQChains (TopCat.of A)).X p) (d : (awQChains Y).X q) :
    (((unionSmallPair Z U V).chainComplexπ coeff).f (p+q)).hom
      ((originalChainPush F).f (p+q)
        (actualShuffleBidegree X Y p q
          (((originalChainPush (originalSubspaceInclusion X A)).f p c) ⊗ₜ[ℚ] d))) = 0 := by
  let g := actualProductMap (originalSubspaceInclusion X A) (𝟙 Y)
  have hd : (originalChainPush (𝟙 Y)).f q d = d := by
    change (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 Y)) coeff).f q d = d
    simp
  have h := shuffle_map_pure (originalSubspaceInclusion X A) (𝟙 Y) p q c d
  rw [hd] at h
  rw [←h]
  have z := smallProjection_map_zero (actualProduct (TopCat.of A) Y) Z U V (g ≫ F) 0
    (fun w => inside w.1 w.2) (p+q)
  have comp : (originalChainPush (g ≫ F)).f (p+q) =
      (originalChainPush g).f (p+q) ≫ (originalChainPush F).f (p+q) := by
    simp [originalChainPush]
  rw [comp,Category.assoc] at z
  exact ConcreteCategory.congr_hom z (actualShuffleBidegree (TopCat.of A) Y p q (c ⊗ₜ[ℚ] d))

/-- The analogous actual right-supported factor. -/
theorem shuffle_small_right_zero (X Y Z : TopCat.{0}) (B : Set Y) (U V : Set Z)
    (F : actualProduct X Y ⟶ Z)
    (inside : ∀ (x : X) (b : B), F (x,b.val) ∈ V)
    (p q : ℕ) (c : (awQChains X).X p) (d : (awQChains (TopCat.of B)).X q) :
    (((unionSmallPair Z U V).chainComplexπ coeff).f (p+q)).hom
      ((originalChainPush F).f (p+q)
        (actualShuffleBidegree X Y p q
          (c ⊗ₜ[ℚ] ((originalChainPush (originalSubspaceInclusion Y B)).f q d)))) = 0 := by
  let g := actualProductMap (𝟙 X) (originalSubspaceInclusion Y B)
  have hc : (originalChainPush (𝟙 X)).f p c = c := by
    change (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) coeff).f p c = c
    simp
  have h := shuffle_map_pure (𝟙 X) (originalSubspaceInclusion Y B) p q c d
  rw [hc] at h
  rw [←h]
  have z := smallProjection_map_zero (actualProduct X (TopCat.of B)) Z U V (g ≫ F) 1
    (fun w => inside w.1 w.2) (p+q)
  have comp : (originalChainPush (g ≫ F)).f (p+q) =
      (originalChainPush g).f (p+q) ≫ (originalChainPush F).f (p+q) := by
    simp [originalChainPush]
  rw [comp,Category.assoc] at z
  exact ConcreteCategory.congr_hom z (actualShuffleBidegree X (TopCat.of B) p q (c ⊗ₜ[ℚ] d))

#print axioms shuffle_small_left_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
