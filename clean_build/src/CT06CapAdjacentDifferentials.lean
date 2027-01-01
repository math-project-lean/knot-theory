import CT06Cap24Differential
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology Opposite
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06CapAdjacentDifferentials
open CT06OriginalFrontCap24 CT06Cap24Differential
variable (k : Type) [CommRing k]
private abbrev s (X : SSet.{0}) (n : ℕ) := X.obj (op (SimplexCategory.mk n))
private theorem fuse {r p q : ℕ} {X : SSet.{0}} (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋q⦌ ⟶ ⦋r⦌) (u : s X r) :
    X.map f.op (X.map g.op u) = X.map (f ≫ g).op u := by
  rw [op_comp,Functor.map_comp]
  rfl
private theorem j10 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := by decide
private theorem j20 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := by decide
private theorem j21 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := by decide
private theorem j30 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide
private theorem j31 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by decide
private theorem j32 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem j40 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := by decide
private theorem j41 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := by decide
private theorem j42 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := by decide
private theorem j43 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := by decide
private theorem j50 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := by decide
private theorem j51 : Fin.succ (1 : Fin 5) = (2 : Fin 6) := by decide
private theorem j52 : Fin.succ (2 : Fin 5) = (3 : Fin 6) := by decide
private theorem j53 : Fin.succ (3 : Fin 5) = (4 : Fin 6) := by decide
private theorem j54 : Fin.succ (4 : Fin 5) = (5 : Fin 6) := by decide
abbrev F13 : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)
abbrev B13 : ⦋2⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (0 : Fin 4)
abbrev F14 : ⦋1⦌ ⟶ ⦋4⦌ := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5)
abbrev B14 : ⦋3⦌ ⟶ ⦋4⦌ := SimplexCategory.δ (0 : Fin 5)
abbrev F25 : ⦋2⦌ ⟶ ⦋5⦌ := SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) ≫ SimplexCategory.δ (5 : Fin 6)
abbrev B25 : ⦋3⦌ ⟶ ⦋5⦌ := SimplexCategory.δ (0 : Fin 5) ≫ SimplexCategory.δ (0 : Fin 6)
abbrev F35 : ⦋3⦌ ⟶ ⦋5⦌ := SimplexCategory.δ (4 : Fin 5) ≫ SimplexCategory.δ (5 : Fin 6)
abbrev B35 : ⦋2⦌ ⟶ ⦋5⦌ := SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) ≫ SimplexCategory.δ (0 : Fin 6)
private theorem x25f0 : front ≫ SimplexCategory.δ (0 : Fin 6) = SimplexCategory.δ (0 : Fin 4) ≫ F35 := by decide
private theorem x25b0 : back ≫ SimplexCategory.δ (0 : Fin 6) = B35 := by decide
private theorem x25br0 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) ≫ SimplexCategory.δ (0 : Fin 6) = B35 := by decide
private theorem x25fr0 : SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) ≫ SimplexCategory.δ (0 : Fin 6) = SimplexCategory.δ (0 : Fin 4) ≫ F35 := by decide
private theorem x25f1 : front ≫ SimplexCategory.δ (1 : Fin 6) = SimplexCategory.δ (1 : Fin 4) ≫ F35 := by decide
private theorem x25b1 : back ≫ SimplexCategory.δ (1 : Fin 6) = B35 := by decide
private theorem x25br1 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) ≫ SimplexCategory.δ (1 : Fin 6) = B35 := by decide
private theorem x25fr1 : SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) ≫ SimplexCategory.δ (1 : Fin 6) = SimplexCategory.δ (1 : Fin 4) ≫ F35 := by decide
private theorem x25f2 : front ≫ SimplexCategory.δ (2 : Fin 6) = SimplexCategory.δ (2 : Fin 4) ≫ F35 := by decide
private theorem x25b2 : back ≫ SimplexCategory.δ (2 : Fin 6) = B35 := by decide
private theorem x25br2 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) ≫ SimplexCategory.δ (2 : Fin 6) = B35 := by decide
private theorem x25fr2 : SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) ≫ SimplexCategory.δ (2 : Fin 6) = SimplexCategory.δ (2 : Fin 4) ≫ F35 := by decide
private theorem x25f3 : front ≫ SimplexCategory.δ (3 : Fin 6) = F25 := by decide
private theorem x25b3 : back ≫ SimplexCategory.δ (3 : Fin 6) = SimplexCategory.δ (1 : Fin 4) ≫ B25 := by decide
private theorem x25br3 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) ≫ SimplexCategory.δ (3 : Fin 6) = SimplexCategory.δ (1 : Fin 4) ≫ B25 := by decide
private theorem x25fr3 : SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) ≫ SimplexCategory.δ (3 : Fin 6) = F25 := by decide
private theorem x25f4 : front ≫ SimplexCategory.δ (4 : Fin 6) = F25 := by decide
private theorem x25b4 : back ≫ SimplexCategory.δ (4 : Fin 6) = SimplexCategory.δ (2 : Fin 4) ≫ B25 := by decide
private theorem x25br4 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) ≫ SimplexCategory.δ (4 : Fin 6) = SimplexCategory.δ (2 : Fin 4) ≫ B25 := by decide
private theorem x25fr4 : SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) ≫ SimplexCategory.δ (4 : Fin 6) = F25 := by decide
private theorem x25f5 : front ≫ SimplexCategory.δ (5 : Fin 6) = F25 := by decide
private theorem x25b5 : back ≫ SimplexCategory.δ (5 : Fin 6) = SimplexCategory.δ (3 : Fin 4) ≫ B25 := by decide
private theorem x25br5 : SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) ≫ SimplexCategory.δ (5 : Fin 6) = SimplexCategory.δ (3 : Fin 4) ≫ B25 := by decide
private theorem x25fr5 : SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) ≫ SimplexCategory.δ (5 : Fin 6) = F25 := by decide
private theorem x25fz : SimplexCategory.δ (3 : Fin 4) ≫ F35 = F25 := by decide
private theorem x25bz : SimplexCategory.δ (0 : Fin 4) ≫ B25 = B35 := by decide
set_option linter.unusedSimpArgs false in
theorem cap25_boundary_actual (X : SSet.{0}) (a : (C k X).X 2 ⟶ coef k) :
    capFaces k X F25 B25 a ≫ (C k X).d 3 2 =
      (C k X).d 5 4 ≫ capFaces k X front back a -
        capFaces k X F35 B35 ((C k X).d 3 2 ≫ a) := by
  apply SSet.chainComplex_hom_ext
  intro u
  rw [capFaces_gen_assoc, comp_sub, ← Category.assoc, SSet.ιChainComplex_d,capFaces_gen]
  simp only [SSet.ιChainComplex_d_assoc,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Preadditive.add_comp,Preadditive.comp_add,zero_comp,comp_zero,
    Preadditive.neg_comp,Preadditive.comp_neg,Preadditive.comp_zsmul,Preadditive.zsmul_comp,
    capFaces_gen, Category.assoc]
  simp only [j10,j20,j21,j30,j31,j32,j40,j41,j42,j43,j50,j51,j52,j53,j54]
  norm_num
  simp only [SimplicialObject.δ, fuse, x25f0,x25b0,x25br0,x25fr0,x25f1,x25b1,x25br1,x25fr1,x25f2,x25b2,x25br2,x25fr2,x25f3,x25b3,x25br3,x25fr3,x25f4,x25b4,x25br4,x25fr4,x25f5,x25b5,x25br5,x25fr5,x25fz,x25bz]
  abel
private theorem x14f0 : F13 ≫ SimplexCategory.δ (0 : Fin 5) = SimplexCategory.δ (0 : Fin 3) ≫ front := by decide
private theorem x14b0 : B13 ≫ SimplexCategory.δ (0 : Fin 5) = back := by decide
private theorem x14fr0 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) = SimplexCategory.δ (0 : Fin 3) ≫ front := by decide
private theorem x14f1 : F13 ≫ SimplexCategory.δ (1 : Fin 5) = SimplexCategory.δ (1 : Fin 3) ≫ front := by decide
private theorem x14b1 : B13 ≫ SimplexCategory.δ (1 : Fin 5) = back := by decide
private theorem x14fr1 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5) = SimplexCategory.δ (1 : Fin 3) ≫ front := by decide
private theorem x14f2 : F13 ≫ SimplexCategory.δ (2 : Fin 5) = F14 := by decide
private theorem x14b2 : B13 ≫ SimplexCategory.δ (2 : Fin 5) = SimplexCategory.δ (1 : Fin 4) ≫ B14 := by decide
private theorem x14fr2 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5) = F14 := by decide
private theorem x14f3 : F13 ≫ SimplexCategory.δ (3 : Fin 5) = F14 := by decide
private theorem x14b3 : B13 ≫ SimplexCategory.δ (3 : Fin 5) = SimplexCategory.δ (2 : Fin 4) ≫ B14 := by decide
private theorem x14fr3 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5) = F14 := by decide
private theorem x14f4 : F13 ≫ SimplexCategory.δ (4 : Fin 5) = F14 := by decide
private theorem x14b4 : B13 ≫ SimplexCategory.δ (4 : Fin 5) = SimplexCategory.δ (3 : Fin 4) ≫ B14 := by decide
private theorem x14fr4 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) = F14 := by decide
private theorem x14fz : SimplexCategory.δ (2 : Fin 3) ≫ front = F14 := by decide
private theorem x14bz : SimplexCategory.δ (0 : Fin 4) ≫ B14 = back := by decide
set_option linter.unusedSimpArgs false in
theorem cap14_boundary_actual (X : SSet.{0}) (a : (C k X).X 1 ⟶ coef k) :
    capFaces k X F14 B14 a ≫ (C k X).d 3 2 =
      (-((C k X).d 4 3 ≫ capFaces k X F13 B13 a)) +
        capFaces k X front back ((C k X).d 2 1 ≫ a) := by
  apply SSet.chainComplex_hom_ext
  intro u
  rw [capFaces_gen_assoc, comp_add,comp_neg, ← Category.assoc, SSet.ιChainComplex_d,capFaces_gen]
  simp only [SSet.ιChainComplex_d_assoc,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Preadditive.add_comp,Preadditive.comp_add,zero_comp,comp_zero,
    Preadditive.neg_comp,Preadditive.comp_neg,Preadditive.comp_zsmul,Preadditive.zsmul_comp,
    capFaces_gen, Category.assoc]
  simp only [j10,j20,j21,j30,j31,j32,j40,j41,j42,j43,j50,j51,j52,j53,j54]
  norm_num
  simp only [SimplicialObject.δ, fuse, x14f0,x14b0,x14fr0,x14f1,x14b1,x14fr1,x14f2,x14b2,x14fr2,x14f3,x14b3,x14fr3,x14f4,x14b4,x14fr4,x14fz,x14bz]
  abel
#print axioms cap25_boundary_actual
#print axioms cap14_boundary_actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06CapAdjacentDifferentials
