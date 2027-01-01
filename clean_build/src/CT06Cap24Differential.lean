import CT06OriginalFrontCap24
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology Opposite
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06Cap24Differential
open CT06OriginalFrontCap24

variable (k : Type) [CommRing k]
abbrev C (X : SSet.{0}) := X.chainComplex (coef k)
private abbrev s (X : SSet.{0}) (n : ℕ) := X.obj (op (SimplexCategory.mk n))

def capFaces (X : SSet.{0}) {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌) (B : ⦋q⦌ ⟶ ⦋r⦌)
    (a : (C k X).X p ⟶ coef k) : (C k X).X r ⟶ (C k X).X q :=
  Sigma.desc (fun u : s X r => X.ιChainComplex (X.map F.op u) ≫ a ≫ X.ιChainComplex (X.map B.op u))

@[reassoc] theorem capFaces_gen (X : SSet.{0}) {r p q : ℕ} (F : ⦋p⦌ ⟶ ⦋r⦌)
    (B : ⦋q⦌ ⟶ ⦋r⦌) (a : (C k X).X p ⟶ coef k) (u : s X r) :
    X.ιChainComplex u ≫ capFaces k X F B a =
      X.ιChainComplex (X.map F.op u) ≫ a ≫ X.ιChainComplex (X.map B.op u) := by
  simp [capFaces,SSet.ιChainComplex]

theorem frontCap24_composite (X : SSet.{0}) (a : (C k X).X 2 ⟶ coef k) :
    frontCap24 k X a = capFaces k X front back a := by
  apply SSet.chainComplex_hom_ext
  intro u
  rw [frontCap24_generator,capFaces_gen,← Category.assoc]
  congr 1
  let f : coef k ⟶ coef k := X.ιChainComplex (X.map front.op u) ≫ a
  change ModuleCat.ofHom (((f.hom (ULift.up (1:k))).down) •
    (LinearMap.id : coef k →ₗ[k] coef k)) = f
  ext v
  have hv : v = v.down • (ULift.up (1:k) : coef k) := by
    apply ULift.ext
    change v.down = v.down*1
    rw [mul_one]
  conv_rhs => rw [hv,map_smul]
  change (f.hom (ULift.up (1:k))).down * v.down = v.down * (f.hom (ULift.up (1:k))).down
  exact mul_comm _ _

abbrev F23 : ⦋2⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (3 : Fin 4)
abbrev B23 : ⦋1⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)
abbrev F34 : ⦋3⦌ ⟶ ⦋4⦌ := SimplexCategory.δ (4 : Fin 5)
abbrev B34 : ⦋1⦌ ⟶ ⦋4⦌ := B23 ≫ SimplexCategory.δ (0 : Fin 5)

abbrev cap23 (X : SSet.{0}) := capFaces k X F23 B23
abbrev cap34 (X : SSet.{0}) := capFaces k X F34 B34

private theorem fuse {r p q : ℕ} {X : SSet.{0}} (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋q⦌ ⟶ ⦋r⦌) (u : s X r) :
    X.map f.op (X.map g.op u) = X.map (f ≫ g).op u := by
  rw [op_comp,Functor.map_comp]
  rfl

private theorem ff0 : F23 ≫ SimplexCategory.δ (0 : Fin 5) =
    SimplexCategory.δ (0 : Fin 4) ≫ F34 := by decide
private theorem ff1 : F23 ≫ SimplexCategory.δ (1 : Fin 5) =
    SimplexCategory.δ (1 : Fin 4) ≫ F34 := by decide
private theorem ff2 : F23 ≫ SimplexCategory.δ (2 : Fin 5) =
    SimplexCategory.δ (2 : Fin 4) ≫ F34 := by decide
private theorem ff3 : F23 ≫ SimplexCategory.δ (3 : Fin 5) = front := by decide
private theorem ff4 : F23 ≫ SimplexCategory.δ (4 : Fin 5) = front := by rfl
private theorem ffz : SimplexCategory.δ (3 : Fin 4) ≫ F34 = front := by rfl

private theorem bb0 : B23 ≫ SimplexCategory.δ (0 : Fin 5) = B34 := by rfl
private theorem bb1 : B23 ≫ SimplexCategory.δ (1 : Fin 5) = B34 := by decide
private theorem bb2 : B23 ≫ SimplexCategory.δ (2 : Fin 5) = B34 := by decide
private theorem bb3 : B23 ≫ SimplexCategory.δ (3 : Fin 5) =
    SimplexCategory.δ (1 : Fin 3) ≫ back := by decide
private theorem bb4 : B23 ≫ SimplexCategory.δ (4 : Fin 5) =
    SimplexCategory.δ (2 : Fin 3) ≫ back := by decide
private theorem bbz : SimplexCategory.δ (0 : Fin 3) ≫ back = B34 := by decide

private theorem s10 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := by decide
private theorem s20 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := by decide
private theorem s21 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := by decide
private theorem s30 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide
private theorem s31 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by decide
private theorem s32 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem s40 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := by decide
private theorem s41 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := by decide
private theorem s42 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := by decide
private theorem s43 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := by decide
private theorem ba :
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) ≫
      SimplexCategory.δ (0 : Fin 5) = B34 := (Category.assoc _ _ _).symm
private theorem bbr1 : SimplexCategory.δ (0 : Fin 3) ≫
    SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5) = B34 :=
  (Category.assoc _ _ _).symm.trans bb1
private theorem bbr2 : SimplexCategory.δ (0 : Fin 3) ≫
    SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (2 : Fin 5) = B34 :=
  (Category.assoc _ _ _).symm.trans bb2
private theorem bbr3 : SimplexCategory.δ (0 : Fin 3) ≫
    SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (3 : Fin 5) = SimplexCategory.δ (1 : Fin 3) ≫ back :=
  (Category.assoc _ _ _).symm.trans bb3
private theorem bbr4 : SimplexCategory.δ (0 : Fin 3) ≫
    SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) = SimplexCategory.δ (2 : Fin 3) ≫ back :=
  (Category.assoc _ _ _).symm.trans bb4
set_option linter.unusedSimpArgs false in
theorem frontCap24_boundary_actual (X : SSet.{0}) (a : (C k X).X 2 ⟶ coef k) :
    frontCap24 k X a ≫ (C k X).d 2 1 =
      (C k X).d 4 3 ≫ cap23 k X a - cap34 k X ((C k X).d 3 2 ≫ a) := by
  rw [frontCap24_composite]
  apply SSet.chainComplex_hom_ext
  intro u
  rw [capFaces_gen_assoc, comp_sub, ← Category.assoc, SSet.ιChainComplex_d,
    capFaces_gen]
  simp only [SSet.ιChainComplex_d_assoc,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Preadditive.add_comp,Preadditive.comp_add,zero_comp,comp_zero,
    Preadditive.neg_comp,Preadditive.comp_neg,Preadditive.comp_zsmul,Preadditive.zsmul_comp,
    capFaces_gen, Category.assoc]
  simp only [s10,s20,s21,s30,s31,s32,s40,s41,s42,s43]
  norm_num
  simp only [SimplicialObject.δ, fuse, ff0,ff1,ff2,ff3,ff4,ffz,bb0,bb1,bb2,bb3,bb4,bbz,ba,bbr1,bbr2,bbr3,bbr4]
  abel

#print axioms frontCap24_composite
#print axioms frontCap24_boundary_actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06Cap24Differential
