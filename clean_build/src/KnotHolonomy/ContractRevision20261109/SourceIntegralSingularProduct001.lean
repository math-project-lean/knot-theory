import KnotHolonomy.ContractRevision20261109.SourceSingularProductPrism001

/-! The required low-degree shuffle is bilinear on the ORIGINAL integral
singular chains. Its literal boundary formulas supply homology invariance;
no reversed simplex is identified with its negative as a chain. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceIntegralSingularProduct001
open DifferentialGeometry.Topology SourceSingularProductPrism001
universe u
variable {X Y:Type u} [TopologicalSpace X] [TopologicalSpace Y]

def extendProduct {p q n:ℕ}
    (f:integralSingularSimplex p X→integralSingularSimplex q Y→(integralSingularChains (X×Y)).X n) :
    (integralSingularChains X).X p→+
      ((integralSingularChains Y).X q→+(integralSingularChains (X×Y)).X n) :=
  ((integralSingularChainBasis p X).constr ℕ
    (fun σ=>((integralSingularChainBasis q Y).constr ℕ (f σ)).toAddMonoidHom)).toAddMonoidHom

theorem extendProduct_simplex {p q n:ℕ}
    (f:integralSingularSimplex p X→integralSingularSimplex q Y→(integralSingularChains (X×Y)).X n)
    (σ:integralSingularSimplex p X) (τ:integralSingularSimplex q Y) :
    extendProduct f (integralSimplexChain p σ) (integralSimplexChain q τ)=f σ τ := by
  simp only [extendProduct,LinearMap.toAddMonoidHom_coe,
    ←integralSingularChainBasis_apply,Basis.constr_basis]

theorem chainAddHom_ext {n:ℕ} {M:Type*} [AddCommGroup M]
    (f g:(integralSingularChains X).X n→+M)
    (h:∀σ:integralSingularSimplex n X,f (integralSimplexChain n σ)=g (integralSimplexChain n σ)) :
    f=g := by
  apply AddMonoidHom.ext
  intro a
  rw [←(integralSingularChainBasis n X).linearCombination_repr a]
  generalize (integralSingularChainBasis n X).repr a=c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add,hc,hd]
  | single σ z =>
    rw [Finsupp.linearCombination_single,integralSingularChainBasis_apply]
    have hz:=Int.cast_smul_eq_zsmul ℤ z (integralSimplexChain n σ)
    simp only [Int.cast_id] at hz
    rw [hz,map_zsmul,map_zsmul,h σ]

def product01 (σ:integralSingularSimplex 0 X) (τ:integralSingularSimplex 1 Y) :
    (integralSingularChains (X×Y)).X 1 :=
  integralSimplexChain 1 (productSimplex σ τ ![0,0] ![0,1])

def product10 (σ:integralSingularSimplex 1 X) (τ:integralSingularSimplex 0 Y) :
    (integralSingularChains (X×Y)).X 1 :=
  integralSimplexChain 1 (productSimplex σ τ ![0,1] ![0,0])

theorem productSimplex_one_literal {p q:ℕ}
    (σ:integralSingularSimplex p X) (τ:integralSingularSimplex q Y)
    (a:Fin 2→Fin (p+1)) (b:Fin 2→Fin (q+1)) :
    productSimplex σ τ a b=productSimplex σ τ ![a 0,a 1] ![b 0,b 1] := by
  congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem product11_boundary (σ:integralSingularSimplex 1 X) (τ:integralSingularSimplex 1 Y) :
    (integralSingularChains (X×Y)).d 2 1 (product11 σ τ)=
      product01 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) τ-
      product01 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) τ-
      product10 σ ((TopCat.toSSet.obj (TopCat.of Y)).δ 0 τ)+
      product10 σ ((TopCat.toSSet.obj (TopCat.of Y)).δ 1 τ) := by
  simp only [product11,map_sub,integralSimplexChain_boundary,
    productSimplex_face,product01,product10,productSimplex_left_face,productSimplex_right_face]
  norm_num [Fin.sum_univ_succ,productSimplex_one_literal,Function.comp_def,Fin.succAbove]
  abel

abbrev chainProduct01 := @extendProduct X Y _ _ 0 1 1 product01
abbrev chainProduct10 := @extendProduct X Y _ _ 1 0 1 product10
abbrev chainProduct11 := @extendProduct X Y _ _ 1 1 2 product11
abbrev chainProduct20 := @extendProduct X Y _ _ 2 0 2 product20
abbrev chainProduct02 := @extendProduct X Y _ _ 0 2 2 product02
abbrev chainProduct21 := @extendProduct X Y _ _ 2 1 3 product21
abbrev chainProduct12 := @extendProduct X Y _ _ 1 2 3 product12

/-- Explicit right composition uses the literal integer chain modules,
avoiding an elaboration diamond in the general multi-ring bilinear API. -/
def productRightCompose {p q n m:ℕ}
    (f:(integralSingularChains X).X p→+
      ((integralSingularChains Y).X q→+(integralSingularChains (X×Y)).X n))
    (g:(integralSingularChains Y).X m→+(integralSingularChains Y).X q) :
    (integralSingularChains X).X p→+
      ((integralSingularChains Y).X m→+(integralSingularChains (X×Y)).X n) where
  toFun a := (f a).comp g
  map_zero' := by ext c; simp
  map_add' a b := by ext c; simp

theorem productRightCompose_apply {p q n m:ℕ}
    (f:(integralSingularChains X).X p→+
      ((integralSingularChains Y).X q→+(integralSingularChains (X×Y)).X n))
    (g:(integralSingularChains Y).X m→+(integralSingularChains Y).X q)
    (a:(integralSingularChains X).X p) (b:(integralSingularChains Y).X m) :
    productRightCompose f g a b=f a (g b) := rfl

def productOutputCompose {p q n m:ℕ}
    (f:(integralSingularChains X).X p→+
      ((integralSingularChains Y).X q→+(integralSingularChains (X×Y)).X n))
    (g:(integralSingularChains (X×Y)).X n→+(integralSingularChains (X×Y)).X m) :
    (integralSingularChains X).X p→+
      ((integralSingularChains Y).X q→+(integralSingularChains (X×Y)).X m) where
  toFun a := g.comp (f a)
  map_zero' := by ext c; simp
  map_add' a b := by ext c; simp

theorem productOutputCompose_apply {p q n m:ℕ}
    (f:(integralSingularChains X).X p→+
      ((integralSingularChains Y).X q→+(integralSingularChains (X×Y)).X n))
    (g:(integralSingularChains (X×Y)).X n→+(integralSingularChains (X×Y)).X m)
    (a:(integralSingularChains X).X p) (b:(integralSingularChains Y).X q) :
    productOutputCompose f g a b=g (f a b) := rfl

theorem chainProduct11_boundary_map :
    productOutputCompose chainProduct11 ((integralSingularChains (X×Y)).d 2 1).hom.toAddMonoidHom =
      chainProduct01.comp ((integralSingularChains X).d 1 0).hom.toAddMonoidHom-
      productRightCompose chainProduct10 ((integralSingularChains Y).d 1 0).hom.toAddMonoidHom := by
  apply chainAddHom_ext
  intro σ
  apply chainAddHom_ext
  intro τ
  simp only [productOutputCompose_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.comp_apply,productRightCompose_apply,LinearMap.toAddMonoidHom_coe]
  simp only [chainProduct11,chainProduct01,chainProduct10,extendProduct_simplex,
    product11_boundary,integralSimplexChain_boundary]
  norm_num [Fin.sum_univ_succ,map_add,map_sub,extendProduct_simplex]
  abel

theorem chainProduct21_boundary_map :
    productOutputCompose chainProduct21 ((integralSingularChains (X×Y)).d 3 2).hom.toAddMonoidHom =
      chainProduct11.comp ((integralSingularChains X).d 2 1).hom.toAddMonoidHom+
      productRightCompose chainProduct20 ((integralSingularChains Y).d 1 0).hom.toAddMonoidHom := by
  apply chainAddHom_ext
  intro σ
  apply chainAddHom_ext
  intro τ
  simp only [productOutputCompose_apply,AddMonoidHom.add_apply,
    AddMonoidHom.comp_apply,productRightCompose_apply,LinearMap.toAddMonoidHom_coe]
  simp only [chainProduct21,chainProduct11,chainProduct20,extendProduct_simplex,
    product21_boundary,integralSimplexChain_boundary]
  norm_num [Fin.sum_univ_succ,map_add,map_sub,extendProduct_simplex]
  abel

theorem chainProduct12_boundary_map :
    productOutputCompose chainProduct12 ((integralSingularChains (X×Y)).d 3 2).hom.toAddMonoidHom =
      chainProduct02.comp ((integralSingularChains X).d 1 0).hom.toAddMonoidHom-
      productRightCompose chainProduct11 ((integralSingularChains Y).d 2 1).hom.toAddMonoidHom := by
  apply chainAddHom_ext
  intro σ
  apply chainAddHom_ext
  intro τ
  simp only [productOutputCompose_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.comp_apply,productRightCompose_apply,LinearMap.toAddMonoidHom_coe]
  simp only [chainProduct12,chainProduct02,chainProduct11,extendProduct_simplex,
    product12_boundary,integralSimplexChain_boundary]
  norm_num [Fin.sum_univ_succ,map_add,map_sub,extendProduct_simplex]
  abel

theorem chainProduct11_boundary (a:(integralSingularChains X).X 1)
    (b:(integralSingularChains Y).X 1) :
    (integralSingularChains (X×Y)).d 2 1 (chainProduct11 a b)=
      chainProduct01 ((integralSingularChains X).d 1 0 a) b-
      chainProduct10 a ((integralSingularChains Y).d 1 0 b) :=
  congrArg (fun f=>f a b) chainProduct11_boundary_map

theorem chainProduct21_boundary (a:(integralSingularChains X).X 2)
    (b:(integralSingularChains Y).X 1) :
    (integralSingularChains (X×Y)).d 3 2 (chainProduct21 a b)=
      chainProduct11 ((integralSingularChains X).d 2 1 a) b+
      chainProduct20 a ((integralSingularChains Y).d 1 0 b) :=
  congrArg (fun f=>f a b) chainProduct21_boundary_map

theorem chainProduct12_boundary (a:(integralSingularChains X).X 1)
    (b:(integralSingularChains Y).X 2) :
    (integralSingularChains (X×Y)).d 3 2 (chainProduct12 a b)=
      chainProduct02 ((integralSingularChains X).d 1 0 a) b-
      chainProduct11 a ((integralSingularChains Y).d 2 1 b) :=
  congrArg (fun f=>f a b) chainProduct12_boundary_map

theorem chainProduct11_cycle (a:(integralSingularChains X).X 1)
    (b:(integralSingularChains Y).X 1)
    (ha:(integralSingularChains X).d 1 0 a=0)
    (hb:(integralSingularChains Y).d 1 0 b=0) :
    (integralSingularChains (X×Y)).d 2 1 (chainProduct11 a b)=0 := by
  rw [chainProduct11_boundary,ha,hb]
  simp

/-- A literal supplied boundary in each factor yields the literal product
boundary. This will be applied to the original square and clock cycles. -/
theorem chainProduct11_change_by_boundaries
    (a a':(integralSingularChains X).X 1) (b b':(integralSingularChains Y).X 1)
    (A:(integralSingularChains X).X 2) (B:(integralSingularChains Y).X 2)
    (ha':(integralSingularChains X).d 1 0 a'=0)
    (hb:(integralSingularChains Y).d 1 0 b=0)
    (hA:(integralSingularChains X).d 2 1 A=a-a')
    (hB:(integralSingularChains Y).d 2 1 B=b-b') :
    (integralSingularChains (X×Y)).d 3 2
      (chainProduct21 A b-chainProduct12 a' B)=chainProduct11 a b-chainProduct11 a' b' := by
  rw [map_sub,chainProduct21_boundary,chainProduct12_boundary,hA,hB,ha',hb]
  simp only [map_zero,AddMonoidHom.zero_apply,add_zero,zero_sub,map_sub,AddMonoidHom.sub_apply]
  abel

#print axioms chainProduct11_cycle
#print axioms chainProduct11_change_by_boundaries
end KnotHolonomy.ContractRevision20261109.SourceIntegralSingularProduct001
