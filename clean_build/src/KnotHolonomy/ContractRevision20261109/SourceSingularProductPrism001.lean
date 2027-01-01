import KnotHolonomy.ContractRevision20261109.SourceIntegralChainQInterface001

/-! Only the degree (1,1), (2,1), and (1,2) singular shuffle chains needed
to compare the original square-boundary product with the original torus.
These are literal original singular simplices and original integral chains. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceSingularProductPrism001
open DifferentialGeometry.Topology
universe u
variable {X Y:Type u} [TopologicalSpace X] [TopologicalSpace Y]

def productSimplex {p q n:ℕ} (σ:integralSingularSimplex p X) (τ:integralSingularSimplex q Y)
    (a:Fin (n+1)→Fin (p+1)) (b:Fin (n+1)→Fin (q+1)) :
    integralSingularSimplex n (X×Y) :=
  (integralSingularSimplexEquiv n (X×Y)).symm
    ⟨fun t=>(integralSingularSimplexEquiv p X σ (StdSimplex.map a t),
      integralSingularSimplexEquiv q Y τ (StdSimplex.map b t)),by fun_prop⟩

theorem productSimplex_face {p q n:ℕ}
    (σ:integralSingularSimplex p X) (τ:integralSingularSimplex q Y)
    (a:Fin (n+2)→Fin (p+1)) (b:Fin (n+2)→Fin (q+1)) (i:Fin (n+2)) :
    (TopCat.toSSet.obj (TopCat.of (X×Y))).δ i (productSimplex σ τ a b)=
      productSimplex σ τ (a ∘ i.succAbove) (b ∘ i.succAbove) := by
  apply (integralSingularSimplexEquiv n (X×Y)).injective
  apply ContinuousMap.ext
  intro t
  change (TopCat.of (X×Y)).toSSetObjEquiv _
    ((TopCat.toSSet.obj (TopCat.of (X×Y))).δ i (productSimplex σ τ a b)) t=_
  rw [TopCat.toSSetObjEquiv_δ_apply]
  simp only [productSimplex,Equiv.apply_symm_apply,ContinuousMap.coe_mk]
  exact Prod.ext
    (congrArg (integralSingularSimplexEquiv p X σ) (StdSimplex.map_comp t i.succAbove a).symm)
    (congrArg (integralSingularSimplexEquiv q Y τ) (StdSimplex.map_comp t i.succAbove b).symm)

theorem productSimplex_left_face {p q n:ℕ}
    (σ:integralSingularSimplex (p+1) X) (τ:integralSingularSimplex q Y)
    (a:Fin (n+1)→Fin (p+1)) (b:Fin (n+1)→Fin (q+1)) (i:Fin (p+2)) :
    productSimplex ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) τ a b=
      productSimplex σ τ (i.succAbove ∘ a) b := by
  apply (integralSingularSimplexEquiv n (X×Y)).injective
  apply ContinuousMap.ext
  intro t
  simp only [productSimplex,Equiv.apply_symm_apply,ContinuousMap.coe_mk]
  apply Prod.ext
  · change (TopCat.of X).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
      (StdSimplex.map a t)=_
    rw [TopCat.toSSetObjEquiv_δ_apply]
    exact congrArg (integralSingularSimplexEquiv (p+1) X σ)
      (StdSimplex.map_comp t a i.succAbove).symm
  · rfl

theorem productSimplex_right_face {p q n:ℕ}
    (σ:integralSingularSimplex p X) (τ:integralSingularSimplex (q+1) Y)
    (a:Fin (n+1)→Fin (p+1)) (b:Fin (n+1)→Fin (q+1)) (i:Fin (q+2)) :
    productSimplex σ ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ) a b=
      productSimplex σ τ a (i.succAbove ∘ b) := by
  apply (integralSingularSimplexEquiv n (X×Y)).injective
  apply ContinuousMap.ext
  intro t
  simp only [productSimplex,Equiv.apply_symm_apply,ContinuousMap.coe_mk]
  apply Prod.ext
  · rfl
  · change (TopCat.of Y).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ)
      (StdSimplex.map b t)=_
    rw [TopCat.toSSetObjEquiv_δ_apply]
    exact congrArg (integralSingularSimplexEquiv (q+1) Y τ)
      (StdSimplex.map_comp t b i.succAbove).symm

theorem productSimplex_two_literal {p q:ℕ}
    (σ:integralSingularSimplex p X) (τ:integralSingularSimplex q Y)
    (a:Fin 3→Fin (p+1)) (b:Fin 3→Fin (q+1)) :
    productSimplex σ τ a b=productSimplex σ τ ![a 0,a 1,a 2] ![b 0,b 1,b 2] := by
  congr 1 <;> funext i <;> fin_cases i <;> rfl

def product11 (σ:integralSingularSimplex 1 X) (τ:integralSingularSimplex 1 Y) :
    (integralSingularChains (X×Y)).X 2 :=
  integralSimplexChain 2 (productSimplex σ τ ![0,1,1] ![0,0,1])-
    integralSimplexChain 2 (productSimplex σ τ ![0,0,1] ![0,1,1])

def product20 (σ:integralSingularSimplex 2 X) (τ:integralSingularSimplex 0 Y) :
    (integralSingularChains (X×Y)).X 2 :=
  integralSimplexChain 2 (productSimplex σ τ ![0,1,2] ![0,0,0])

def product02 (σ:integralSingularSimplex 0 X) (τ:integralSingularSimplex 2 Y) :
    (integralSingularChains (X×Y)).X 2 :=
  integralSimplexChain 2 (productSimplex σ τ ![0,0,0] ![0,1,2])

def product21 (σ:integralSingularSimplex 2 X) (τ:integralSingularSimplex 1 Y) :
    (integralSingularChains (X×Y)).X 3 :=
  integralSimplexChain 3 (productSimplex σ τ ![0,1,2,2] ![0,0,0,1])-
    integralSimplexChain 3 (productSimplex σ τ ![0,1,1,2] ![0,0,1,1])+
      integralSimplexChain 3 (productSimplex σ τ ![0,0,1,2] ![0,1,1,1])

def product12 (σ:integralSingularSimplex 1 X) (τ:integralSingularSimplex 2 Y) :
    (integralSingularChains (X×Y)).X 3 :=
  integralSimplexChain 3 (productSimplex σ τ ![0,1,1,1] ![0,0,1,2])-
    integralSimplexChain 3 (productSimplex σ τ ![0,0,1,1] ![0,1,1,2])+
      integralSimplexChain 3 (productSimplex σ τ ![0,0,0,1] ![0,1,2,2])

theorem product21_boundary (σ:integralSingularSimplex 2 X) (τ:integralSingularSimplex 1 Y) :
    (integralSingularChains (X×Y)).d 3 2 (product21 σ τ)=
      product11 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) τ-
      product11 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) τ+
      product11 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) τ+
      product20 σ ((TopCat.toSSet.obj (TopCat.of Y)).δ 0 τ)-
      product20 σ ((TopCat.toSSet.obj (TopCat.of Y)).δ 1 τ) := by
  simp only [product21,map_add,map_sub,integralSimplexChain_boundary,Fin.sum_univ_four,
    productSimplex_face,product11,product20,productSimplex_left_face,productSimplex_right_face]
  norm_num [Fin.sum_univ_succ,productSimplex_two_literal,Function.comp_def,Fin.succAbove]
  abel

theorem product12_boundary (σ:integralSingularSimplex 1 X) (τ:integralSingularSimplex 2 Y) :
    (integralSingularChains (X×Y)).d 3 2 (product12 σ τ)=
      product02 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) τ-
      product02 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) τ-
      product11 σ ((TopCat.toSSet.obj (TopCat.of Y)).δ 0 τ)+
      product11 σ ((TopCat.toSSet.obj (TopCat.of Y)).δ 1 τ)-
      product11 σ ((TopCat.toSSet.obj (TopCat.of Y)).δ 2 τ) := by
  simp only [product12,map_add,map_sub,integralSimplexChain_boundary,Fin.sum_univ_four,
    productSimplex_face,product11,product02,productSimplex_left_face,productSimplex_right_face]
  norm_num [Fin.sum_univ_succ,productSimplex_two_literal,Function.comp_def,Fin.succAbove]
  abel

#print axioms product21_boundary
#print axioms product12_boundary
end KnotHolonomy.ContractRevision20261109.SourceSingularProductPrism001
