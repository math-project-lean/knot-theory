import KnotHolonomy.ContractRevision20261109.SourceIntegralSingularProduct001

/-! Naturality of the required original integral shuffle. Both factor maps
are the actual continuous maps; no product homology isomorphism is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceSingularProductNaturality001
open DifferentialGeometry.Topology SourceSingularProductPrism001 SourceIntegralSingularProduct001

section Additive
variable {A B C D A' B':Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup A'] [AddCommGroup B']

def biOutputMap (f:A→+(B→+C)) (g:C→+D) : A→+(B→+D) where
  toFun a:=g.comp (f a)
  map_zero':=by ext b; simp
  map_add' a a':=by ext b; simp

theorem biOutputMap_apply (f:A→+(B→+C)) (g:C→+D) (a:A) (b:B) :
    biOutputMap f g a b=g (f a b) := rfl

def biInputMap (f:A'→+(B'→+C)) (g:A→+A') (h:B→+B') : A→+(B→+C) where
  toFun a:=(f (g a)).comp h
  map_zero':=by ext b; simp
  map_add' a a':=by ext b; simp

theorem biInputMap_apply (f:A'→+(B'→+C)) (g:A→+A') (h:B→+B') (a:A) (b:B) :
    biInputMap f g h a b=f (g a) (h b) := rfl
end Additive

universe u
variable {X Y X' Y':Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

theorem productSimplex_naturality {p q n:ℕ} (f:C(X,X')) (g:C(Y,Y'))
    (σ:integralSingularSimplex p X) (τ:integralSingularSimplex q Y)
    (a:Fin (n+1)→Fin (p+1)) (b:Fin (n+1)→Fin (q+1)) :
    integralSingularSimplexMap n (f.prodMap g) (productSimplex σ τ a b)=
      productSimplex (integralSingularSimplexMap p f σ) (integralSingularSimplexMap q g τ) a b := by
  apply (integralSingularSimplexEquiv n (X'×Y')).injective
  apply ContinuousMap.ext
  intro t
  simp only [integralSingularSimplexMap_apply,productSimplex,Equiv.apply_symm_apply,
    ContinuousMap.coe_mk,ContinuousMap.comp_apply,ContinuousMap.prodMap_apply,Prod.map_apply]

theorem product11_naturality (f:C(X,X')) (g:C(Y,Y'))
    (σ:integralSingularSimplex 1 X) (τ:integralSingularSimplex 1 Y) :
    (integralSingularChainMap (f.prodMap g)).f 2 (product11 σ τ)=
      product11 (integralSingularSimplexMap 1 f σ) (integralSingularSimplexMap 1 g τ) := by
  simp only [product11,map_sub,integralSimplexChain_map,productSimplex_naturality]

theorem chainProduct11_naturality_map (f:C(X,X')) (g:C(Y,Y')) :
    biOutputMap chainProduct11 ((integralSingularChainMap (f.prodMap g)).f 2).hom.toAddMonoidHom=
      biInputMap chainProduct11 ((integralSingularChainMap f).f 1).hom.toAddMonoidHom
        ((integralSingularChainMap g).f 1).hom.toAddMonoidHom := by
  apply chainAddHom_ext
  intro σ
  apply chainAddHom_ext
  intro τ
  simp only [biOutputMap_apply,biInputMap_apply,LinearMap.toAddMonoidHom_coe,
    integralSimplexChain_map,chainProduct11,extendProduct_simplex,product11_naturality]

theorem chainProduct11_naturality (f:C(X,X')) (g:C(Y,Y'))
    (a:(integralSingularChains X).X 1) (b:(integralSingularChains Y).X 1) :
    (integralSingularChainMap (f.prodMap g)).f 2 (chainProduct11 a b)=
      chainProduct11 ((integralSingularChainMap f).f 1 a) ((integralSingularChainMap g).f 1 b) :=
  congrArg (fun h=>h a b) (chainProduct11_naturality_map f g)

#print axioms chainProduct11_naturality
end KnotHolonomy.ContractRevision20261109.SourceSingularProductNaturality001
