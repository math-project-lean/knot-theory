import TE03PureShuffleTensor

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

theorem shuffleCoefficient_hom_ext_unit {N : ModuleCat.{0} ℚ}
    {f g : rationalCoefficient ⟶ N}
    (h : f (ULift.up (1:ℚ)) = g (ULift.up (1:ℚ))) : f = g := by
  ext a
  have ea : a = a.down • (ULift.up (1:ℚ) : rationalCoefficient) := by
    apply ULift.ext
    change a.down = a.down * 1
    simp
  calc
    f.hom a = a.down • f.hom (ULift.up (1:ℚ)) := by
      conv_lhs => rw [ea]
      exact map_smul f.hom _ _
    _ = a.down • g.hom (ULift.up (1:ℚ)) := congrArg (fun v : N => a.down • v) h
    _ = g.hom a := by
      conv_rhs => rw [ea]
      exact (map_smul g.hom _ _).symm

/-- True original singular unit basis, on the exact unnormalized
rational chain complex of X. -/
theorem shuffleOriginalChainHom_ext_units (X : TopCat.{0}) (p : ℕ)
    {N : ModuleCat.{0} ℚ} {f g : (chainComplexQ X).X p ⟶ N}
    (h : ∀ a : originalSimplex X p, f (originalUnit X a) = g (originalUnit X a)) :
    f = g := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro a
  apply shuffleCoefficient_hom_ext_unit
  exact h a

/-- Equality on pairs of literal original units determines an actual
tensor morphism. No choice of basis or normalization is inserted. -/
theorem shuffleOriginalTensorHom_ext_units (X Y : TopCat.{0}) (p q : ℕ)
    {M : ModuleCat.{0} ℚ} {f g : awTarget X Y p q ⟶ M}
    (h : ∀ (a : originalSimplex X p) (b : originalSimplex Y q),
      f (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b) =
        g (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) : f = g := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  let T := TensorProduct.mk ℚ ((chainComplexQ X).X p) ((chainComplexQ Y).X q)
  have hfy (a : originalSimplex X p) :
      f.hom (originalUnit X a ⊗ₜ[ℚ] y) =
        g.hom (originalUnit X a ⊗ₜ[ℚ] y) := by
    let rf : (chainComplexQ Y).X q ⟶ M := ModuleCat.ofHom (f.hom.comp (T (originalUnit X a)))
    let rg : (chainComplexQ Y).X q ⟶ M := ModuleCat.ofHom (g.hom.comp (T (originalUnit X a)))
    have he : rf = rg := shuffleOriginalChainHom_ext_units Y q (h a)
    exact congrArg (fun m : (chainComplexQ Y).X q ⟶ M => m y) he
  let lf : (chainComplexQ X).X p ⟶ M := ModuleCat.ofHom (f.hom.comp (T.flip y))
  let lg : (chainComplexQ X).X p ⟶ M := ModuleCat.ofHom (g.hom.comp (T.flip y))
  have he : lf = lg := shuffleOriginalChainHom_ext_units X p hfy
  exact congrArg (fun m : (chainComplexQ X).X p ⟶ M => m x) he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
