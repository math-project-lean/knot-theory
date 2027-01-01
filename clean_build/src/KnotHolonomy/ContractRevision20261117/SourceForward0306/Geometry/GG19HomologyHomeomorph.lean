import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open DifferentialGeometry.Topology

def actualHomologyHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : X ≃ₜ Y) : integralSingularHomology n X ≃ₗ[ℤ] integralSingularHomology n Y := by
  let f := integralSingularHomologyMap n (⟨e,e.continuous⟩ : C(X,Y))
  let g := integralSingularHomologyMap n (⟨e.symm,e.symm.continuous⟩ : C(Y,X))
  have hgf : g.comp f = LinearMap.id := by
    rw [← integralSingularHomologyMap_comp]
    have h : (⟨e.symm,e.symm.continuous⟩ : C(Y,X)).comp (⟨e,e.continuous⟩ : C(X,Y)) = ContinuousMap.id X := by
      apply ContinuousMap.ext
      intro x
      exact e.symm_apply_apply x
    rw [h,integralSingularHomologyMap_id]
  have hfg : f.comp g = LinearMap.id := by
    rw [← integralSingularHomologyMap_comp]
    have h : (⟨e,e.continuous⟩ : C(X,Y)).comp (⟨e.symm,e.symm.continuous⟩ : C(Y,X)) = ContinuousMap.id Y := by
      apply ContinuousMap.ext
      intro y
      exact e.apply_symm_apply y
    rw [h,integralSingularHomologyMap_id]
  exact { toLinearMap := f
          invFun := g
          left_inv := fun x => congrArg (fun L => L x) hgf
          right_inv := fun y => congrArg (fun L => L y) hfg }

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actualHomologyHomeomorph
