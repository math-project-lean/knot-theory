import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
A loop lies in the ACTUAL induced fundamental-group range of a covering
exactly when its actual path lift closes. This supplies the concrete
range witness needed by the lifting criterion, not an assumed cover
classification. The subsequent conditional lift helper remains distinct
from the application to the internally constructed SOURCE cap charts.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace KnotHolonomy.ContractRevision20261109.SourceCoveringLoopCriterion
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
variable {p : E → X} (hp : IsCoveringMap p)

theorem loop_mem_projection_range_iff (b : X) (e : p ⁻¹' {b})
    (g : FundamentalGroup X b) :
    g∈(FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ e.property).range ↔
      hp.monodromy g.toPath e=e := by
  constructor
  · rintro ⟨a,rfl⟩
    apply hp.monodromy_eq_of_map_eq a.toPath
    simp only [FundamentalGroup.mapOfEq_apply]
    change a.toPath.map ⟨p,hp.continuous⟩=
      ((a.toPath.map ⟨p,hp.continuous⟩).cast _ _).cast _ _
    rw [Path.Homotopic.Quotient.cast_cast]
    exact (eq_of_heq ((a.toPath.map ⟨p,hp.continuous⟩).cast_heq _ _)).symm
  · intro h
    let Γ := hp.liftPathQuotient g.toPath e
    have he : (hp.monodromy g.toPath e).val=e.val := congrArg Subtype.val h
    refine ⟨FundamentalGroup.fromPath (Γ.cast rfl he.symm),?_⟩
    simp only [FundamentalGroup.mapOfEq_apply]
    change ((Γ.cast rfl he.symm).map ⟨p,hp.continuous⟩).cast _ _=g.toPath
    rw [Path.Homotopic.Quotient.map_cast]
    change (((hp.liftPathQuotient g.toPath e).map ⟨p,hp.continuous⟩).cast _ _).cast _ _=g.toPath
    rw [hp.map_liftPathQuotient,Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_cast]
    exact eq_of_heq (g.toPath.cast_heq _ _)

theorem monodromy_transported_loop_fixed_iff {b c : X}
    (a : Path.Homotopic.Quotient b c) (g : Path.Homotopic.Quotient c c)
    (e : p ⁻¹' {b}) :
    hp.monodromy g (hp.monodromy a e)=hp.monodromy a e ↔
      hp.monodromy (a.trans (g.trans a.symm)) e=e := by
  have hout : hp.monodromy (a.trans (g.trans a.symm)) e=
      hp.monodromy a.symm (hp.monodromy g (hp.monodromy a e)) := by
    rw [hp.monodromy_trans_apply,hp.monodromy_trans_apply]
  have hinv : hp.monodromy a.symm (hp.monodromy a e)=e := by
    rw [←hp.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,hp.monodromy_refl]
    rfl
  constructor
  · intro h
    rw [hout,h,hinv]
  · intro h
    apply (hp.monodromy_bijective a.symm).1
    exact (hout.symm.trans h).trans hinv.symm

/-- A conditional implementation of the usual lifting criterion with
actual monodromy closure as its explicit, still-to-be-supplied premise. -/
theorem existsUnique_lift_of_mapped_loops_close
    {A : Type*} [TopologicalSpace A] [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A,X)) (a₀ : A) (e₀ : E) (he : p e₀=f a₀)
    (hclose : ∀ g : FundamentalGroup A a₀,
      hp.monodromy (FundamentalGroup.map f a₀ g).toPath
        (⟨e₀,he⟩ : p ⁻¹' {f a₀})=⟨e₀,he⟩) :
    ∃! F : C(A,E), F a₀=e₀ ∧ p ∘ F=f := by
  apply hp.existsUnique_continuousMap_lifts_of_range_le he
  rintro g ⟨a,rfl⟩
  exact (loop_mem_projection_range_iff hp (f a₀) ⟨e₀,he⟩ _).mpr (hclose a)

#print axioms loop_mem_projection_range_iff
#print axioms monodromy_transported_loop_fixed_iff
#print axioms existsUnique_lift_of_mapped_loops_close
end KnotHolonomy.ContractRevision20261109.SourceCoveringLoopCriterion
