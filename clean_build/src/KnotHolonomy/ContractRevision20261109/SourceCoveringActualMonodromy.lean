import KnotHolonomy.ContractRevision20261109.SourceCoveringLoopCriterion

/-!
Two elementary actual path-lifting facts used in the native-cap local
identification: every point of a fibre is reached by monodromy when the
total space is path connected, and a literal commuting continuous map
between coverings intertwines their actual path lifts.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCoveringActualMonodromy

variable {E X A B : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace A] [TopologicalSpace B]
variable {p : E → X} {q : A → B} (hp : IsCoveringMap p) (hq : IsCoveringMap q)

theorem actualMonodromy_surjective [PathConnectedSpace E] {b : X} (e₀ : p ⁻¹' {b}) :
    Surjective (fun g : FundamentalGroup X b => hp.monodromy g.toPath e₀) := by
  intro e
  let Γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀.val e.val)
  let α := Γ.map ⟨p,hp.continuous⟩
  refine ⟨FundamentalGroup.fromPath (α.cast e₀.property.symm e.property.symm),?_⟩
  apply hp.monodromy_eq_of_map_eq Γ
  change α=(α.cast _ _).cast _ _
  rw [Path.Homotopic.Quotient.cast_cast]
  exact (eq_of_heq (α.cast_heq _ _)).symm

def actualCoverFiberMap (F : C(A,E)) (f : C(B,X)) (h : p ∘ F=f ∘ q)
    (b : B) (a : q ⁻¹' {b}) : p ⁻¹' {f b} :=
  ⟨F a.val,(congrFun h a.val).trans (congrArg f a.property)⟩

theorem actualCoverFiberMap_monodromy (F : C(A,E)) (f : C(B,X)) (h : p ∘ F=f ∘ q)
    {b c : B} (γ : Path.Homotopic.Quotient b c) (a : q ⁻¹' {b}) :
    hp.monodromy (γ.map f) (actualCoverFiberMap F f h b a)=
      actualCoverFiberMap F f h c (hq.monodromy γ a) := by
  let Γ := hq.liftPathQuotient γ a
  let p' : C(E,X) := ⟨p,hp.continuous⟩
  let q' : C(A,B) := ⟨q,hq.continuous⟩
  have hc : p'.comp F=f.comp q' := ContinuousMap.ext (congrFun h)
  apply hp.monodromy_eq_of_map_eq (Γ.map F)
  change (Γ.map F).map p'=_
  rw [←Path.Homotopic.Quotient.map_comp]
  refine eq_of_heq (HEq.trans (show HEq (Γ.map (p'.comp F))
    (Γ.map (f.comp q')) by rw [hc]) ?_)
  rw [Path.Homotopic.Quotient.map_comp,hq.map_liftPathQuotient,
    Path.Homotopic.Quotient.map_cast]
  exact ((γ.map f).cast_heq _ _).trans ((γ.map f).cast_heq _ _).symm

#print axioms actualMonodromy_surjective
#print axioms actualCoverFiberMap_monodromy
end KnotHolonomy.ContractRevision20261109.SourceCoveringActualMonodromy
