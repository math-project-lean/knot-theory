import KnotHolonomy.ContractRevision20261109.SourceSubgroupCovering

/-!
Monodromy of the literal subgroup projection is the projection of actual
universal-cover path lifting. This uses the c55 quotient-path lifting API
directly. It does not use the unavailable later monodromy_eq_apply_one API.
The proof of naturality follows the same path-quotient comparison as the
first fibreMap_monodromy theorem in TauCeti d2083f0f... Functoriality.lean,
Apache-2.0 (The Tau Ceti contributors), without unrelated exported helpers.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace KnotHolonomy.ContractRevision20261109.SourceSubgroupCoverMonodromy
open TauCeti TauCeti.UniversalCover SourceSubgroupCovering
variable {X : Type*} [TopologicalSpace X]
variable [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
variable (x₀ : X) (H : Subgroup (FundamentalGroup X x₀))

def quotientProjectionMap : C(UniversalCover x₀,SubgroupQuotient x₀ H) :=
  ⟨subgroupQuotientMap x₀ H,continuous_quotient_mk'⟩

def quotientProjectionFiberMap (x : X) (e : (proj : UniversalCover x₀ → X) ⁻¹' {x}) :
    subgroupQuotientProj x₀ H ⁻¹' {x} :=
  ⟨subgroupQuotientMap x₀ H e.val,e.property⟩

theorem quotientProjectionFiberMap_monodromy {x y : X}
    (a : Path.Homotopic.Quotient x y) (e : (proj : UniversalCover x₀ → X) ⁻¹' {x}) :
    (subgroupProjection_isCovering x₀ H).monodromy a (quotientProjectionFiberMap x₀ H x e)=
      quotientProjectionFiberMap x₀ H y ((isCoveringMap x₀).monodromy a e) := by
  let hp := isCoveringMap x₀
  let hq := subgroupProjection_isCovering x₀ H
  let f := quotientProjectionMap x₀ H
  let Γ := hp.liftPathQuotient a e
  let q' : C(SubgroupQuotient x₀ H,X) := ⟨subgroupQuotientProj x₀ H,hq.continuous⟩
  let p' : C(UniversalCover x₀,X) := ⟨proj,hp.continuous⟩
  have hcomp : q'.comp f=p' := by
    ext u
    rfl
  apply hq.monodromy_eq_of_map_eq (Γ.map f)
  change (Γ.map f).map q'=_
  rw [←Path.Homotopic.Quotient.map_comp]
  refine eq_of_heq (HEq.trans (show HEq (Γ.map (q'.comp f)) (Γ.map p') by rw [hcomp]) ?_)
  rw [hp.map_liftPathQuotient a e]

theorem quotientProjectionFiberMap_basepoint :
    quotientProjectionFiberMap x₀ H x₀ (basepointLift x₀)=SubgroupQuotient.basepointFiber x₀ H := by
  apply Subtype.ext
  change subgroupQuotientMap x₀ H (basepointLift x₀).val=SubgroupQuotient.basepoint x₀ H
  rw [basepointLift_coe]
  rfl

theorem subgroupProjection_monodromy_basepoint (g : FundamentalGroup X x₀) :
    ((subgroupProjection_isCovering x₀ H).monodromy g.toPath
      (SubgroupQuotient.basepointFiber x₀ H)).val=
      subgroupQuotientMap x₀ H (g⁻¹ • (basepointLift x₀).val) := by
  rw [←quotientProjectionFiberMap_basepoint,quotientProjectionFiberMap_monodromy]
  change subgroupQuotientMap x₀ H (((isCoveringMap x₀).monodromy g.toPath (basepointLift x₀)).val)=_
  rw [monodromy_basepointLift]

#print axioms quotientProjectionFiberMap_monodromy
#print axioms subgroupProjection_monodromy_basepoint
end KnotHolonomy.ContractRevision20261109.SourceSubgroupCoverMonodromy
