import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PositiveHalfCutBoundaryChain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Convexity DifferentialGeometry.Topology CategoryTheory
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01
variable {X : Type} [TopologicalSpace X] (B : Set X) (G : C(V 4,X)) (C : Set (GC01.Double B))
local notation "A" => cutDenom B ((inclusion B true) ⁻¹' C)
variable (bot : ∀ y,y 3 = -1 → G y ∈ B) (avoid : shellSet (capShellMaps B G) ⊆ Cᶜ)
def boundaryClockIntoCut (f : C(V 3,B)) : C(V 3,(A)) := ⟨fun y => ⟨(f y).val,Or.inl (f y).property⟩,by fun_prop⟩
theorem halfBoundary_at_originalPoint (p : B) (pC : inclusion B true p.val ∈ C)
    (f : C(V 3,B)) (raw : ∀ y,y 3 = -1 → G y = (f (tangentialProjection y)).val) :
    let a := boundaryInCut B ((inclusion B true) ⁻¹' C) p
    let Q := ((integralRelativeChainSequence ({a} : Set (A))ᶜ).g.f 3).hom
    Q (halfBoundary B G C bot avoid) = Q (((integralSingularChainMap (boundaryClockIntoCut B C f)).f 3).hom (cubeChain 3 threeOriginal)) := by
  let a := boundaryInCut B ((inclusion B true) ⁻¹' C) p
  let Q := ((integralRelativeChainSequence ({a} : Set (A))ᶜ).g.f 3).hom
  have om (π : permN 4) (b : Bool) (h : b = false ∨ π 3 ≠ 3) :
      Q (integralSimplexChain 3 (halfFace B G C bot avoid b π)) = 0 := by
    apply imageFace_quot_zero;intro t eq
    change (integralSingularSimplexEquiv 3 _ (halfFace B G C bot avoid b π)) t = a at eq
    have ee := congrArg (fun z : (A) => inclusion B true z.val) eq
    exact avoid ⟨true,b,π,h,t,ee⟩ pC
  have read (σ : permN 3) : integralSingularSimplexMap 3 (boundaryClockIntoCut B C f)
      ((integralSingularSimplexEquiv 3 _).symm (threeOriginal σ)) = halfFace B G C bot avoid true (lowerPerm σ) := by
    apply (integralSingularSimplexEquiv 3 _).injective;apply ContinuousMap.ext;intro t;apply Subtype.ext
    let y := (integralSingularSimplexEquiv 3 _ (fourFace (lowerPerm σ) 4)) t
    change (f (threeOriginal σ t)).val = G y
    rw [raw y (lowerFace_time σ t)]
    have hh := congrArg (fun g => (integralSingularSimplexEquiv 3 _ g) t) (bottomFace_threeSimplex σ)
    exact (congrArg (fun v => (f v).val) hh).symm
  change Q _ = Q _
  have z : Q (halfFaceSum B G C bot avoid false) = 0 := by
    unfold halfFaceSum;rw [map_sum];apply Finset.sum_eq_zero;intro π _
    rw [map_zsmul,om π false (Or.inl rfl)];exact zsmul_zero _
  rw [halfBoundary,map_add,z,zero_add]
  unfold halfFaceSum cubeChain
  simp only [map_sum,map_zsmul,integralSimplexChain_map,read]
  let F := fun π : permN 4 => (Equiv.Perm.sign π : ℤ) • Q (integralSimplexChain 3 (halfFace B G C bot avoid true π))
  change (∑ π,F π) = _
  rw [sum_preserved_blocks 3 1 F]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro σ _
    have only : (Finset.univ : Finset (permN 1)) = {1} := by ext j;simp [Subsingleton.elim j 1]
    rw [only,Finset.sum_singleton]
    change (Equiv.Perm.sign (lowerPerm σ) : ℤ) • _ = _
    rw [lowerPerm_sign];rfl
  · rintro π ⟨i,hi⟩
    have neq : π 3 ≠ 3 := by
      intro eq
      have ff : π.symm (Fin.castAdd 1 i) = 3 := Fin.ext (by have hh := (π.symm (Fin.castAdd 1 i)).isLt;change (π.symm (Fin.castAdd 1 i)).val = 3;omega)
      have gg := congrArg π ff
      rw [Equiv.apply_symm_apply,eq] at gg
      have val := congrArg Fin.val gg
      change i.val = 3 at val
      omega
    unfold F;rw [om π true (Or.inr neq)];exact zsmul_zero _
#print axioms halfBoundary_at_originalPoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
