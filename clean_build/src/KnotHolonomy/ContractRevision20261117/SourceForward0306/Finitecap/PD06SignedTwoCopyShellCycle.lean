import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalCubeWallLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
variable {Y : Type} [TopologicalSpace Y]
def shellSet (g : Bool → C(V 4,Y)) : Set Y :=
  {z | ∃ (side b : Bool) (π : permN 4), (b = false ∨ π 3 ≠ 3) ∧
    z ∈ range (fun t => g side ((integralSingularSimplexEquiv 3 _ (fourFace π (if b then 4 else 0))) t))}
theorem imageFace_quot_zero {A : Set Y} (s : integralSingularSimplex 3 Y)
    (ins : ∀ t,(integralSingularSimplexEquiv 3 _ s) t ∈ A) :
    ((integralRelativeChainSequence A).g.f 3).hom (integralSimplexChain 3 s) = 0 := by
  let t : integralSingularSimplex 3 A := (integralSingularSimplexEquiv 3 _).symm
    ⟨fun a => ⟨(integralSingularSimplexEquiv 3 _ s) a,ins a⟩,by fun_prop⟩
  have h : integralSingularSimplexMap 3 (singularSubspaceInclusion A) t = s := by
    apply (integralSingularSimplexEquiv 3 _).injective;ext a;rfl
  rw [←h,←integralSimplexChain_map]
  exact ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f 3) (integralRelativeChainSequence A).zero) _
def shellPush (g : Bool → C(V 4,Y)) (s : Bool) :=
  ((integralRelativeChainSequence (shellSet g)).g.f 3).hom.comp ((integralSingularChainMap (g s)).f 3).hom
theorem shellPush_simplex (g : Bool → C(V 4,Y)) (side : Bool) (σ : integralSingularSimplex 3 (V 4)) :
    shellPush g side (integralSimplexChain 3 σ) = ((integralRelativeChainSequence (shellSet g)).g.f 3).hom
      (integralSimplexChain 3 (integralSingularSimplexMap 3 (g side) σ)) := by
  apply congrArg ((integralRelativeChainSequence (shellSet g)).g.f 3).hom
  exact integralSimplexChain_map 3 (g side) σ
theorem shellPiece_equal (g : Bool → C(V 4,Y)) (glue : ∀ y,y 3 = -1 → g true y = g false y) (π : permN 4) (b : Bool) :
    shellPush g true (integralSimplexChain 3 (fourFace π (if b then 4 else 0))) =
    shellPush g false (integralSimplexChain 3 (fourFace π (if b then 4 else 0))) := by
  by_cases hh : b = false ∨ π 3 ≠ 3
  · have z (side : Bool) : shellPush g side (integralSimplexChain 3 (fourFace π (if b then 4 else 0))) = 0 := by
      rw [shellPush_simplex]
      apply imageFace_quot_zero;intro t;exact ⟨side,b,π,hh,t,rfl⟩
    rw [z true,z false]
  · push_neg at hh
    simp only [Bool.not_eq_false] at hh
    obtain ⟨rfl,eq⟩ := hh
    rw [shellPush_simplex,shellPush_simplex]
    apply congrArg ((integralRelativeChainSequence (shellSet g)).g.f 3).hom
    apply congrArg (integralSimplexChain 3)
    apply (integralSingularSimplexEquiv 3 _).injective
    apply ContinuousMap.ext;intro t
    change g true ((integralSingularSimplexEquiv 3 _ (fourFace π 4)) t) = g false ((integralSingularSimplexEquiv 3 _ (fourFace π 4)) t)
    apply glue
    have z := four_endpoint_coordinate π true t;simpa [eq] using z
def twoCopyCube (g : Bool → C(V 4,Y)) :=
    ((integralSingularChainMap (g true)).f 4).hom (cubeChain 4 fourOriginal) -
    ((integralSingularChainMap (g false)).f 4).hom (cubeChain 4 fourOriginal)
theorem twoCopy_boundary_in_shell (g : Bool → C(V 4,Y)) (glue : ∀ y,y 3 = -1 → g true y = g false y) :
    ((integralRelativeChainSequence (shellSet g)).g.f 3).hom (((integralSingularChains Y).d 4 3).hom (twoCopyCube g)) = 0 := by
  let s := (integralSingularChains (V 4)).d 4 3
  have h (i : Bool) := ConcreteCategory.congr_hom ((integralSingularChainMap (g i)).comm 4 3) (cubeChain 4 fourOriginal)
  change ∀ i,((integralSingularChains Y).d 4 3).hom (((integralSingularChainMap (g i)).f 4).hom (cubeChain 4 fourOriginal)) =
    ((integralSingularChainMap (g i)).f 3).hom (s.hom (cubeChain 4 fourOriginal)) at h
  dsimp only [s] at h
  unfold twoCopyCube;rw [map_sub,map_sub,sub_eq_zero,h true,h false,fourCube_chain_boundary]
  change shellPush g true (fourFaceSum 0 + fourFaceSum 4) = shellPush g false _
  simp only [map_add];congr 1
  · unfold fourFaceSum;simp only [map_sum,map_zsmul];apply Finset.sum_congr rfl;intro π _;exact congrArg (fun c => (Equiv.Perm.sign π : ℤ) • c) (shellPiece_equal g glue π false)
  · unfold fourFaceSum;simp only [map_sum,map_zsmul];apply Finset.sum_congr rfl;intro π _;exact congrArg (fun c => (Equiv.Perm.sign π : ℤ) • c) (shellPiece_equal g glue π true)
#print axioms twoCopy_boundary_in_shell
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
