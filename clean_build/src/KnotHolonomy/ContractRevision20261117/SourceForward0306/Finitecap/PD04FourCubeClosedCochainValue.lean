import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralAW22Closed
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01
def blockProj (b : Bool) : C(V 4,V 2) :=
  ⟨fun x => WithLp.toLp 2 (fun i => x (lrAxis b i)),by fun_prop⟩
def physicalTwoProbe (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (b : Bool) : Chain 2 (V 4) →ₗ[ℤ] ℤ :=
  L.comp (planeTwoProj.comp ((integralSingularChainMap (blockProj b)).f 2).hom)
theorem physicalTwoProbe_closed (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (hl : ∀ w,L ((planePointChains.d 3 2).hom w) = 0) (b : Bool) (w : Chain 3 (V 4)) :
    physicalTwoProbe L b (((integralSingularChains _).d 3 2).hom w) = 0 := by
  let m := integralSingularChainMap (blockProj b) ≫ (integralRelativeChainSequence ({(0:V 2)}ᶜ)).g
  have eq := ConcreteCategory.congr_hom (m.comm 3 2) w
  exact (congrArg L eq.symm).trans (hl _)
def fourOriginal (π : Equiv.Perm (Fin 4)) := vertexMap (cubeVertex 4 π)
def awSelect22 (b : Bool) : ⦋2⦌ ⟶ ⦋4⦌ := if b then awBack 2 2 else awFront 2 2
theorem awSelect22_vertex (b : Bool) : ⇑(awSelect22 b).toOrderHom = aw22 b := by
  funext i; cases b <;> apply Fin.ext <;> dsimp [awSelect22,aw22,awFront,awBack] <;> omega
theorem physicalTwoProbe_readback (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (u : Shuffle22Index) (b : Bool) :
    physicalTwoProbe L b (integralSimplexChain 2 (awSelect (TopCat.of (V 4)) (awSelect22 b) ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u))))) =
      actualPlaneProbe L (cube22Face u b) := by
  let σ := awSelect (TopCat.of (V 4)) (awSelect22 b) ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u)))
  let g := integralSingularSimplexMap 2 (blockProj b) σ
  have e : ⇑(integralSingularSimplexEquiv 2 _ g) = cube22Face u b := by
    funext t;ext i
    change cubeSimplexValue 4 _ (StdSimplex.map (awSelect22 b).toOrderHom t) (lrAxis b i) = _
    rw [awSelect22_vertex];exact cube22Face_four_readback _ _ _ _
  rw [←e,actualPlaneProbe_on,Equiv.symm_apply_apply]
  change L (planeTwoProj (((integralSingularChainMap (blockProj b)).f 2).hom (integralSimplexChain 2 σ))) = _
  rw [integralSimplexChain_map]
theorem actual_four_closed_cup_plus_one : ∃ Z : Chain 4 (V 4) →ₗ[ℤ] ℤ,
    (∀ w, Z (((integralSingularChains _).d 5 4).hom w) = 0) ∧ Z (cubeChain 4 fourOriginal) = 1 := by
  obtain ⟨L,cl,h⟩ := actual_four_probe_positive
  refine ⟨z22Cup (physicalTwoProbe L false) (physicalTwoProbe L true),
    z22Cup_closed _ _ (physicalTwoProbe_closed L cl false) (physicalTwoProbe_closed L cl true),?_⟩
  rw [original_four_cube_shuffle_expansion,map_sum]
  simp only [map_zsmul,zsmul_eq_mul,z22Cup_simplex,z22Val]
  convert h using 1
  apply Finset.sum_congr rfl;intro u _
  rw [←physicalTwoProbe_readback L u false,←physicalTwoProbe_readback L u true];rfl
#print axioms actual_four_closed_cup_plus_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
