import P040DG05LiteralCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
open PD04 DG01 DG01.RationalCap

theorem rawQ_trueTriangle (b : Bool) :
    rawQ 2 (trueTriangle b) = unitQ 2 (squareSimplex (planePerm b)) := by
  have h : trueTriangle b = ⇑(originalPlaneCubeSimplex 0 1 (planePerm b)) := by
    funext t
    simp [trueTriangle,originalPlaneCubeSimplex]
  rw [h,rawQ_on]
  rfl

theorem cubeQ_two : cubeQ 2 = rawQ 2 (trueTriangle false) - rawQ 2 (trueTriangle true) := by
  have e : (fun π => vertexMap (cubeVertex 2 π)) = originalPlaneCubeSimplex 0 1 := by
    funext π
    apply ContinuousMap.ext
    intro t
    simp [originalPlaneCubeSimplex]
    rfl
  rw [cubeQ,e,square_chain_expansion,map_sub,fromIntegerBasis_simplex,fromIntegerBasis_simplex,
    rawQ_trueTriangle,rawQ_trueTriangle]
  rfl

theorem normalProbe_two (A : (punctureQ 2).X 2 ⟶ coeff) :
    normalProbe 2 A (trueTriangle false) - normalProbe 2 A (trueTriangle true) =
    scalarCochain 2 A (cubeQ 2) := by
  rw [cubeQ_two,map_sub]
  rfl

theorem cubeQ_four_shuffle : cubeQ 4 =
    ∑ u : Shuffle22Index,
      (((blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1 : ℤ)) : ℚ) •
        rawQ 4 (cubeSimplexValue 4 (orderedBlock22 u)) := by
  change fromIntegerBasis 4 (cubeChain 4 fourOriginal) = _
  rw [original_four_cube_shuffle_expansion,map_sum]
  simp only [map_zsmul,fromIntegerBasis_simplex]
  apply Finset.sum_congr rfl
  intro u _
  change _ = _ • rawQ 4 (fourOriginal (orderedBlock22 u))
  rw [rawQ_on,Int.cast_smul_eq_zsmul]

def normalCochain22 (A : (punctureQ 2).X 2 ⟶ coeff) :
    (awQChains (TopCat.of (V 4))).X 2 ⟶ coeff :=
  (qPush (TopCat.ofHom (blockProj false))).f 2 ≫
    (qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2 ≫ A

theorem projectedFace22 (u : Shuffle22Index) (b : Bool) :
    ((qPush (TopCat.ofHom (blockProj b))).f 2).hom
      (unitQ 2 (DG01.RationalCap.awSelect (TopCat.of (V 4)) (awSelect22 b)
        ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u))))) =
      rawQ 2 (cube22Face u b) := by
  let σ := DG01.RationalCap.awSelect (TopCat.of (V 4)) (awSelect22 b)
    ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u)))
  let g := integralSingularSimplexMap 2 (blockProj b) σ
  have e : ⇑(integralSingularSimplexEquiv 2 _ g) = cube22Face u b := by
    funext t; ext i
    change cubeSimplexValue 4 _ (StdSimplex.map (awSelect22 b).toOrderHom t) (lrAxis b i) = _
    rw [awSelect22_vertex]
    exact cube22Face_four_readback _ _ _ _
  rw [←e,rawQ_on,Equiv.symm_apply_apply]
  exact unitQ_natural (blockProj b) 2 σ

theorem cap22_term (A : (punctureQ 2).X 2 ⟶ coeff) (u : Shuffle22Index) :
    ((qPush (TopCat.ofHom (blockProj true))).f 2).hom
      ((rationalAWChains (TopCat.of (V 4)) 2 2 (normalCochain22 A)).hom
        (unitQ 4 ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u))))) =
    normalProbe 2 A (cube22Face u false) • rawQ 2 (cube22Face u true) := by
  rw [cap_unitQ,map_smul]
  change (A.hom (((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2).hom
      (((qPush (TopCat.ofHom (blockProj false))).f 2).hom
        (unitQ 2 (DG01.RationalCap.awSelect (TopCat.of (V 4)) (awSelect22 false)
          ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u)))))))).down •
    ((qPush (TopCat.ofHom (blockProj true))).f 2).hom
      (unitQ 2 (DG01.RationalCap.awSelect (TopCat.of (V 4)) (awSelect22 true)
        ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u))))) = _
  rw [projectedFace22,projectedFace22]
  rfl

/-- The separate rank-two original rational AW cap formula on the
literal positive four-cube, with its own actual two-cube normalization. -/
theorem original_cap22_cube (A : (punctureQ 2).X 2 ⟶ coeff) :
    ((qPush (TopCat.ofHom (blockProj true))).f 2).hom
      ((rationalAWChains (TopCat.of (V 4)) 2 2 (normalCochain22 A)).hom (cubeQ 4)) =
    scalarCochain 2 A (cubeQ 2) • cubeQ 2 := by
  have h := normalFirst22_chain (normalProbe 2 A) (rawQ 2) (normalProbe_outside 2 A)
  rw [normalProbe_two,←cubeQ_two] at h
  rw [cubeQ_four_shuffle,map_sum,map_sum]
  have raw4 (u : Shuffle22Index) : rawQ 4 (cubeSimplexValue 4 (orderedBlock22 u)) =
      unitQ 4 ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u))) :=
    rawQ_on 4 (fourOriginal (orderedBlock22 u))
  simp only [map_smul,raw4,cap22_term,smul_smul]
  exact h

#print axioms original_cap22_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
