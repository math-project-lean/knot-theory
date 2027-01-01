import P040DG05BasisExt
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
open PD04 DG01 DG01.RationalCap

/-- The pre-existing positive integral plane functional, without an added choice of scale. -/
def planeIntegralFunctional : planePointChains.X 2 →ₗ[ℤ] ℤ :=
  Classical.choose actual_plane_integral_cocycle

theorem planeIntegralFunctional_closed (w : planePointChains.X 3) :
    planeIntegralFunctional ((planePointChains.d 3 2).hom w) = 0 :=
  (Classical.choose_spec actual_plane_integral_cocycle).1 w

theorem planeIntegralFunctional_one :
    planeIntegralFunctional (planeTwoProj (cubeChain 2 (originalPlaneCubeSimplex 0 1))) = 1 :=
  (Classical.choose_spec actual_plane_integral_cocycle).2

def planeAbsoluteFunctional : Chain 2 (V 2) →+ ULift.{0} ℚ where
  toFun c := ULift.up (planeIntegralFunctional (planeTwoProj c) : ℚ)
  map_zero' := by change ULift.up ((planeIntegralFunctional (planeTwoProj 0) : ℤ) : ℚ) = 0; rw [map_zero,map_zero]; rfl
  map_add' := by intro c d; change ULift.up ((planeIntegralFunctional (planeTwoProj (c+d)) : ℤ) : ℚ) = _; rw [map_add,map_add,Int.cast_add]; rfl

def planeRationalAbsolute : (awQChains (TopCat.of (V 2))).X 2 ⟶ coeff :=
  rationalCochainOnIntegral 2 planeAbsoluteFunctional

theorem planeRationalAbsolute_supported :
    (qPush (TopCat.ofHom (singularSubspaceInclusion ({(0:V 2)}ᶜ : Set (V 2))))).f 2 ≫
      planeRationalAbsolute = 0 := by
  apply qChain_hom_ext
  intro σ
  change planeRationalAbsolute.hom
    (((qPush (TopCat.ofHom (singularSubspaceInclusion ({(0:V 2)}ᶜ : Set (V 2))))).f 2).hom
      (unitQ 2 σ)) = 0
  rw [unitQ_natural]
  rw [planeRationalAbsolute,rationalCochainOnIntegral_unit]
  let g := integralSingularSimplexEquiv 2 (V 2)
    (integralSingularSimplexMap 2 (singularSubspaceInclusion ({(0:V 2)}ᶜ : Set (V 2))) σ)
  have hg : ∀ t, g t ≠ 0 := by
    intro t
    exact ((integralSingularSimplexEquiv 2 ({(0:V 2)}ᶜ : Set (V 2))) σ t).property
  have h := actualPlaneProbe_outside planeIntegralFunctional g hg
  rw [actualPlaneProbe_on] at h
  change planeIntegralFunctional (planeTwoProj
    (integralSimplexChain 2 ((integralSingularSimplexEquiv 2 (V 2)).symm g))) = 0 at h
  dsimp only [g] at h
  rw [Equiv.symm_apply_apply] at h
  change ULift.up (planeIntegralFunctional (planeTwoProj _) : ℚ) = (0:coeff)
  rw [h]
  rfl

def planeRationalNormalized : (punctureQ 2).X 2 ⟶ coeff :=
  pairDegreeDesc (TopPair.ofSubset (X:=TopCat.of (V 2)) ({(0:V 2)}ᶜ : Set (V 2))) 2
    planeRationalAbsolute planeRationalAbsolute_supported

theorem planeRationalNormalized_π :
    ((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2) ≫ planeRationalNormalized =
      planeRationalAbsolute :=
  pairDegreeDesc_π _ _ _ _

theorem planeRationalAbsolute_closed :
    (awQChains (TopCat.of (V 2))).d 3 2 ≫ planeRationalAbsolute = 0 := by
  apply qChain_hom_ext
  intro σ
  change planeRationalAbsolute.hom
    (((awQChains (TopCat.of (V 2))).d 3 2).hom (unitQ 3 σ)) = 0
  rw [← fromIntegerBasis_simplex,fromIntegerBasis_boundary]
  rw [planeRationalAbsolute,rationalCochainOnIntegral_readback]
  have h := ConcreteCategory.congr_hom
    ((integralRelativeChainSequence ({(0:V 2)}ᶜ : Set (V 2))).g.comm 3 2)
    (integralSimplexChain 3 σ)
  change ((planePointChains.d 3 2).hom
    (((integralRelativeChainSequence ({(0:V 2)}ᶜ : Set (V 2))).g.f 3).hom
      (integralSimplexChain 3 σ))) =
    planeTwoProj (((integralSingularChains (V 2)).d 3 2).hom (integralSimplexChain 3 σ)) at h
  change ULift.up (planeIntegralFunctional (planeTwoProj _) : ℚ) = (0:coeff)
  rw [←h,planeIntegralFunctional_closed]
  rfl

theorem planeRationalNormalized_closed :
    (punctureQ 2).d 3 2 ≫ planeRationalNormalized = 0 := by
  apply (cancel_epi ((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 3)).1
  rw [←Category.assoc,(qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).comm,
    Category.assoc,planeRationalNormalized_π,CategoryTheory.Limits.comp_zero]
  exact planeRationalAbsolute_closed

/-- The original positive two-cube has coefficient one for this actual rationalized cocycle. -/
theorem planeRationalNormalized_one : scalarCochain 2 planeRationalNormalized (cubeQ 2) = 1 := by
  have h := ConcreteCategory.congr_hom planeRationalNormalized_π (cubeQ 2)
  change planeRationalNormalized.hom
    (((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2).hom (cubeQ 2)) =
      planeRationalAbsolute.hom (cubeQ 2) at h
  change (planeRationalNormalized.hom
    (((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2).hom (cubeQ 2))).down = 1
  rw [h,planeRationalAbsolute,cubeQ,rationalCochainOnIntegral_readback]
  change (planeIntegralFunctional (planeTwoProj (cubeChain 2 (fun π => vertexMap (cubeVertex 2 π)))) : ℚ) = 1
  have e : (fun π => vertexMap (cubeVertex 2 π)) = originalPlaneCubeSimplex 0 1 := by
    funext π
    apply ContinuousMap.ext
    intro t
    simp [originalPlaneCubeSimplex]
    rfl
  rw [e,planeIntegralFunctional_one]
  rfl

/-- The independent rank-two cap computation, with its original positive integral normalization. -/
theorem actual_cap22_cube :
    ((qPush (TopCat.ofHom (blockProj true))).f 2).hom
      ((rationalAWChains (TopCat.of (V 4)) 2 2
        (normalCochain22 planeRationalNormalized)).hom (cubeQ 4)) = cubeQ 2 := by
  rw [original_cap22_cube,planeRationalNormalized_one,one_smul]

#print axioms planeRationalNormalized_closed
#print axioms planeRationalNormalized_one
#print axioms actual_cap22_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
