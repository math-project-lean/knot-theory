import P040DG05LocalAW
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD08DG03
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD01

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
open scoped BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
open PD04 DG01 DG01.RationalCap

def rawQ {X : Type} [TopologicalSpace X] (k : ℕ)
    (σ : StdSimplex ℝ (Fin (k+1)) → X) : (awQChains (TopCat.of X)).X k := by
  classical
  exact if h : Continuous σ then
    unitQ k ((integralSingularSimplexEquiv k X).symm ⟨σ,h⟩) else 0

theorem rawQ_on {X : Type} [TopologicalSpace X] (k : ℕ)
    (σ : C(StdSimplex ℝ (Fin (k+1)),X)) :
    rawQ k σ = unitQ k ((integralSingularSimplexEquiv k X).symm σ) := by
  simp [rawQ,σ.continuous]
  rfl

abbrev punctureQ (n : ℕ) := (qSubsetPair ({(0:V n)}ᶜ : Set (V n))).chainComplex coeff

def scalarCochain (n : ℕ) (A : (punctureQ n).X n ⟶ coeff) :
    (awQChains (TopCat.of (V n))).X n →ₗ[ℚ] ℚ where
  toFun z := (A.hom (((qSubsetπ ({(0:V n)}ᶜ : Set (V n))).f n).hom z)).down
  map_add' := by intro x y; simp only [map_add]; rfl
  map_smul' := by intro c x; simp only [map_smul]; rfl

def normalProbe (n : ℕ) (A : (punctureQ n).X n ⟶ coeff)
    (σ : StdSimplex ℝ (Fin (n+1)) → V n) : ℚ :=
  scalarCochain n A (rawQ n σ)

theorem normalProbe_outside (n : ℕ) (A : (punctureQ n).X n ⟶ coeff)
    (σ : StdSimplex ℝ (Fin (n+1)) → V n) (outside : ∀ t, σ t ≠ 0) :
    normalProbe n A σ = 0 := by
  classical
  by_cases hc : Continuous σ
  · let K := ({(0:V n)}ᶜ : Set (V n))
    let g : C(StdSimplex ℝ (Fin (n+1)),K) := ⟨fun t => ⟨σ t,outside t⟩,hc.subtype_mk _⟩
    let f := singularSubspaceInclusion K
    let s := (integralSingularSimplexEquiv n K).symm g
    have e : integralSingularSimplexMap n f s =
        (integralSingularSimplexEquiv n (V n)).symm ⟨σ,hc⟩ := by
      apply (integralSingularSimplexEquiv n (V n)).injective
      apply ContinuousMap.ext
      intro t
      rfl
    have h := ConcreteCategory.congr_hom
      (support_to_relative_zero (TopPair.ofSubset (X:=TopCat.of (V n)) K) n)
      (unitQ (X:=K) n s)
    change ((qSubsetπ K).f n).hom (((qPush (TopCat.ofHom f)).f n).hom (unitQ n s)) = 0 at h
    rw [unitQ_natural, e] at h
    change (A.hom (((qSubsetπ K).f n).hom (rawQ n σ))).down = 0
    simp only [rawQ,dif_pos hc]
    rw [h,map_zero]
    rfl
  · simp [normalProbe,rawQ,hc]

def cubeQ (n : ℕ) : (awQChains (TopCat.of (V n))).X n :=
  fromIntegerBasis n (cubeChain n (fun π => vertexMap (cubeVertex n π)))

theorem cubeQ_sum (n : ℕ) : cubeQ n =
    ∑ π : permN n, (((Equiv.Perm.sign π : ℤ) : ℚ)) •
      rawQ n (cubeSimplexValue n π) := by
  rw [cubeQ,rationalization_cube]
  apply Finset.sum_congr rfl
  intro π _
  change _ = (((Equiv.Perm.sign π : ℤ) : ℚ)) • rawQ n (vertexMap (cubeVertex n π))
  rw [rawQ_on]

theorem normalProbe_cube_sum (n : ℕ) (A : (punctureQ n).X n ⟶ coeff) :
    (∑ π : permN n, (((Equiv.Perm.sign π : ℤ) : ℚ)) *
      normalProbe n A (cubeSimplexValue n π)) = scalarCochain n A (cubeQ n) := by
  rw [cubeQ_sum,map_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [map_smul]
  rfl

theorem cap_unitQ (Y : TopCat.{0}) (p q : ℕ)
    (A : (awQChains Y).X p ⟶ coeff) (σ : simplex Y (p+q)) :
    (rationalAWChains Y p q A).hom (unitQ (p+q) σ) =
      (A.hom (unitQ p (awFaces Y p q σ).1)).down • unitQ q (awFaces Y p q σ).2 := by
  have h := ConcreteCategory.congr_hom (rationalAWChains_onSimplex Y p q A σ)
    (ULift.up (1 : ℚ))
  change (rationalAWChains Y p q A).hom (unitQ (p+q) σ) =
    ((TopCat.toSSet.obj Y).ιChainComplex (R:=coeff) (awFaces Y p q σ).2).hom
      (A.hom (unitQ p (awFaces Y p q σ).1)) at h
  rw [h]
  have hs (v : coeff) : v = v.down • (ULift.up (1:ℚ) : coeff) := by ext; simp
  calc
    _ = ((TopCat.toSSet.obj Y).ιChainComplex (R:=coeff) (awFaces Y p q σ).2).hom
        ((A.hom (unitQ p (awFaces Y p q σ).1)).down • (ULift.up (1:ℚ))) :=
      congrArg _ (hs _)
    _ = _ := by rw [map_smul]; rfl

def normalCochain44 (A : (punctureQ 4).X 4 ⟶ coeff) :
    (awQChains (TopCat.of (V 8))).X 4 ⟶ coeff :=
  (qPush (TopCat.ofHom (blockProj44 false))).f 4 ≫
    (qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4 ≫ A

theorem projectedFace44 (π : permN 8) (b : Bool) :
    ((qPush (TopCat.ofHom (blockProj44 b))).f 4).hom
      (unitQ 4 (DG01.RationalCap.awSelect (TopCat.of (V 8)) (awSelect44 b)
        ((integralSingularSimplexEquiv 8 _).symm (eightOriginal π)))) =
      rawQ 4 (awProjected44 π b) := by
  let σ := DG01.RationalCap.awSelect (TopCat.of (V 8)) (awSelect44 b)
    ((integralSingularSimplexEquiv 8 _).symm (eightOriginal π))
  let g := integralSingularSimplexMap 4 (blockProj44 b) σ
  have e : ⇑(integralSingularSimplexEquiv 4 _ g) = awProjected44 π b := by
    funext t; ext i
    change cubeSimplexValue 8 π (StdSimplex.map (awSelect44 b).toOrderHom t) (axis44 b i) = _
    rw [awSelect44_vertex]
    rfl
  rw [← e,rawQ_on,Equiv.symm_apply_apply]
  exact unitQ_natural (blockProj44 b) 4 σ

theorem cap44_term (A : (punctureQ 4).X 4 ⟶ coeff) (π : permN 8) :
    ((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom
      ((rationalAWChains (TopCat.of (V 8)) 4 4 (normalCochain44 A)).hom
        (unitQ 8 ((integralSingularSimplexEquiv 8 _).symm (eightOriginal π)))) =
    normalProbe 4 A (awProjected44 π false) • rawQ 4 (awProjected44 π true) := by
  rw [cap_unitQ,map_smul]
  change (A.hom (((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom
      (((qPush (TopCat.ofHom (blockProj44 false))).f 4).hom
        (unitQ 4 (DG01.RationalCap.awSelect (TopCat.of (V 8)) (awSelect44 false)
          ((integralSingularSimplexEquiv 8 _).symm (eightOriginal π))))))).down •
    ((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom
      (unitQ 4 (DG01.RationalCap.awSelect (TopCat.of (V 8)) (awSelect44 true)
        ((integralSingularSimplexEquiv 8 _).symm (eightOriginal π)))) = _
  rw [projectedFace44,projectedFace44]
  rfl

/-- The literal original rational AW cap on the positive eight-cube,
projected to its base block, is its own normal evaluation times the
literal original four-cube. No cap identity or normalization is assumed. -/
theorem original_cap44_cube (A : (punctureQ 4).X 4 ⟶ coeff) :
    ((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom
      ((rationalAWChains (TopCat.of (V 8)) 4 4 (normalCochain44 A)).hom (cubeQ 8)) =
    scalarCochain 4 A (cubeQ 4) • cubeQ 4 := by
  have h := normalFirst44_chain (normalProbe 4 A) (rawQ 4) (normalProbe_outside 4 A)
  rw [normalProbe_cube_sum,←cubeQ_sum] at h
  rw [cubeQ_sum,map_sum,map_sum]
  have raw8 (π : permN 8) : rawQ 8 (cubeSimplexValue 8 π) =
      unitQ 8 ((integralSingularSimplexEquiv 8 _).symm (eightOriginal π)) :=
    rawQ_on 8 (eightOriginal π)
  simp only [map_smul,raw8]
  change (∑ π : permN 8, (((Equiv.Perm.sign π : ℤ) : ℚ)) •
    ((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom
      ((rationalAWChains (TopCat.of (V 8)) 4 4 (normalCochain44 A)).hom
        (unitQ 8 ((integralSingularSimplexEquiv 8 _).symm (eightOriginal π))))) = _
  simp only [cap44_term,smul_smul]
  exact h

#print axioms original_cap44_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
