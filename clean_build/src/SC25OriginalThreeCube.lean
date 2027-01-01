import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ModelWallConnectingClass
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalIntegralLiftRationalConnecting

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

def originalThreeFace (π : Equiv.Perm (Fin 3)) (i : Fin 4) :
    integralSingularSimplex 2 (PD04.V 3) :=
  (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of (PD04.V 3))) i)
    (PD04.simplexOfVertices (cubeVertex 3 π))

def originalThreeFaceSum (i : Fin 4) : (integralSingularChains (PD04.V 3)).X 2 :=
  ∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℤ) •
    integralSimplexChain 2 (originalThreeFace π i)

theorem originalThreeFaceSum_inner (i : Fin 4) (hi : 0 < i.val) (hj : i.val < 3) :
    originalThreeFaceSum i = 0 := by
  classical
  unfold originalThreeFaceSum
  apply Finset.sum_involution (fun π _ => π * PD04.faceSwap i hi hj)
  · intro π hπ
    rw [PD04.cube_sign_swapped]
    have hf := PD04.cube_face_swapped i hi hj π
    change originalThreeFace (π * PD04.faceSwap i hi hj) i = originalThreeFace π i at hf
    rw [hf]
    simp
  · intro π hπ hne he
    have hs : PD04.faceSwap i hi hj = 1 := by
      simpa [mul_assoc] using congrArg (fun a => π⁻¹ * a) he
    have hn := PD04.cube_sign_swapped i hi hj (1 : Equiv.Perm (Fin 3))
    have hv := congrArg (fun z : ℤˣ => (z : ℤ)) hn
    norm_num [hs] at hv
  · intro π hπ
    exact Finset.mem_univ _
  · intro π hπ
    simp [PD04.faceSwap, mul_assoc]

theorem originalThree_chain_boundary :
    ((integralSingularChains (PD04.V 3)).d 3 2).hom
      (cubeChain 3 PD06.threeOriginal) = originalThreeFaceSum 0 - originalThreeFaceSum 3 := by
  classical
  calc
    _ = ∑ i : Fin 4, (-1 : ℤ) ^ i.val • originalThreeFaceSum i := by
      simp only [cubeChain, map_sum, map_zsmul, integralSimplexChain_boundary,
        ← Finset.sum_zsmul, originalThreeFaceSum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro π hπ
      rw [smul_comm]
      rfl
    _ = originalThreeFaceSum 0 - originalThreeFaceSum 3 := by
      simp [Fin.sum_univ_succ, originalThreeFaceSum_inner (1 : Fin 4) (by decide) (by decide),
        originalThreeFaceSum_inner (2 : Fin 4) (by decide) (by decide), sub_eq_add_neg]

theorem originalThreeFace_value (π : Equiv.Perm (Fin 3)) (i : Fin 4)
    (t : Convexity.StdSimplex ℝ (Fin 3)) :
    integralSingularSimplexEquiv 2 (PD04.V 3) (originalThreeFace π i) t =
      PD04.vertexMap (cubeVertex 3 π ∘ i.succAbove) t := by
  unfold originalThreeFace
  rw [PD04.simplexOfVertices_face]
  simp only [PD04.simplexOfVertices, Equiv.apply_symm_apply]

theorem originalThree_endpoint_coordinate (π : Equiv.Perm (Fin 3)) (b : Bool)
    (t : Convexity.StdSimplex ℝ (Fin 3)) :
    (integralSingularSimplexEquiv 2 (PD04.V 3)
      (originalThreeFace π (if b then 3 else 0)) t).ofLp (π (if b then 2 else 0)) =
        if b then -1 else 1 := by
  rw [originalThreeFace_value]
  have hv : ∀ j : Fin 3,
      (cubeVertex 3 π ((if b then (3 : Fin 4) else 0).succAbove j)).ofLp
        (π (if b then 2 else 0)) = if b then (-1 : ℝ) else 1 := by
    intro j
    cases b <;> fin_cases j <;> norm_num [cubeVertex, Fin.succAbove]
  change (∑ j : Fin 3, t.weights j • cubeVertex 3 π
    ((if b then (3 : Fin 4) else 0).succAbove j)).ofLp (π (if b then 2 else 0)) = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv]
  rw [← Finset.sum_mul, t.total_of_fintype, one_mul]

theorem integralProjection_simplex_zero {X : Type} [TopologicalSpace X]
    (A : Set X) (k : ℕ) (σ : integralSingularSimplex k X)
    (hσ : ∀ t, integralSingularSimplexEquiv k X σ t ∈ A) :
    ((integralRelativeChainSequence A).g.f k).hom (integralSimplexChain k σ) = 0 := by
  let τ : C(Convexity.StdSimplex ℝ (Fin (k+1)), A) :=
    ⟨fun t => ⟨integralSingularSimplexEquiv k X σ t, hσ t⟩,
      (integralSingularSimplexEquiv k X σ).continuous.subtype_mk hσ⟩
  let τ' := (integralSingularSimplexEquiv k A).symm τ
  have he : integralSingularSimplexMap k (singularSubspaceInclusion A) τ' = σ := by
    apply (integralSingularSimplexEquiv k X).injective
    ext t
    rw [integralSingularSimplexMap_apply]
    rfl
  have h := congrArg (fun f => f.f k)
    (integralRelativeChainSequence A).zero
  have hv := ConcreteCategory.congr_hom h (integralSimplexChain k τ')
  change ((integralRelativeChainSequence A).g.f k).hom
    (((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom
      (integralSimplexChain k τ')) = 0 at hv
  rwa [integralSimplexChain_map, he] at hv

theorem originalThree_endpoint_zero (π : Equiv.Perm (Fin 3)) (b : Bool) :
    ((integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 3))).g.f 2).hom
      (integralSimplexChain 2 (originalThreeFace π (if b then 3 else 0))) = 0 := by
  apply integralProjection_simplex_zero
  intro t ht
  have h := congrArg (fun v : PD04.V 3 => v.ofLp (π (if b then 2 else 0))) ht
  rw [originalThree_endpoint_coordinate] at h
  cases b <;> norm_num at h

def originalThreeChain : (integralRelativeChains ({0}ᶜ : Set (PD04.V 3))).X 3 :=
  ((integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 3))).g.f 3).hom
    (cubeChain 3 PD06.threeOriginal)

theorem originalThreeChain_closed :
    ((integralRelativeChains ({0}ᶜ : Set (PD04.V 3))).d 3 2).hom originalThreeChain = 0 := by
  have h := ConcreteCategory.congr_hom
    ((integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 3))).g.comm 3 2)
    (cubeChain 3 PD06.threeOriginal)
  change ((integralRelativeChains ({0}ᶜ : Set (PD04.V 3))).d 3 2).hom originalThreeChain = _ at h
  rw [h]
  change ((integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 3))).g.f 2).hom
    (((integralSingularChains (PD04.V 3)).d 3 2).hom
      (cubeChain 3 PD06.threeOriginal)) = 0
  rw [originalThree_chain_boundary, map_sub]
  have he (b : Bool) :
      ((integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 3))).g.f 2).hom
        (originalThreeFaceSum (if b then 3 else 0)) = 0 := by
    simp only [originalThreeFaceSum, map_sum, map_zsmul, originalThree_endpoint_zero,
      zsmul_zero, Finset.sum_const_zero]
  rw [show (0 : Fin 4) = if false then 3 else 0 by rfl, he false,
    show (3 : Fin 4) = if true then 3 else 0 by rfl, he true, sub_self]

def originalThreeCycle : (integralRelativeChains ({0}ᶜ : Set (PD04.V 3))).cycles 3 :=
  (PD06.intCycleMorphism _ 2 originalThreeChain originalThreeChain_closed).hom 1

theorem originalThreeCycle_chain :
    (HomologicalComplex.iCycles (integralRelativeChains ({0}ᶜ : Set (PD04.V 3))) 3).hom
      originalThreeCycle = originalThreeChain :=
  PD06.intCycleMorphism_value _ 2 originalThreeChain originalThreeChain_closed

def originalThreeClass : integralLocalHomology 3 (0 : PD04.V 3) :=
  (HomologicalComplex.homologyπ (integralRelativeChains ({0}ᶜ : Set (PD04.V 3))) 3).hom
    originalThreeCycle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
