import CT04SharedLocalAndRelativePrimal
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalFourCubeBlockCalibration
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def vertexMap {n d : ℕ} (v : Fin (n+1) → V d) : C(StdSimplex ℝ (Fin (n+1)),V d) :=
  ⟨fun t => ∑ j,t.weights j • v j,continuous_finsetSum _ (fun j _ => (StdSimplex.continuous_weights_apply ℝ j).smul continuous_const)⟩
theorem vertexMap_reindex {m n d : ℕ} (v : Fin (n+1) → V d) (f : Fin (m+1) → Fin (n+1))
    (t : StdSimplex ℝ (Fin (m+1))) : vertexMap v (StdSimplex.map f t) = vertexMap (v ∘ f) t := by
  change (∑ j,(t.weights.mapDomain f) j • v j) = ∑ i,t.weights i • v (f i)
  calc
    _ = (t.weights.mapDomain f).sum (fun j a => a • v j) := (Finsupp.sum_fintype (t.weights.mapDomain f) (fun j a => a • v j) (fun j => zero_smul ℝ (v j))).symm
    _ = t.weights.sum (fun i a => a • v (f i)) := Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    _ = _ := Finsupp.sum_fintype t.weights (fun i a => a • v (f i)) (fun i => zero_smul ℝ (v (f i)))
def simplexOfVertices {n d : ℕ} (v : Fin (n+1) → V d) : integralSingularSimplex n (V d) :=
  (integralSingularSimplexEquiv n _).symm (vertexMap v)
theorem simplexOfVertices_face {n d : ℕ} (v : Fin (n+2) → V d) (i : Fin (n+2)) :
    ((TopCat.toSSet.obj (TopCat.of (V d))).δ i) (simplexOfVertices v) = simplexOfVertices (v ∘ i.succAbove) := by
  apply (integralSingularSimplexEquiv n _).injective
  apply ContinuousMap.ext; intro t
  exact vertexMap_reindex v i.succAbove t
theorem signed_cube_realization {d : ℕ} (π : Equiv.Perm (Fin d)) (t : StdSimplex ℝ (Fin (d+1))) :
    vertexMap (cubeVertex d π) t = cubeSimplexValue d π t := rfl
abbrev Shuffle22Index := Fin 6 × Bool × Bool
def interleave22 (s : Fin 6) : Equiv.Perm (Fin 4) :=
  let a := Equiv.swap (0:Fin 4) 1
  let b := Equiv.swap (1:Fin 4) 2
  let c := Equiv.swap (2:Fin 4) 3
  ![1,b,b*c,b*a,b*a*c,b*a*c*b] s
def blockAxes22 (a b : Bool) : Equiv.Perm (Fin 4) :=
  (if a then Equiv.swap (0:Fin 4) 1 else 1) * (if b then Equiv.swap (2:Fin 4) 3 else 1)
def orderedBlock22 (u : Shuffle22Index) := blockAxes22 u.2.1 u.2.2 * interleave22 u.1
def stepWord22 (u : Shuffle22Index) := fun i : Fin 4 => orderedBlock22 u i
private theorem blockWordsDistinct : ∀ u v : Shuffle22Index, stepWord22 u = stepWord22 v → u = v := by decide
theorem orderedBlock22_bijective : Bijective orderedBlock22 := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  exact ⟨fun u v h => blockWordsDistinct u v (congrArg DFunLike.coe h),by simp [Shuffle22Index,Fintype.card_perm,Nat.factorial]⟩
def shuffle22Equiv := Equiv.ofBijective orderedBlock22 orderedBlock22_bijective
def blockSign (b : Bool) : ℤ := if b then -1 else 1
def shuffleSign22 (s : Fin 6) : ℤ := ![1,-1,1,1,-1,1] s
theorem shuffle22_sign (u : Shuffle22Index) : (Equiv.Perm.sign (orderedBlock22 u) : ℤ) =
    blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1 := by
  rcases u with ⟨s,a,b⟩
  fin_cases s <;> cases a <;> cases b <;> norm_num [orderedBlock22,blockAxes22,interleave22,blockSign,shuffleSign22,Equiv.Perm.sign_swap]
theorem original_four_cube_shuffle_expansion {X : Type} [TopologicalSpace X] (g : Equiv.Perm (Fin 4) → C(StdSimplex ℝ (Fin 5),X)) :
    cubeChain 4 g = ∑ u : Shuffle22Index, (blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1) •
      integralSimplexChain 4 ((integralSingularSimplexEquiv 4 X).symm (g (orderedBlock22 u))) := by
  unfold cubeChain
  rw [← Equiv.sum_comp shuffle22Equiv]
  apply Finset.sum_congr rfl; intro u _
  change (Equiv.Perm.sign (orderedBlock22 u) : ℤ) • _ = _
  rw [shuffle22_sign]; rfl
def lrAxis (b : Bool) (i : Fin 2) : Fin 4 := if b then ⟨i.val+2,by omega⟩ else ⟨i.val,by omega⟩
def planePerm (b : Bool) : Equiv.Perm (Fin 2) := if b then Equiv.swap 0 1 else 1
def localPerm (u : Shuffle22Index) (b : Bool) := planePerm (if b then u.2.2 else u.2.1)
def prefix22 (s : Fin 6) (b : Bool) (j : Fin 5) : Fin 3 :=
  let p := (interleave22 s).symm
  let l := if (p (lrAxis b 0)).val < j.val then 1 else 0
  let r := if (p (lrAxis b 1)).val < j.val then 1 else 0
  ⟨l+r, by dsimp only [l,r]; split <;> split <;> decide⟩
private theorem prefix_region : ∀ (u : Shuffle22Index) (b : Bool) (j : Fin 5) (i : Fin 2),
    ((orderedBlock22 u).symm (lrAxis b i)).val < j.val ↔ ((localPerm u b).symm i).val < (prefix22 u.1 b j).val := by decide
theorem cubeVertex_block (u : Shuffle22Index) (b : Bool) (j : Fin 5) (i : Fin 2) :
    cubeVertex 4 (orderedBlock22 u) j (lrAxis b i) = cubeVertex 2 (localPerm u b) (prefix22 u.1 b j) i := by
  change (if _ then (1:ℝ) else -1) = (if _ then 1 else -1)
  by_cases h : ((orderedBlock22 u).symm (lrAxis b i)).val < j.val
  · simp [h,(prefix_region u b j i).1 h]
  · simp [h,mt (prefix_region u b j i).2 h]
theorem actual_four_cube_is_product_simplex (u : Shuffle22Index) (t : StdSimplex ℝ (Fin 5)) (b : Bool) (i : Fin 2) :
    cubeSimplexValue 4 (orderedBlock22 u) t (lrAxis b i) = cubeSimplexValue 2 (localPerm u b) (StdSimplex.map (prefix22 u.1 b) t) i := by
  rw [←signed_cube_realization (localPerm u b),vertexMap_reindex]
  change (∑ j,t.weights j • cubeVertex 4 (orderedBlock22 u) j) (lrAxis b i) =
    (∑ j,t.weights j • cubeVertex 2 (localPerm u b) (prefix22 u.1 b j)) i
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,PiLp.add_apply,PiLp.smul_apply,add_zero,cubeVertex_block]
def aw22 (b : Bool) (j : Fin 3) : Fin 5 := if b then ⟨j.val+2,by omega⟩ else ⟨j.val,by omega⟩
def cube22Face (u : Shuffle22Index) (b : Bool) (t : StdSimplex ℝ (Fin 3)) : V 2 :=
  cubeSimplexValue 2 (localPerm u b) (StdSimplex.map (prefix22 u.1 b ∘ aw22 b) t)
theorem cube22Face_four_readback (u : Shuffle22Index) (b : Bool) (t : StdSimplex ℝ (Fin 3)) (i : Fin 2) :
    cubeSimplexValue 4 (orderedBlock22 u) (StdSimplex.map (aw22 b) t) (lrAxis b i) = cube22Face u b t i := by
  rw [actual_four_cube_is_product_simplex]
  unfold cube22Face
  apply congrArg (fun v => cubeSimplexValue 2 (localPerm u b) v i)
  apply StdSimplex.ext
  exact Finsupp.mapDomain_comp.symm
private theorem missedAxis : ∀ (u : Shuffle22Index), u.1 ≠ 0 → ∃ i : Fin 2, ∀ j : Fin 3,
    ¬ ((localPerm u false).symm i).val < (prefix22 u.1 false (aw22 false j)).val := by decide
theorem mixed_front_outside_support (u : Shuffle22Index) (hs : u.1 ≠ 0) :
    ∃ i : Fin 2, ∀ t, cube22Face u false t i = -1 := by
  obtain ⟨i,hi⟩ := missedAxis u hs
  refine ⟨i,fun t => ?_⟩
  have hv (j : Fin 3) : cubeVertex 2 (localPerm u false) (prefix22 u.1 false (aw22 false j)) i = -1 := by
    change (if _ then (1:ℝ) else -1) = -1; rw [ite_eq_right (hi j)]
  have h : t.weights 0 + t.weights 1 + t.weights 2 = 1 := by
    have h' : (∑ j,t.weights j) = 1 := by simp
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h'
    rw [add_assoc]; exact h'
  unfold cube22Face; rw [←signed_cube_realization,vertexMap_reindex]
  simp [vertexMap,Fin.sum_univ_succ,Function.comp_def,hv]; linarith
private theorem straight_clock : ∀ (b : Bool) (j : Fin 3), prefix22 0 b (aw22 b j) = j := by decide
theorem straight_face_original (u : Shuffle22Index) (hs : u.1 = 0) (b : Bool) (t : StdSimplex ℝ (Fin 3)) :
    cube22Face u b t = cubeSimplexValue 2 (localPerm u b) t := by
  have h : prefix22 u.1 b ∘ aw22 b = id := by funext j; exact hs ▸ straight_clock b j
  simp [cube22Face,h,StdSimplex.map_id]
abbrev RawTriangle := StdSimplex ℝ (Fin 3) → V 2
def trueTriangle (b : Bool) : RawTriangle := cubeSimplexValue 2 (planePerm b)
def orderedTriangleValue (L : RawTriangle → ℤ) : ℤ := L (trueTriangle false) - L (trueTriangle true)
theorem actual_four_cube_AW_pairing (L R : RawTriangle → ℤ)
    (outside : ∀ σ, (∀ t, σ t ≠ 0) → L σ = 0) :
    (∑ u : Shuffle22Index, (blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1) *
      (L (cube22Face u false) * R (cube22Face u true))) = orderedTriangleValue L * orderedTriangleValue R := by
  have row (s : Fin 6) (a b : Bool) :
      (blockSign a * blockSign b * shuffleSign22 s) *
      (L (cube22Face (s,a,b) false) * R (cube22Face (s,a,b) true)) =
      if s = 0 then (blockSign a * blockSign b) * (L (trueTriangle a) * R (trueTriangle b)) else 0 := by
    by_cases h : s = 0
    · subst s
      have F : cube22Face (0,a,b) false = trueTriangle a := funext (straight_face_original _ rfl false)
      have G : cube22Face (0,a,b) true = trueTriangle b := funext (straight_face_original _ rfl true)
      simp [F,G,shuffleSign22]
    · obtain ⟨i,hi⟩ := mixed_front_outside_support (s,a,b) h
      have hz := outside (cube22Face (s,a,b) false) (fun t ht => by
        have q := hi t; rw [ht] at q; change (0:ℝ) = -1 at q; norm_num at q)
      simp [h,hz]
  simp only [Shuffle22Index,Fintype.sum_prod_type,row]
  simp [blockSign,orderedTriangleValue]
  ring

#print axioms original_four_cube_shuffle_expansion
#print axioms actual_four_cube_is_product_simplex
#print axioms actual_four_cube_AW_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalFourCubeBlockCalibration
