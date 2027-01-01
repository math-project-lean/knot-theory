import CT04OriginalFourSmallCocycle
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Function Set DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalFourSmallCycle
open CT04OriginalFourCubeBlockCalibration CT04OriginalTwoBlockIntegralProbe CT04OriginalFourSmallCocycle
section Faces
variable {n : ℕ}
def leftStep (i : Fin (n+1)) (ip : 0 < i.val) (il : i.val < n) : Fin n := ⟨i.val-1,by omega⟩
variable (i : Fin (n+1)) (ip : 0 < i.val) (il : i.val < n)
def rightStep : Fin n := ⟨i.val,il⟩
def faceSwap : Equiv.Perm (Fin n) := Equiv.swap (leftStep i ip il) (rightStep i il)
theorem distinct_steps : leftStep i ip il ≠ rightStep i il := by
  intro h; have hh := congrArg Fin.val h; change i.val-1 = i.val at hh; omega
theorem swap_cut_order (a : Fin n) (j : Fin (n+1)) (hj : j ≠ i) :
    (faceSwap i ip il a).val < j.val ↔ a.val < j.val := by
  have ji : j.val ≠ i.val := fun h => hj (Fin.ext h)
  by_cases h : a = leftStep i ip il
  · subst a; rw [faceSwap,Equiv.swap_apply_left]; change i.val < j.val ↔ i.val-1 < j.val; omega
  by_cases g : a = rightStep i il
  · subst a; rw [faceSwap,Equiv.swap_apply_right]; change i.val-1 < j.val ↔ i.val < j.val; omega
  rw [faceSwap,Equiv.swap_apply_of_ne_of_ne h g]
theorem cubeVertex_swap_off (π : Equiv.Perm (Fin n)) (j : Fin (n+1)) (hj : j ≠ i) :
    cubeVertex n (π * faceSwap i ip il) j = cubeVertex n π j := by
  ext a
  change (if ((faceSwap i ip il).symm (π.symm a)).val < j.val then (1:ℝ) else -1) = _
  have h : (faceSwap i ip il).symm = faceSwap i ip il := Equiv.symm_swap _ _
  rw [h]
  change (if _ then (1:ℝ) else -1) = (if (π.symm a).val < j.val then 1 else -1)
  by_cases hlt : (π.symm a).val < j.val
  · simp [hlt,(swap_cut_order i ip il _ j hj).2 hlt]
  · simp [hlt,mt (swap_cut_order i ip il _ j hj).1 hlt]
theorem cube_face_swapped {d : ℕ} (i : Fin (d+2)) (ip : 0 < i.val) (il : i.val < d+1) (π : Equiv.Perm (Fin (d+1))) :
    ((TopCat.toSSet.obj (TopCat.of (V (d+1)))).δ i) (simplexOfVertices (cubeVertex _ (π * faceSwap i ip il))) =
    ((TopCat.toSSet.obj (TopCat.of (V (d+1)))).δ i) (simplexOfVertices (cubeVertex _ π)) := by
  rw [simplexOfVertices_face,simplexOfVertices_face]
  apply congrArg simplexOfVertices
  funext j
  exact cubeVertex_swap_off i ip il π (i.succAbove j) (Fin.succAbove_ne _ _)
theorem cube_sign_swapped (π : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (π * faceSwap i ip il) : ℤˣ) = -Equiv.Perm.sign π := by
  simp [faceSwap,Equiv.Perm.sign_swap (distinct_steps i ip il)]
end Faces
def fourFace (π : Equiv.Perm (Fin 4)) (i : Fin 5) : integralSingularSimplex 3 (V 4) :=
  ((TopCat.toSSet.obj (TopCat.of (V 4))).δ i) (simplexOfVertices (cubeVertex 4 π))
theorem fourFace_value (π : Equiv.Perm (Fin 4)) (i : Fin 5) (t : StdSimplex ℝ (Fin 4)) :
    (integralSingularSimplexEquiv 3 _ (fourFace π i)) t = vertexMap (cubeVertex 4 π ∘ i.succAbove) t := by
  unfold fourFace;rw [simplexOfVertices_face];simp [simplexOfVertices]
private theorem four_endpoint_vertex (π : Equiv.Perm (Fin 4)) (endp : Bool) (j : Fin 4) :
    cubeVertex 4 π ((if endp then (4:Fin 5) else 0).succAbove j) (π (if endp then 3 else 0)) = (if endp then -1 else 1) := by
  cases endp <;> fin_cases j <;> norm_num [cubeVertex,Fin.succAbove]
theorem four_endpoint_coordinate (π : Equiv.Perm (Fin 4)) (endp : Bool) (t : StdSimplex ℝ (Fin 4)) :
    (integralSingularSimplexEquiv 3 _ (fourFace π (if endp then 4 else 0))) t (π (if endp then 3 else 0)) = (if endp then -1 else 1) := by
  rw [fourFace_value]
  have eq := four_endpoint_vertex π endp
  have ht := t.total_of_fintype
  simp only [Fin.sum_univ_four] at ht
  simp only [vertexMap,ContinuousMap.coe_mk,Function.comp_apply]
  cases endp <;> simp_all
theorem four_endpoint_small (π : Equiv.Perm (Fin 4)) (endp : Bool) :
    fourFace π (if endp then 4 else 0) ∈ ambient4D.obj _ := by
  let a : Fin 4 := π (if endp then 3 else 0)
  have cover (k : Fin 4) : ∃ (b : Bool) (i : Fin 2),lrAxis b i = k := by
    fin_cases k
    · exact ⟨false,0,rfl⟩
    · exact ⟨false,1,rfl⟩
    · exact ⟨true,0,rfl⟩
    · exact ⟨true,1,rfl⟩
  obtain ⟨b,i,eq⟩ := cover a
  have avoid (t) : blockProj b ((integralSingularSimplexEquiv 3 _ (fourFace π (if endp then 4 else 0))) t) ≠ 0 := by
    intro h;have hi := congrArg (fun z : V 2 => z i) h
    change (integralSingularSimplexEquiv 3 _ (fourFace π (if endp then 4 else 0))) t (lrAxis b i) = 0 at hi
    rw [eq] at hi; unfold a at hi
    rw [four_endpoint_coordinate] at hi;cases endp <;> norm_num at hi
  apply (TopCat.mem_smallSingularSubcomplex_iff _ _ _).2
  cases b
  · exact ⟨0,fun _ ⟨t,ht⟩ => ht ▸ avoid t⟩
  · exact ⟨1,fun _ ⟨t,ht⟩ => ht ▸ avoid t⟩

theorem small4_projection_kills (k : ℕ) (s : integralSingularSimplex k (V 4)) (hs : s ∈ ambient4D.obj _) :
    (((small4.chainComplexπ CZ).f k).hom) (integralSimplexChain k s) = 0 := by
  let t : small4.left.obj _ := ⟨s,hs⟩
  have h := SSet.ι_chainComplexMap_f small4.left small4.right small4.hom CZ t
  have v := ConcreteCategory.congr_hom h (ULift.up (1:ℤ))
  have z := ConcreteCategory.congr_hom
    (congrArg (fun f => HomologicalComplex.Hom.f f k) (small4.cokernelCoforkChainComplex CZ).condition)
    ((small4.left.ιChainComplex t (R:=CZ)).hom (ULift.up (1:ℤ)))
  exact (congrArg ((small4.chainComplexπ CZ).f k).hom v.symm).trans z
def fourFaceSum (i : Fin 5) : Chain 3 (V 4) := ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℤ) • integralSimplexChain 3 (fourFace π i)
private theorem innerSum (i : Fin 5) (ip : 0 < i.val) (il : i.val < 4) : fourFaceSum i = 0 := by
  classical
  let S := faceSwap i ip il
  unfold fourFaceSum
  apply Finset.sum_ninvolution (g := fun π : Equiv.Perm (Fin 4) => π * S)
  · intro π
    have hf : fourFace (π * S) i = fourFace π i := cube_face_swapped i ip il π
    have hs := congrArg (fun a : ℤˣ => (a:ℤ)) (cube_sign_swapped i ip il π)
    change ((Equiv.Perm.sign (π*S)):ℤ) = -((Equiv.Perm.sign π):ℤ) at hs
    rw [hs,hf];simp
  · intro π _ h
    exact distinct_steps i ip il (Equiv.mul_swap_eq_iff.mp h)
  · intro π;exact Finset.mem_univ _
  · intro π;exact Equiv.mul_swap_mul_self _ _ π
theorem fourCube_chain_boundary : ((integralSingularChains (V 4)).d 4 3).hom (cubeChain 4 fourOriginal) = fourFaceSum 0 + fourFaceSum 4 := by
  calc
    _ = ∑ i : Fin 5, (-1:ℤ)^i.val • fourFaceSum i := by
      unfold cubeChain
      simp only [map_sum,map_zsmul,integralSimplexChain_boundary,←Finset.sum_zsmul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro i _
      unfold fourFaceSum;rw [←Finset.sum_zsmul]
      apply Finset.sum_congr rfl;intro π _
      simp only [←mul_zsmul];rw [mul_comm];rfl
    _ = _ := by simp [Fin.sum_univ_succ,innerSum (1:Fin 5) (by decide) (by decide),innerSum (2:Fin 5) (by decide) (by decide),innerSum (3:Fin 5) (by decide) (by decide)]
def small4CubeChain := ((small4.chainComplexπ CZ).f 4).hom (cubeChain 4 fourOriginal)
theorem small4CubeCycle_closed : ((small4.chainComplex CZ).d 4 3).hom small4CubeChain = 0 := by
  have eq := ConcreteCategory.congr_hom ((small4.chainComplexπ CZ).comm 4 3) (cubeChain 4 fourOriginal)
  change _ = _ at eq
  calc
    _ = ((small4.chainComplexπ CZ).f 3).hom (((integralSingularChains _).d 4 3).hom (cubeChain 4 fourOriginal)) := eq
    _ = 0 := by
      rw [fourCube_chain_boundary,map_add]
      have z (b : Bool) : ((small4.chainComplexπ CZ).f 3).hom (fourFaceSum (if b then 4 else 0)) = 0 := by
        unfold fourFaceSum;rw [map_sum];apply Finset.sum_eq_zero;intro π _
        rw [map_zsmul,small4_projection_kills _ _ (four_endpoint_small π b)]; exact zsmul_zero _
      exact (congrArg₂ (·+·) (z false) (z true)).trans (zero_add _)
def small4CubeCycle : ((small4.chainComplex CZ).sc 4).g.hom.ker := by
  refine ⟨small4CubeChain,?_⟩
  change ((small4.chainComplex CZ).dFrom 4).hom small4CubeChain = 0
  rw [HomologicalComplex.dFrom_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl)]
  change (((small4.chainComplex CZ).xNextIso (show (ComplexShape.down ℕ).Rel 4 3 from rfl)).inv.hom) (((small4.chainComplex CZ).d 4 3).hom small4CubeChain) = 0
  rw [small4CubeCycle_closed];exact map_zero _
def small4CubeClass := moduleHomologyClass ((small4.chainComplex CZ).sc 4) small4CubeCycle

#print axioms fourCube_chain_boundary
#print axioms small4CubeCycle_closed
#print axioms small4CubeClass
#print KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalCubeFourLocalClass
#print KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass.actualOriginalCubeFourRelativeCycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalFourSmallCycle
