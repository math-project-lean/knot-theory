import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightCupSmallDenominator
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01 PD05
def eightFace (π : Equiv.Perm (Fin 8)) (i : Fin 9) : integralSingularSimplex 7 (V 8) :=
  ((TopCat.toSSet.obj (TopCat.of (V 8))).δ i) (simplexOfVertices (cubeVertex 8 π))
theorem eightFace_value (π : Equiv.Perm (Fin 8)) (i : Fin 9) (t : StdSimplex ℝ (Fin 8)) :
    (integralSingularSimplexEquiv 7 _ (eightFace π i)) t = vertexMap (cubeVertex 8 π ∘ i.succAbove) t := by
  unfold eightFace;rw [simplexOfVertices_face];simp [simplexOfVertices]
private theorem eight_endpoint_vertex (π : Equiv.Perm (Fin 8)) (endp : Bool) (j : Fin 8) :
    cubeVertex 8 π ((if endp then (8:Fin 9) else 0).succAbove j) (π (if endp then 7 else 0)) = (if endp then -1 else 1) := by
  cases endp <;> fin_cases j <;> norm_num [cubeVertex,Fin.succAbove]
theorem eight_endpoint_coordinate (π : Equiv.Perm (Fin 8)) (endp : Bool) (t : StdSimplex ℝ (Fin 8)) :
    (integralSingularSimplexEquiv 7 _ (eightFace π (if endp then 8 else 0))) t (π (if endp then 7 else 0)) = (if endp then -1 else 1) := by
  rw [eightFace_value]
  have eq := eight_endpoint_vertex π endp
  have ht := t.total_of_fintype
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at ht
  simp only [vertexMap,ContinuousMap.coe_mk,Fin.sum_univ_succ,Fin.sum_univ_zero,PiLp.add_apply,PiLp.smul_apply,Function.comp_apply,eq,smul_eq_mul]
  cases endp <;> simp_all <;> linarith
theorem eight_endpoint_small (π : Equiv.Perm (Fin 8)) (endp : Bool) :
    eightFace π (if endp then 8 else 0) ∈ (ambientSmallDenominator (X:=TopCat.of (V 8)) (blockZero44 false) (blockZero44 true)).obj _ := by
  let a : Fin 8 := π (if endp then 7 else 0)
  have cover (k : Fin 8) : ∃ (b : Bool) (i : Fin 4),axis44 b i = k := by
    fin_cases k
    · exact ⟨false,0,rfl⟩
    · exact ⟨false,1,rfl⟩
    · exact ⟨false,2,rfl⟩
    · exact ⟨false,3,rfl⟩
    · exact ⟨true,0,rfl⟩
    · exact ⟨true,1,rfl⟩
    · exact ⟨true,2,rfl⟩
    · exact ⟨true,3,rfl⟩
  obtain ⟨b,i,eq⟩ := cover a
  have avoid (t) : blockProj44 b ((integralSingularSimplexEquiv 7 _ (eightFace π (if endp then 8 else 0))) t) ≠ 0 := by
    intro h;have hi := congrArg (fun z : V 4 => z i) h
    change (integralSingularSimplexEquiv 7 _ (eightFace π (if endp then 8 else 0))) t (axis44 b i) = 0 at hi
    rw [eq] at hi; unfold a at hi
    rw [eight_endpoint_coordinate] at hi;cases endp <;> norm_num at hi
  apply (TopCat.mem_smallSingularSubcomplex_iff _ _ _).2
  cases b
  · exact ⟨0,fun _ ⟨t,ht⟩ => ht ▸ avoid t⟩
  · exact ⟨1,fun _ ⟨t,ht⟩ => ht ▸ avoid t⟩
#print axioms eight_endpoint_small
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
