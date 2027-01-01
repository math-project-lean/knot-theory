import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCupSmallDenominator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04CubeInteriorFaceCancellation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01 PD05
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
  simp only [vertexMap,ContinuousMap.coe_mk,Fin.sum_univ_four,PiLp.add_apply,PiLp.smul_apply,Function.comp_apply,eq,smul_eq_mul]
  cases endp <;> simp_all
theorem four_endpoint_small (π : Equiv.Perm (Fin 4)) (endp : Bool) :
    fourFace π (if endp then 4 else 0) ∈ (ambientSmallDenominator (X:=TopCat.of (V 4)) (blockZero false) (blockZero true)).obj _ := by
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
#print axioms four_endpoint_small
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
