import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ReflectionJets
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def normalProjection4 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) 1))

def normalRescale4 (a : ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  a • normalProjection4 + (ContinuousLinearMap.id ℝ _ - normalProjection4)

theorem normalProjection4_zero_coordinate (z : EuclideanSpace ℝ (Fin 4)) :
    (normalProjection4 z).ofLp 0 = z.ofLp 0 := by
  change z.ofLp 0 * (Pi.single (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) (1 : ℝ)) 0 = z.ofLp 0
  simp

theorem normalRescale4_zero_coordinate (a : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    (normalRescale4 a z).ofLp 0 = a * z.ofLp 0 := by
  change a * (normalProjection4 z).ofLp 0 + (z.ofLp 0 - (normalProjection4 z).ofLp 0) = _
  rw [normalProjection4_zero_coordinate]
  ring

theorem normalRescale4_boundary_fixed (a : ℝ) (z : EuclideanSpace ℝ (Fin 4))
    (hz : z.ofLp 0 = 0) : normalRescale4 a z = z := by
  have hP : normalProjection4 z = 0 := by
    change z.ofLp 0 • WithLp.toLp 2 (Pi.single (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) (1 : ℝ)) = 0
    rw [hz,zero_smul]
  change a • normalProjection4 z + (z - normalProjection4 z) = z
  rw [hP,smul_zero,sub_zero,zero_add]

theorem reflectionNode_rescale_maps_halfspace (N : ℕ) (j : Fin (N+1))
    (z : EuclideanSpace ℝ (Fin 4)) (hz : z.ofLp 0 ≤ 0) :
    0 ≤ (normalRescale4 (reflectionNode N j) z).ofLp 0 := by
  rw [normalRescale4_zero_coordinate]
  exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt (reflectionNode_negative N j)) hz

/-- Mixed-jet reproduction for the literal four-dimensional rescaling maps. -/
theorem normalRescale4_reflection_jet
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N m : ℕ) (hm : m ≤ N)
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin 4)) F) :
    (∑ j : Fin (N+1), reflectionWeights N j •
      P.compContinuousLinearMap (fun _ => normalRescale4 (reflectionNode N j))) = P := by
  ext v
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h := reflectionWeights_multilinear_jet N m hm P
    (fun i => normalProjection4 (v i)) (fun i => v i - normalProjection4 (v i))
  have heq : (fun i => normalProjection4 (v i)) +
      (fun i => v i - normalProjection4 (v i)) = v := by
    funext i
    change normalProjection4 (v i) + (v i - normalProjection4 (v i)) = v i
    abel
  rw [heq] at h
  exact h

#print axioms normalRescale4_boundary_fixed
#print axioms reflectionNode_rescale_maps_halfspace
#print axioms normalRescale4_reflection_jet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
