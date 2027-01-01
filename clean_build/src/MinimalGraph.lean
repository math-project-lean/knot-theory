import HilbertBlockEstimates

/-! The graph closure of the given two maps on the same algebraic core.
No injectivity, regularity or ellipticity of a completion is assumed. -/
noncomputable section
namespace Knot036.Minimal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 530000
set_option linter.unusedSectionVars false

variable {ι H K : Type*} [AddCommGroup ι] [Module ℝ ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (u : ι →ₗ[ℝ] H) (d : ι →ₗ[ℝ] K)

def pair : ι →ₗ[ℝ] WithLp 2 (H × K) :=
  (WithLp.linearEquiv 2 ℝ (H × K)).symm.toLinearMap.comp (u.prod d)

abbrev graph := (LinearMap.range (pair u d)).topologicalClosure

def embed : ι →ₗ[ℝ] graph u d :=
  (pair u d).codRestrict _ (fun x => (LinearMap.range (pair u d)).le_topologicalClosure
    (LinearMap.mem_range_self _ _))

def value : graph u d →L[ℝ] H :=
  (WithLp.fstL 2 ℝ H K).comp (graph u d).subtypeL

def output : graph u d →L[ℝ] K :=
  (WithLp.sndL 2 ℝ H K).comp (graph u d).subtypeL

theorem value_embed (x : ι) : value u d (embed u d x) = u x := rfl

theorem output_embed (x : ι) : output u d (embed u d x) = d x := rfl

theorem complete : CompleteSpace (graph u d) :=
  (LinearMap.range (pair u d)).isClosed_topologicalClosure.isComplete.completeSpace_coe

theorem dense : DenseRange (embed u d) := by
  intro x
  have h : x.val ∈ closure (Set.range (pair u d)) := x.property
  rw [closure_subtype]
  refine closure_mono ?_ h
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨i,rfl⟩,rfl⟩

theorem norm_sq (x : graph u d) :
    ‖x‖ ^ 2 = ‖value u d x‖ ^ 2 + ‖output u d x‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 x.val

theorem control (x : graph u d) :
    ‖x‖ ≤ ‖value u d x‖ + ‖output u d x‖ := by
  have h := norm_sq u d x
  nlinarith [mul_nonneg (norm_nonneg (value u d x)) (norm_nonneg (output u d x)),
    norm_nonneg (value u d x),norm_nonneg (output u d x)]

#print axioms dense
#print axioms complete
#print axioms norm_sq
#print axioms control
end Knot036.Minimal
end
