import Pro002Resume.OriginalEndRankOneNativeSmoothRead
import Pro002Resume.OriginalEndColorSmoothRead
import Pro002Resume.OriginalNativeOneFormSmoothCriterion
import Pro002Resume.OriginalEndJointRankOneCoefficients

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndRankOneNativeSmoothRead Pro002Resume.OriginalEndColorSmoothRead
open Pro002Resume.OriginalNativeOneFormSmoothCriterion
open Pro002Resume.OriginalEndJointRankOneCoefficients
open scoped Topology Manifold ContDiff Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace Pro002Resume.OriginalEndSmoothExtendedSlice

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

/-- Every fixed-time original rank-one end read is the literal original
smooth extended boundary field. Its fieldCoordinates are exactly the
concrete joint end coefficients, for every cone parameter and anchor.
Neither value/output L2 nor native inverse admission is asserted here. -/
theorem original_smooth_rank_one_end_slice_has_its_same_smooth_extended_field
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) (t : ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let Kb := ASDGeometry.endKnot (K := K) side
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∃ f : FixedCone.SmoothExtended Kb,
        (∀ b, f.1 b = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient E side (actualEndSlice G side t b)
            (T (actualEndSlice G side t b) (fun _ =>
              ASDGeometry.endVector G side (b.val,t)
                (actual_boundary_cylinder_is_off_surface G side (b,t)) (0,1))))) ∧
        (∀ b v, f.2 b v = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient E side (actualEndSlice G side t b)
            (T (actualEndSlice G side t b) (fun _ =>
              ASDGeometry.endVector G side (b.val,t)
                (actual_boundary_cylinder_is_off_surface G side (b,t)) (v,0))))) ∧
        (∀ (nu : ℝ) (z₀ : Circle) b,
          FixedCone.fieldCoordinates Kb nu z₀ (FixedCone.smoothNativeField Kb f) b =
            actualEndRankOneCoefficients E side nu z₀ T (b,t)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro Kb T hT
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb
  let q : B → ASDGeometry.Complement G := actualEndSlice G side t
  let I := AdjointModelIdentification.modelIdentification.val
  let τ : B → SU2HilbertTrace.HilbertSU2 := fun b =>
    I (originalActualAdjointEndCoefficient E side (q b)
      (T (q b) (fun _ => ASDGeometry.endVector G side (b.val,t)
        (actual_boundary_cylinder_is_off_surface G side (b,t)) (0,1))))
  let β : ∀ b : B, TangentSpace (𝓡 3) b →L[ℝ] SU2HilbertTrace.HilbertSU2 := fun b =>
    I.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((originalActualAdjointEndCoefficientLinear E side (q b)).comp
        (((ContinuousMultilinearMap.ofSubsingleton ℝ
          (TangentSpace (𝓡 4) (q b)) (ASDAdjoint.Fiber E (q b)) (0 : Fin 1)).symm
            (T (q b))).comp (mfderiv (𝓡 3) (𝓡 4) (actualEndSlice G side t) b)))
  have hβvalue (b : B) (v : TangentSpace (𝓡 3) b) :
      β b v = I (originalActualAdjointEndCoefficient E side (q b)
        (T (q b) (fun _ => ASDGeometry.endVector G side (b.val,t)
          (actual_boundary_cylinder_is_off_surface G side (b,t)) (v,0)))) := by
    change I (originalActualAdjointEndCoefficient E side (q b)
      (T (q b) (fun _ => mfderiv (𝓡 3) (𝓡 4) (actualEndSlice G side t) b v))) = _
    rw [actualEndSlice_derivative_is_original_endVector]
  have hτ : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ τ :=
    original_end_color_of_native_smooth_map (𝓡 3) E J side q _
      (original_smooth_rank_one_temporal_end_evaluation_is_native_smooth E J side t T hT)
      (fun b => actualEndMap_lies_in_original_end_framing E side (b,t))
  have hβEval : ContMDiff (𝓡 3).tangent 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun u : TangentBundle (𝓡 3) B => β u.proj u.2) := by
    have hc := original_end_color_of_native_smooth_map (𝓡 3).tangent E J side
      (fun u : TangentBundle (𝓡 3) B => q u.proj) _
      (original_smooth_rank_one_spatial_end_evaluation_is_native_smooth E J side t T hT)
      (fun u => actualEndMap_lies_in_original_end_framing E side (u.proj,t))
    apply hc.congr
    intro u
    exact hβvalue u.proj u.2
  have hτNative : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,SU2HilbertTrace.HilbertSU2)) ∞
      (fun b : B => (⟨b,τ b⟩ : TotalSpace SU2HilbertTrace.HilbertSU2
        (Bundle.Trivial B SU2HilbertTrace.HilbertSU2))) := by
    intro b
    apply (Bundle.contMDiffAt_totalSpace (IB := 𝓡 3) (F := SU2HilbertTrace.HilbertSU2)
      (E := Bundle.Trivial B SU2HilbertTrace.HilbertSU2)).mpr
    exact ⟨contMDiffAt_id,hτ b⟩
  have hβNative := native_one_form_smooth_of_smooth_tangent_evaluation β hβEval
  let f : FixedCone.SmoothExtended Kb :=
    (⟨τ,hτNative⟩,⟨β,hβNative⟩)
  refine ⟨f,?_,?_,?_⟩
  · intro b
    rfl
  · intro b v
    exact hβvalue b v
  · intro nu z₀ b
    rw [actualEndRankOneCoefficients_literal]
    change !₂[τ b,
      β b (SphereIntegration.patchedConeFrame Kb nu z₀ b 0),
      β b (SphereIntegration.patchedConeFrame Kb nu z₀ b 1),
      β b (SphereIntegration.patchedConeFrame Kb nu z₀ b 2)] = _
    rw [hβvalue,hβvalue,hβvalue]
    rfl

end Pro002Resume.OriginalEndSmoothExtendedSlice
