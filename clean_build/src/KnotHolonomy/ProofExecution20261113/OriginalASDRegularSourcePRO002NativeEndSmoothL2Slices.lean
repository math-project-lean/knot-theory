import Pro002Resume.OriginalEndSmoothExtendedSlice
import Pro002Resume.ProductL2Profile
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume

noncomputable section
open Set Function Filter MeasureTheory
open scoped Manifold Topology ENNReal ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSmoothExtendedSlice
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSmoothL2Slices
universe u

/-- Literal product-L2 coefficients of an original smooth rank-one field
return almost everywhere to its actual smooth extended boundary field,
and to exactly the same boundary Hilbert class. The product L2 premise is
provided by the separate actual native CFC change-of-measure theorem. -/
theorem same_original_smooth_end_slices_have_their_actual_native_L2_and_Hilbert_classes
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < (ν : ℝ))
    (e : Bool) (z₀ : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let Kb := ASDGeometry.endKnot (K := K) e
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb
    let Time := ↥(Set.Ioi (1 : ℝ))
    let μ := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
    let τ := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let c := fun p : B × Time => actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀ T
        (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)
      MemLp c 2 (μ.prod τ) →
      ∃ f : Time → FixedCone.SmoothExtended Kb,
        (∀ t b, FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (f t)) b = c (b,t)) ∧
        (∀ᵐ t ∂τ, FixedCone.NativeMemL2 Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (f t))) ∧
        MemLp (Pro002Resume.ProductL2Profile.boundaryProfile μ c) 2 τ ∧
        (∀ᵐ t ∂τ, ∀ hf : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (f t)),
          FixedCone.toH Kb (ν : ℝ) z₀ (FixedCone.smoothNativeField Kb (f t)) hf =
            Pro002Resume.ProductL2Profile.boundaryProfile μ c t) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro Kb B Time μ τ T hT c hc
  have hTimeEmbedding : MeasurableEmbedding (fun t : Time => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  letI : SigmaFinite τ := by
    apply SigmaFinite.of_map τ hTimeEmbedding.measurable.aemeasurable
    have hmap : Measure.map (fun t : Time => (t : ℝ)) τ =
        (volume : Measure ℝ).restrict (Set.Ioi 1) := by
      dsimp [τ]
      rw [hTimeEmbedding.map_comap, Subtype.range_coe]
    rw [hmap]
    infer_instance
  letI : IsFiniteMeasure μ := SphereIntegration.patchedConeMeasure_isFinite Kb hν
  have hSmooth (t : Time) :=
    original_smooth_rank_one_end_slice_has_its_same_smooth_extended_field S.bundle S.adjoint
      e (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
      T hT
  choose f hTime hSpatial hCoords using hSmooth
  have hC (t : Time) (b : B) :
      FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (f t)) b = c (b,t) := hCoords t (ν : ℝ) z₀ b
  obtain ⟨hSlices,_,_⟩ := Pro002Resume.ProductL2Slices.literal_product_L2_has_boundary_slices hc
  obtain ⟨hProfile,_,_⟩ := Pro002Resume.ProductL2Profile.literal_product_L2_has_its_same_boundary_profile hc
  refine ⟨f,hC,?_,hProfile,?_⟩
  · filter_upwards [hSlices] with t ht
    change MemLp (FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
      (FixedCone.smoothNativeField Kb (f t))) 2 μ
    exact MemLp.ae_eq (Eventually.of_forall fun b => (hC t b).symm) ht
  · filter_upwards [hSlices] with t ht
    intro hf
    change hf.toLp (FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
      (FixedCone.smoothNativeField Kb (f t))) =
        Pro002Resume.ProductL2Profile.boundaryProfile μ c t
    rw [Pro002Resume.ProductL2Profile.boundaryProfile, dif_pos ht]
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp,ht.coeFn_toLp] with b hfb htb
    exact hfb.trans ((hC t b).trans htb.symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSmoothL2Slices
