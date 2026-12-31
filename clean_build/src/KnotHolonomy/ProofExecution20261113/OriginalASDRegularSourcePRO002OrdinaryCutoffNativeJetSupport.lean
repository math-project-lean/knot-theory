import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffJet
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCutoffNativeJetSupport
universe u

/-- The two original low native jets of the actual cutoff product vanish
outside that cutoff's topological support. This is the literal product from
the already verified native cutoff supplier, with the original derivative. -/
theorem same_actual_cutoff_tensor_has_both_original_native_jets_supported
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ)
      (T : ASDAdjoint.CovariantTensor S.bundle 1),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ j : Fin 2,
      Function.support (fun q => ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) (fun p => χ p • T p) j.val q‖) ⊆ tsupport χ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro χ T hχ hT j q hq
  by_contra hn
  have hχ0 : χ q = 0 := image_eq_zero_of_notMem_tsupport hn
  have heq : χ =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with p hp
    exact image_eq_zero_of_notMem_tsupport hp
  have hd : mvfderiv (𝓡 4) χ q = 0 := by
    have h := heq.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
    have hz : mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q = 0 := by
      simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using h
    simp only [mvfderiv, hz, ContinuousLinearMap.comp_zero]
  have hdRead : (WithLp.toLp 2 (fun i : Fin 4 =>
      mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)) :
        EuclideanSpace ℝ (Fin 4)) = 0 := by
    apply PiLp.ext
    intro i
    change mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i) = 0
    rw [hd, zero_apply]
  have hj : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun p => χ p • T p) j.val q = 0 := by
    fin_cases j
    · rw [the_same_original_scalar_cutoff_has_its_literal_zero_jet S χ T q, hχ0, zero_smul]
    · rw [the_same_original_scalar_cutoff_has_its_literal_first_jet S hGeom χ T hχ hT q,
        hdRead, map_zero, zero_apply, hχ0, zero_smul, zero_add]
  exact hq ((congrArg norm hj).trans (norm_zero))

/-- Apply the preceding support statement to the actual original core
returned by the native cutoff operator. Only its literal tensor equality is
used; it is not replaced by an all-slot preservation premise. -/
theorem same_actual_native_cutoff_core_has_its_two_literal_slot_supports
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      ∀ (b bχ : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1),
      bχ.val.val = (fun q => χ q • b.val.val q) →
      ∀ (L : Set (ASDGeometry.Complement S.completion)), tsupport χ ⊆ L →
      ∀ j : Fin 2,
      Function.support (fun q => ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) bχ.val.val j.val q‖) ⊆ L := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro χ hχ b bχ hLiteral L hL j
  rw [hLiteral]
  exact (same_actual_cutoff_tensor_has_both_original_native_jets_supported
    S hGeom χ b.val.val hχ b.val.property.1 j).trans hL

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCutoffNativeJetSupport
