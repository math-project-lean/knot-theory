import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineNativeFirstNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMeasuredNormIntegration
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineNativeFirstNorm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMeasuredNormIntegration
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMeasuredNativeCoreEstimate
universe u

/-- On the same measured physical chart, the literal zero-plus-four ordinary
L2 reads control the original admitted rank-one core norm. The norm and both
native slots are those of the unchanged SourceSpace. No fresh native tensor is
admitted here, and the physical measure is the original map identity. -/
theorem same_measured_affine_first_reads_bound_the_original_admitted_native_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4)
      (O Kc : Set (Model 4)), IsOpen O → IsCompact Kc →
      Kc ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let c := extChartAt (𝓡 4) anchor
    let coord := fun z : Model 4 => c anchor + L z
    let qMap := fun z : Model 4 => c.symm (coord z)
    (∀ z ∈ O, coord z ∈ Kc) →
    let flat := (volume : Measure (Model 4)).restrict O
    ∀ (ρ : Model 4 → ℝ≥0∞) (Ω : Set P), MeasurableSet Ω →
      AEMeasurable qMap (flat.withDensity ρ) →
      Measure.map qMap (flat.withDensity ρ) = S.measure.restrict Ω →
    ∀ upper : ℝ≥0∞, upper ≠ ⊤ →
      (∀ᵐ z ∂flat, ρ z ≤ upper) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1),
      let jet := fun (j : Fin 2) => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) a.val.val j.val
      (∀ j : Fin 2, Function.support (fun q => ‖jet j q‖) ⊆ Ω) →
      let f := fun z => affineBodyHomRead L
        (anchoredHomRead ASDAdjoint.AdjointModel anchor a.val.val (coord z))
      ∀ (J : Lp BodyValue 2 flat) (D : Fin 4 → Lp BodyValue 2 flat),
        (fun z => J z) =ᵐ[flat] f →
        (∀ i : Fin 4, (fun z => D i z) =ᵐ[flat]
          fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) →
        ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 1 a‖ ≤
          C * (‖J‖ + ∑ i : Fin 4, ‖D i‖) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro anchor L O Kc hO hK hKt c coord qMap hOK flat ρ Ω hΩ hq hMeasured upper hTop hUpper
  obtain ⟨C0,hC0,hPoint⟩ :=
    same_original_native_first_norm_is_bounded_by_its_affine_physical_first_read
      S anchor L Kc hK hKt
  let M : ℝ≥0∞ := ENNReal.ofReal C0 * upper ^ (1 / (2 : ℝ≥0∞)).toReal
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hTop)
  refine ⟨2 * M.toReal + 1, by positivity, ?_⟩
  intro a jet hSupport f J D hJ hD
  let F : Option (Fin 4) → Lp BodyValue 2 flat := fun i => i.elim J D
  have hFsum : (∑ i : Option (Fin 4), ‖F i‖) = ‖J‖ + ∑ i : Fin 4, ‖D i‖ := by
    rw [Fintype.sum_option]
    rfl
  have hDall := ae_all_iff.mpr hD
  have hBounds (j : Fin 2) : eLpNorm (jet j) 2 S.measure ≤
      M * ENNReal.ofReal (∑ i : Option (Fin 4), ‖F i‖) := by
    have hMeas : AEStronglyMeasurable (jet j) S.measure :=
      (a.val.property.2 j).aestronglyMeasurable
    have hp : ∀ᵐ z ∂flat, ‖‖jet j (qMap z)‖‖ ≤
        C0 * ∑ i : Option (Fin 4), ‖F i z‖ := by
      filter_upwards [ae_restrict_mem hO.measurableSet,hJ,hDall] with z hz hJz hDz
      have hb := hPoint (⟨a.val.val,a.val.property.1⟩ : actualOriginalNativeSmoothTensors S 1)
        z (hOK z hz)
      have hsmall : ‖jet j (qMap z)‖ ≤
          ‖jet (0 : Fin 2) (qMap z)‖ + ‖jet (1 : Fin 2) (qMap z)‖ := by
        fin_cases j
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
      rw [norm_norm,Fintype.sum_option]
      change ‖jet j (qMap z)‖ ≤ C0 * (‖J z‖ + ∑ i : Fin 4, ‖D i z‖)
      rw [hJz]
      simp_rw [hDz]
      exact hsmall.trans hb
    have h := same_measured_physical_L2_reads_bound_the_supported_native_norm
      S.measure flat ρ Ω hΩ qMap hq hMeasured upper hUpper
      (fun q => ‖jet j q‖) hMeas.norm (hSupport j) F C0 hp
    rw [eLpNorm_norm _ hMeas] at h
    exact h
  have hNorm := same_original_core_jet_norm_of_literal_slot_bounds S 1 1 a M
    (∑ i : Option (Fin 4), ‖F i‖) hM (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hBounds
  have hNonneg : 0 ≤ ‖J‖ + ∑ i : Fin 4, ‖D i‖ := by positivity
  rw [hFsum] at hNorm
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,one_add_one_eq_two] at hNorm
  nlinarith

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMeasuredNativeCoreEstimate
