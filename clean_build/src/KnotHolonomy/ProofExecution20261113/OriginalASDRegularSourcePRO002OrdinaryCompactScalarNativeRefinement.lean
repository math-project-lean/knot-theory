import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarCutoffsPreserveNativeTargetTensors

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

open private actual_metric_frame_unit four_coordinates_norm_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactScalarNativeRefinement
universe u v

/-- Compact support in the original complement supplies the actual full-axis
scalar lifts by the pinned ambient zero-extension theorem. No preferred frame
or native return is involved in this scalar statement. -/
theorem same_original_compact_smooth_scalar_has_its_actual_orbifold_lifts
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ χ : ASDGeometry.Complement S.completion → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      ASDDomains.OrbifoldScalar S.bundle S.atlas χ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro χ hχ hCompact
  obtain ⟨χbar, _hSmooth, _hRead, _hSupport, hLifts, _hTensors, _hSelfDual⟩ :=
    OriginalASDCompactScalarCutoffsPreserveNativeTargetTensors.the_same_original_scalar_cutoff_preserves_compact_native_target_tensors
      S χ hχ hCompact
  intro s
  refine ⟨χbar ∘ ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart,
    (hLifts s).1, (hLifts s).2.1, (hLifts s).2.2⟩

/-- A finite subordinate scalar refinement, once constructed in the actual
ordinary cells, gives actual bounded multipliers on the same original X.
Their original InputCore action is constructed from the same IY, and the
prescribed injective value map proves their sum is the given original cutoff.
The original body's tail-zero property supplies every differential bound;
no fresh inverse-output admission or right parametrix is assumed. -/
theorem same_given_ordinary_scalar_refinement_constructs_cutoffs_on_the_original_X
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let F := EuclideanSpace ℝ (Fin 12)
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IX : X ≃L[ℝ] SX) (IY : Lp F 2 μ ≃L[ℝ] TY)
      (value : X →L[ℝ] Lp F 2 μ)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → F →ₗᵢ[ℝ] OriginalLowTargetValue),
      Function.Injective value →
      (∀ x : X, (fun p => value x p) =ᵐ[μ] fun p =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 p) (sourceIndex.symm j)) : F)) →
      (∀ f : Lp F 2 μ, (fun p => WithLp.toLp 2
        ((WithLp.ofLp (IY f : YT)).1 0 p, (WithLp.ofLp (IY f : YT)).2 0 p))
          =ᵐ[μ] fun p => targetFrame p (f p)) →
      ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
        (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) →
      ∀ T : ℝ,
        (∀ p : P, p.val ∉ originalCompletionCompactBody disk T → χ p = 0) →
      ∀ Mχ : X →L[ℝ] X,
        (∀ x : X, (fun p => value (Mχ x) p) =ᵐ[μ] fun p => χ p • value x p) →
      ∀ (q : ℕ) (ρ : Fin q → P → ℝ),
        (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ j) ∧ HasCompactSupport (ρ j) ∧
          ∀ p, 0 ≤ ρ j p ∧ ρ j p ≤ 1) →
        (∀ p ∈ tsupport χ, ∑ j : Fin q, ρ j p = 1) →
      let ψ := fun (j : Fin q) (p : P) => χ p * ρ j p
      ∃ (B : Fin q → ℝ) (M : Fin q → X →L[ℝ] X),
        (∀ j : Fin q,
          0 < B j ∧
          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧
          ASDDomains.OrbifoldScalar S.bundle S.atlas (ψ j) ∧
          tsupport (ψ j) ⊆ tsupport (ρ j) ∧
          (∀ p, 0 ≤ ψ j p ∧ ψ j p ≤ 1) ∧
          (∀ p, ‖(WithLp.toLp 2 (fun i : Fin 4 =>
            mvfderiv (𝓡 4) (ψ j) p (CovariantSobolev.metricFrame S.metricData.metric p i)) :
              EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * B j) ∧
          (∀ b : Core, ∃ bψ : Core,
            bψ.val.val = (fun p => ψ j p • b.val.val p) ∧
            M j (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
              IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bψ)) ∧
          (∀ x : X, (fun p => value (M j x) p) =ᵐ[μ]
            fun p => ψ j p • value x p)) ∧
        (∀ x : X, ∑ j : Fin q, M j x = Mχ x) ∧
        (∑ j : Fin q, M j) = Mχ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ XT YT F Core SX TY hSX hTY IX IY value sourceIndex targetFrame
    hInjective hValue hRead χ hχ hInterval T hOutside Mχ hMχ q ρ hρ hPartition ψ
  have hSmooth (j : Fin q) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψ j) :=
    hχ.mul (hρ j).1
  have hCompact (j : Fin q) : HasCompactSupport (ψ j) := (hρ j).2.1.mul_left
  have hOrb (j : Fin q) : ASDDomains.OrbifoldScalar S.bundle S.atlas (ψ j) :=
    same_original_compact_smooth_scalar_has_its_actual_orbifold_lifts S (ψ j) (hSmooth j) (hCompact j)
  have hUnit (j : Fin q) (p : P) : 0 ≤ ψ j p ∧ ψ j p ≤ 1 := by
    refine ⟨mul_nonneg (hInterval p).1 ((hρ j).2.2 p).1, ?_⟩
    calc
      ψ j p ≤ 1 * ρ j p :=
        mul_le_mul_of_nonneg_right (hInterval p).2 ((hρ j).2.2 p).1
      _ ≤ 1 := by simpa only [one_mul] using ((hρ j).2.2 p).2
  have hDerivative (j : Fin q) : ∃ B : ℝ, 0 < B ∧
      ∀ p : P, ‖(WithLp.toLp 2 (fun i : Fin 4 =>
        mvfderiv (𝓡 4) (ψ j) p (CovariantSobolev.metricFrame S.metricData.metric p i)) :
          EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * B := by
    obtain ⟨B, hB, hBound, _hZero⟩ :=
      same_orbifold_interval_scalar_has_bounded_original_differential
        S hGeom (ψ j) (hSmooth j) (hOrb j) (hUnit j) T
        (fun p hp => Or.inl (by simp only [ψ, hOutside p hp, zero_mul]))
    refine ⟨B, hB, ?_⟩
    intro p
    apply four_coordinates_norm_bound _ B hB.le
    intro i
    apply hBound p (CovariantSobolev.metricFrame S.metricData.metric p i)
    rw [actual_metric_frame_unit S.completion S.metricData.metric p i]
  choose B hB hDerivative using hDerivative
  have hOne (j : Fin q) : ∃ M : X →L[ℝ] X,
      (∀ x : X, (fun p => value (M x) p) =ᵐ[μ] fun p => ψ j p • value x p) ∧
      (∀ b : Core, ∃ bψ : Core,
        bψ.val.val = (fun p => ψ j p • b.val.val p) ∧
        M (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
          IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bψ)) := by
    obtain ⟨MX, hMX, hMXRead⟩ :=
      same_original_low_target_supplies_the_actual_native_source_cutoff
        S hGeom TY hTY IY targetFrame hRead (ψ j) (hSmooth j) (hOrb j)
          1 (2 * B j) (by norm_num)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hB j).le)
          (fun p => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hUnit j p).1]
            using (hUnit j p).2)
          (hDerivative j) SX hSX
    exact same_native_cutoff_has_its_literal_action_on_the_supplied_original_X
      S SX hSX X IX sourceIndex value hValue (ψ j) MX hMX hMXRead
  choose M hMRead hMCore using hOne
  have hScalar (p : P) : ∑ j : Fin q, ψ j p = χ p := by
    by_cases hp : p ∈ tsupport χ
    · dsimp only [ψ]
      rw [← Finset.mul_sum, hPartition p hp, mul_one]
    · have hz : χ p = 0 := image_eq_zero_of_notMem_tsupport hp
      simp only [ψ, hz, zero_mul, Finset.sum_const_zero]
  have hSum (x : X) : ∑ j : Fin q, M j x = Mχ x := by
    apply hInjective
    rw [map_sum]
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin q => value (M j x)),
      ae_all_iff.mpr (fun j : Fin q => hMRead j x), hMχ x] with p hFinite hTerms hOriginal
    calc
      (∑ j : Fin q, value (M j x)) p = ∑ j : Fin q, value (M j x) p := by simpa using hFinite
      _ = ∑ j : Fin q, ψ j p • value x p :=
        Finset.sum_congr rfl (fun j _ => hTerms j)
      _ = χ p • value x p := by rw [← Finset.sum_smul, hScalar]
      _ = value (Mχ x) p := hOriginal.symm
  refine ⟨B, M, ?_, hSum, ?_⟩
  · intro j
    exact ⟨hB j, hSmooth j, hCompact j, hOrb j,
      tsupport_mul_subset_right (f := χ) (g := ρ j), hUnit j,
      hDerivative j, hMCore j, hMRead j⟩
  · apply ContinuousLinearMap.ext
    intro x
    simpa only [ContinuousLinearMap.sum_apply] using hSum x

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactScalarNativeRefinement
