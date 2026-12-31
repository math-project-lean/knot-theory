import KnotHolonomy.ProofExecution20261113.OriginalTheSameLowerRowsOfOneSupportedHigherOutputAreCompact

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 470000000
set_option maxRecDepth 131000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalTheSameLowerRowsOfOneSupportedHigherOutputAreCompact

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalBracketColumnIsCompactOnTheAugmentedGaugeSpace

universe u

private theorem compact_augmented
    {U A : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : (U × ℝ) →L[ℝ] A)
    (h : IsCompactOperator (fun z : U => T (z, 0))) :
    IsCompactOperator (T : U × ℝ → A) := by
  let L : U →L[ℝ] A := T.comp (ContinuousLinearMap.inl ℝ U ℝ)
  let R : ℝ →L[ℝ] A := T.comp (ContinuousLinearMap.inr ℝ U ℝ)
  have hL : IsCompactOperator (L : U → A) := h
  have hR : IsCompactOperator (R : ℝ → A) :=
    isCompactOperator_of_locallyCompactSpace_rng R
  have heq : (T : U × ℝ → A) =
      ((L : U → A) ∘ ContinuousLinearMap.fst ℝ U ℝ) +
      ((R : ℝ → A) ∘ ContinuousLinearMap.snd ℝ U ℝ) := by
    funext z
    change T z = T (z.1, 0) + T (0, z.2)
    rw [← map_add]
    apply congrArg T
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [heq]
  exact (hL.comp_clm (ContinuousLinearMap.fst ℝ U ℝ)).add
    (hR.comp_clm (ContinuousLinearMap.snd ℝ U ℝ))

private theorem compact_columns_of_dense
    {U A : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (bracket : (U × ℝ) →L[ℝ] A →L[ℝ] A)
    (E : Set A) (hd : Dense E)
    (hc : ∀ x ∈ E, IsCompactOperator (fun z : U => bracket (z, 0) x))
    (x : A) : IsCompactOperator (fun ξ : U × ℝ => bracket ξ x) := by
  letI : NeBot (𝓝[E] x) := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  have ht : Tendsto bracket.flip (𝓝[E] x) (𝓝 (bracket.flip x)) :=
    (bracket.flip.continuous.tendsto x).mono_left nhdsWithin_le_nhds
  change IsCompactOperator (bracket.flip x : U × ℝ → A)
  refine isCompactOperator_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact compact_augmented (bracket.flip y) (hc y hy)

theorem one_fixed_physical_bracket_column_is_compact_on_the_augmented_gauge_space :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  S.GeometryConditions →
  ∀ (m : ℕ) (X : (k : ℕ) → Submodule ℝ (ASDLinearization.SourceSpace S.measure k)),
    (∀ k, (X k : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k) →
    ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] (D : Set U),
      Dense D →
      ∀ (bracket : (U × ℝ) →L[ℝ] X m →L[ℝ] X m),
        Dense {x : X m | ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
          ∃ C : U →L[ℝ] X (m+1), ∀ z ∈ D, ∀ j : Fin (m+1),
            let i : Fin (m+1+1) := j.castSucc
            let V : Set P := (fun q : P => q.val) ⁻¹' Q
            (fun q : P => (bracket (z, 0) x).val.ofLp j q) =ᵐ[S.measure]
              V.indicator (fun q : P => (C z).val.ofLp i q)} →
        ∀ x : X m, IsCompactOperator (fun ξ : U × ℝ => bracket ξ x) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro hGeom m X hX U _ _ D hd bracket hgood
  have hclosed : IsClosed (X m : Set (ASDLinearization.SourceSpace S.measure m)) := by
    rw [hX m]
    exact isClosed_closure
  letI : CompleteSpace (X m) := hclosed.isComplete.completeSpace_coe
  refine compact_columns_of_dense bracket _ hgood ?_
  intro x hx
  obtain ⟨Q, hQ, C, hread⟩ := hx
  let B := (bracket.flip x).comp (ContinuousLinearMap.inl ℝ U ℝ)
  exact the_same_lower_rows_of_one_supported_higher_output_are_compact
    S hGeom m X hX Q hQ U D hd B C hread

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  S.GeometryConditions →
  ∀ (m : ℕ) (X : (k : ℕ) → Submodule ℝ (ASDLinearization.SourceSpace S.measure k)),
    (∀ k, (X k : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k) →
    ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] (D : Set U),
      Dense D →
      ∀ (bracket : (U × ℝ) →L[ℝ] X m →L[ℝ] X m),
        Dense {x : X m | ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
          ∃ C : U →L[ℝ] X (m+1), ∀ z ∈ D, ∀ j : Fin (m+1),
            let i : Fin (m+1+1) := j.castSucc
            let V : Set P := (fun q : P => q.val) ⁻¹' Q
            (fun q : P => (bracket (z, 0) x).val.ofLp j q) =ᵐ[S.measure]
              V.indicator (fun q : P => (C z).val.ofLp i q)} →
        ∀ x : X m, IsCompactOperator (fun ξ : U × ℝ => bracket ξ x) := one_fixed_physical_bracket_column_is_compact_on_the_augmented_gauge_space.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalBracketColumnIsCompactOnTheAugmentedGaugeSpace
