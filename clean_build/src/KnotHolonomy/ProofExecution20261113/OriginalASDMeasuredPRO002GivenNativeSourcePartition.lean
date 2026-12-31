import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeSourcePartition

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionScalars
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNativeSourcePartition
universe u v

/-- The caller supplies the exact retained finite partition. The original
source cutoff proof is reused without choosing another q, chart or scalar.
The same Raw, source submodule, IX, value, and native InputCore are retained. -/
theorem same_given_actual_partition_reconstructs_its_native_source
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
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
      (∀ x : X, (fun q => value x q) =ᵐ[μ] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 q) (sourceIndex.symm j)) : F)) →
      (∀ f : Lp F 2 μ, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : YT)).1 0 q,(WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
      ∀ (q : ℕ) (χ : (Fin q ⊕ Bool) → P → ℝ),
      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
        ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) →
      (∀ i, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i)) →
      (∀ e p, p ∈ endRegion e → (4 : ℝ) ≤ r e p →
        χ (.inr e) p = 1 ∧ ∀ i, i ≠ .inr e → χ i p = 0) →
      (∀ p : P, ∑ i : Fin q ⊕ Bool, χ i p ^ 2 = 1) →
        ∃ (B : Set P) (C : ℝ),
          MeasurableSet B ∧ IsCompact (closure ((fun p : P => p.val) '' B)) ∧ 0 < C ∧
          (∀ i : Fin q ⊕ Bool,
            (∀ p, ‖χ i p‖ ≤ 1) ∧
            (∀ p, ‖fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)‖ ≤ C) ∧
            (∀ p, ‖(WithLp.toLp 2 (fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)) :
              EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * C) ∧
            (∀ p ∉ B, mvfderiv (𝓡 4) (χ i) p = 0)) ∧
          ∃ M : (Fin q ⊕ Bool) → X →L[ℝ] X,
            (∀ i (b : Core), ∃ bχ : Core,
              bχ.val.val = (fun p => χ i p • b.val.val p) ∧
              M i (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
                IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ)) ∧
            (∀ i (x : X), (fun p => value (M i x) p) =ᵐ[μ]
              fun p => χ i p • value x p) ∧
            (∀ x : X, ∑ i : Fin q ⊕ Bool, M i (M i x) = x) ∧
            (∑ i : Fin q ⊕ Bool, (M i).comp (M i)) = ContinuousLinearMap.id ℝ X := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ XT YT F Core SX TY hSX hTY IX IY value sourceIndex targetFrame
    hInjective hValue hRead endRegion r hRegion hR
  intro q χ hχ hOrb hTail4 hSquare
  obtain ⟨B,C,hB,hCompact,hC,hNorm⟩ :=
    same_actual_orbifold_partition_supplies_native_cutoff_norms
      S hGeom q χ endRegion r hRegion hR hχ hOrb hTail4
  have hOne (i : Fin q ⊕ Bool) : ∃ M : X →L[ℝ] X,
      (∀ x : X, (fun p => value (M x) p) =ᵐ[μ] fun p => χ i p • value x p) ∧
      (∀ b : Core, ∃ bχ : Core,
        bχ.val.val = (fun p => χ i p • b.val.val p) ∧
        M (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
          IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ)) := by
    obtain ⟨MX,hMX,hMXRead⟩ :=
      same_original_low_target_supplies_the_actual_native_source_cutoff
        S hGeom TY hTY IY targetFrame hRead (χ i) (hχ i).1 (hOrb i)
          1 (2*C) (by norm_num) (by positivity) (hNorm i).1 (hNorm i).2.2.1 SX hSX
    exact same_native_cutoff_has_its_literal_action_on_the_supplied_original_X
      S SX hSX X IX sourceIndex value hValue (χ i) MX hMX hMXRead
  choose M hM hCore using hOne
  obtain ⟨hSum,hMapSum⟩ := same_actual_scalar_cutoffs_reconstruct_the_original_source
    μ value hInjective χ hSquare M hM
  exact ⟨B,C,hB,hCompact,hC,hNorm,M,hCore,hM,hSum,hMapSum⟩

/-- The exact retained end profile has not started on the given inner
strip. Disjointness disposes of the opposite end without any new cutoff. -/
theorem same_retained_end_cutoff_vanishes_below_its_start
    {P : Type*} {q : ℕ} (endRegion : Bool → Set P) (r : Bool → P → ℝ)
    (χ : (Fin q ⊕ Bool) → P → ℝ)
    (hDisjoint : Disjoint (endRegion false) (endRegion true))
    (hEnd : ∀ e p, χ (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p)
    (e f : Bool) (p : P) (hp : p ∈ endRegion e) (ht : r e p < 2) :
    χ (.inr f) p = 0 := by
  classical
  by_contra hχ
  obtain ⟨hf,hTwo⟩ := hEnd f p hχ
  by_cases hfe : f = e
  · subst f
    exact (not_le.mpr ht) hTwo
  · have hd : Disjoint (endRegion f) (endRegion e) := by
      cases f <;> cases e
      · exact (hfe rfl).elim
      · exact hDisjoint
      · exact hDisjoint.symm
      · exact (hfe rfl).elim
    exact Set.disjoint_left.mp hd hf hp

/-- The original square partition reconstructs a source supported in the
same inner strip using just its already retained finite body terms. -/
theorem same_inner_strip_source_is_reconstructed_by_the_given_body_terms
    {P F X : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure P) (q : ℕ) (endRegion : Bool → Set P) (r : Bool → P → ℝ)
    (χ : (Fin q ⊕ Bool) → P → ℝ)
    (hDisjoint : Disjoint (endRegion false) (endRegion true))
    (hEnd : ∀ e p, χ (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p)
    (value : X →L[ℝ] Lp F 2 μ) (hInjective : Function.Injective value)
    (M : (Fin q ⊕ Bool) → X →L[ℝ] X)
    (hM : ∀ i x, (fun p => value (M i x) p) =ᵐ[μ]
      fun p => χ i p • value x p)
    (hSum : ∀ x : X, ∑ i : Fin q ⊕ Bool, M i (M i x) = x)
    (e : Bool) (x : X)
    (hSupport : ∀ᵐ p ∂μ, value x p ≠ 0 → p ∈ endRegion e ∧ r e p < 2) :
    (∀ f : Bool, M (.inr f) x = 0) ∧
      ∑ j : Fin q, M (.inl j) (M (.inl j) x) = x := by
  classical
  have hZero (f : Bool) : M (.inr f) x = 0 := by
    apply hInjective
    rw [map_zero]
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hM (.inr f) x,hSupport] with p hm hs
    change value (M (.inr f) x) p = 0
    rw [hm]
    by_cases hx : value x p = 0
    · rw [hx,smul_zero]
    · obtain ⟨hp,ht⟩ := hs hx
      rw [same_retained_end_cutoff_vanishes_below_its_start
        endRegion r χ hDisjoint hEnd e f p hp ht,zero_smul]
  refine ⟨hZero,?_⟩
  have hs := hSum x
  rw [Fintype.sum_sum_type] at hs
  have hz : ∑ f : Bool, M (.inr f) (M (.inr f) x) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    rw [hZero f,map_zero]
  rw [hz,add_zero] at hs
  exact hs

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNativeSourcePartition
