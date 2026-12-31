import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionSupport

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
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionSupport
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativePartitionSupport
universe u v

/-- The strengthened actual original physical body/end partition is called here, together
with its genuine full-axis orbifold lifts and native differential bounds.
The same IX, IY, prescribed value and sourceIndex then give bounded cutoffs on
the original X, their literal original core action, and the exact square-sum
reconstruction. This does not assert a local inverse or a fresh-source return. -/
theorem same_original_actual_partition_retains_ordinary_support_on_its_native_source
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
      ∃ (q : ℕ) (V : Fin q → Set P) (χ : (Fin q ⊕ Bool) → P → ℝ),
        (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
        (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
        (∀ i : Fin q ⊕ Bool, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
          ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
        (∀ p : P, ∑ i : Fin q ⊕ Bool, χ i p ^ 2 = 1) ∧
        (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
        (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
        (∀ e : Bool, ∀ p ∈ endRegion e, (2 : ℝ)+2 ≤ r e p →
          χ (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool, i ≠ .inr e → χ i p = 0) ∧
        (∃ O : Fin q → Set (Completion.Ambient disk), ∀ j,
          V j = (fun p : P => p.val) ⁻¹' O j ∧ IsOpen (O j) ∧
          IsCompact (closure (O j)) ∧ ActualBodyPatchDomain S (O j)) ∧
        (∀ (j : Fin q) (s : Completion.Surface disk),
          let C := S.atlas.charts s
          let U := ASDGeometry.uniformizingSource G ν C.chart
          ∃ cv : Model 4 → ℝ,
            ContDiffOn ℝ ∞ cv U ∧
            (∀ (k : ℤ), ∀ x ∈ U, cv (ASDAdjoint.deckCoordinates ν k x) = cv x) ∧
            ∀ z : ASDAdjoint.OffAxisSource ν C.chart,
              cv z.val = χ (.inl j) (ASDAdjoint.coverPoint ν C.chart z)) ∧
        (∀ i : Fin q ⊕ Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i)) ∧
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
            (∑ i : Fin q ⊕ Bool, (M i).comp (M i)) = ContinuousLinearMap.id ℝ X ∧
            (∀ j : Fin q,
              (∃ s : Completion.Surface disk,
                tsupport (χ (.inl j)) ⊆ (fun p : P => p.val) ⁻¹'
                  (S.atlas.charts s).chart.chart.target) ∨
              HasCompactSupport (χ (.inl j))) := by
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
  obtain ⟨q,V,χ,hV,hCover,hχ,hSquare,hBody,hEnd,hTail,hProvenance,hLifts,hOrb,hKinds⟩ :=
    same_original_geometry_retains_actual_ordinary_compact_supports_in_its_square_partition
      S hGeom endRegion r hRegion hR
  have hTail4 : ∀ e p, p ∈ endRegion e → (4 : ℝ) ≤ r e p →
      χ (.inr e) p = 1 ∧ ∀ i, i ≠ .inr e → χ i p = 0 := by
    simpa only [show (2 : ℝ)+2 = 4 by norm_num] using hTail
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
  exact ⟨q,V,χ,hV,hCover,hχ,hSquare,hBody,hEnd,hTail,hProvenance,hLifts,hOrb,
    B,C,hB,hCompact,hC,hNorm,M,hCore,hM,hSum,hMapSum,hKinds⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativePartitionSupport
