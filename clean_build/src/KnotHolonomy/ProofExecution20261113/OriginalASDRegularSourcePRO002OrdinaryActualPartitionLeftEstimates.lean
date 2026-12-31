import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativePartitionSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactBodyLeftEstimate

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
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
universe u v


open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativePartitionSupport
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactBodyLeftEstimate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Explicit finite compact-remainder bounds for both unchanged ordinary low
operators on one of the original native body multipliers. -/
def SameOrdinaryCutoffLeftBounds
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P0 Pa : X →L[ℝ] H) (Mχ : X →L[ℝ] X) : Prop :=
  ∃ (q : ℕ) (J : Fin q → X →L[ℝ] PeriodicBodyL2)
    (K0 Ka C0 Ca : Fin q → X →L[ℝ] H),
    (∀ j, IsCompactOperator (J j) ∧ IsCompactOperator (K0 j) ∧
      IsCompactOperator (Ka j) ∧ IsCompactOperator (C0 j) ∧ IsCompactOperator (Ca j)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      ‖Mχ x‖ ≤ C * (‖P0 x‖ + ∑ j : Fin q, (‖J j x‖ + ‖K0 j x‖ + ‖C0 j x‖)) ∧
      ‖Mχ x‖ ≤ C * (‖Pa x‖ + ∑ j : Fin q, (‖J j x‖ + ‖Ka j x‖ + ‖Ca j x‖))

/-- The actual original native partition itself supplies each ordinary body
left estimate. Compact support comes from the retained original atom Q0;
tail-zero comes from the original two-end threshold. Neither becomes a new
SOURCE hypothesis. Actual axis atoms remain identified with their original
axis charts, for the separate full-axis analytic branch. -/
theorem same_original_native_partition_has_its_actual_ordinary_body_left_estimates
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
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
      ∀ (isR : Bool → Prop),
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (aPhys : ASDAdjoint.CovariantTensor S.bundle 1)
        (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference.val.val S.nativeAdjoint 1 S.order),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher aPhys →
      ∀ (P0 Pa Dfreeze : X →L[ℝ] Lp F 2 μ),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 S.weight aPhys SX TY
          (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) →
        Pa - P0 = Dfreeze → IsCompactOperator Dfreeze →
      ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
        (∀ e, IsOpen (endRegion e)) →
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
              SameOrdinaryCutoffLeftBounds P0 Pa (M (.inl j))) := by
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
    hInjective hValue hRead isR hRegular aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
    endRegion r hOpen hRegion hR
  obtain ⟨q, V, χ, hV, hCover, hχ, hSquare, hBody, hEnd, hTail,
      hProvenance, hLifts, hOrb, B, C, hB, hCompact, hC, hNorm,
      M, hCore, hM, hSum, hMapSum, hKinds⟩ :=
    same_original_actual_partition_retains_ordinary_support_on_its_native_source
      S hGeom X SX TY hSX hTY IX IY value sourceIndex targetFrame
      hInjective hValue hRead endRegion r hRegion hR
  have hBodyOutside (j : Fin q) (p : P)
      (hp : p.val ∉ originalCompletionCompactBody disk 4) : χ (.inl j) p = 0 := by
    obtain ⟨e, z, ht, hz⟩ :=
      original_completion_outside_compact_body_on_original_open_end
        S.completion 4 (by norm_num) p hp
    have hOff : ASDGeometry.openEndMap (d := disk) e z ∉
        Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    have heq : ASDGeometry.endPoint S.completion e z hOff = p := Subtype.ext hz
    have hEndP : p ∈ endRegion e :=
      (hRegion e p).mpr ⟨z, hOff, by linarith, heq⟩
    have hr : r e p = z.2.val := by
      rw [← heq]
      exact hR e z hOff (by linarith)
    have hLate := hTail e p hEndP (by rw [hr]; linarith)
    exact hLate.2 (.inl j) (by intro h; cases h)
  have hBodyBounds (j : Fin q) :
      (∃ s : Completion.Surface disk,
        tsupport (χ (.inl j)) ⊆ (fun p : P => p.val) ⁻¹'
          (S.atlas.charts s).chart.chart.target) ∨
      SameOrdinaryCutoffLeftBounds P0 Pa (M (.inl j)) := by
    rcases hKinds j with hAxis | hOrdinaryCompact
    · exact Or.inl hAxis
    · right
      exact same_original_compact_ordinary_body_cutoff_has_its_finite_uncut_left_estimate
        S hν hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame
        hRead aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
        value sourceIndex hInjective hValue (χ (.inl j)) (hχ (.inl j)).1
        hOrdinaryCompact (hχ (.inl j)).2 4 (hBodyOutside j) (M (.inl j)) (hM (.inl j))
  exact ⟨q, V, χ, hV, hCover, hχ, hSquare, hBody, hEnd, hTail,
    hProvenance, hLifts, hOrb, B, C, hB, hCompact, hC, hNorm,
    M, hCore, hM, hSum, hMapSum, hBodyBounds⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
