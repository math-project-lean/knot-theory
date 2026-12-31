import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalSlabRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002Tail

noncomputable section
open Set Filter Function MeasureTheory Manifold ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualTail

universe u v

private theorem reindex_sharp_native_read
    {P I SX : Type} [MeasurableSpace P] [Fintype I]
    [NormedAddCommGroup SX] [NormedSpace ℝ SX]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure P) (IX : X ≃L[ℝ] SX) (index : I ≃ Fin 12)
    (native : SX → P → EuclideanSpace ℝ I)
    (value : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
    (hValue : ∀ x : X, (fun p => value x p) =ᵐ[μ]
      fun p => (WithLp.toLp 2 (fun j : Fin 12 => native (IX x) p (index.symm j)) :
        EuclideanSpace ℝ (Fin 12)))
    (B : Set P) (J : SX →L[ℝ] Lp (EuclideanSpace ℝ I) 2 μ)
    (hCompact : IsCompactOperator (J : SX → Lp (EuclideanSpace ℝ I) 2 μ))
    (hRead : ∀ x : SX, (fun p => J x p) =ᵐ[μ] B.indicator (native x)) :
    ∃ JR : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
      IsCompactOperator (JR : X → Lp (EuclideanSpace ℝ (Fin 12)) 2 μ) ∧
      ∀ x : X, (fun p => JR x p) =ᵐ[μ] B.indicator (fun p => value x p) := by
  classical
  let C : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ index).toContinuousLinearEquiv.toContinuousLinearMap
  have hC (z : EuclideanSpace ℝ I) :
      C z = (WithLp.toLp 2 (fun j : Fin 12 => z (index.symm j)) :
        EuclideanSpace ℝ (Fin 12)) := rfl
  let JR := (C.compLpL 2 μ).comp (J.comp IX.toContinuousLinearMap)
  refine ⟨JR, (hCompact.comp_clm IX.toContinuousLinearMap).clm_comp (C.compLpL 2 μ), ?_⟩
  intro x
  filter_upwards [C.coeFn_compLpL (J (IX x)), hRead (IX x), hValue x] with p hc hj hv
  change (C.compLpL 2 μ (J (IX x))) p = _
  rw [hc, hj]
  by_cases hp : p ∈ B
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hv]
    exact hC _
  · simp only [Set.indicator_of_notMem hp, map_zero]

/-- The literal V002 source coordinates and tail hypothesis imply compactness
of the same Zlin composed with the same value map. No local-Rellich premise or
regular-rescaling premise is added: the sharp slab reads are supplied from the
original completion geometry and physical native source. -/
def actualOriginalTailCompactExpected : Prop :=
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let μ := S.measure;
    let XT := ASDLinearization.SourceSpace μ 1;
    let F := EuclideanSpace ℝ (Fin 12);
    let H := Lp F 2 μ;
    0 < (ν : ℝ) → S.GeometryConditions →
    ∀ (signedR : P → ℝ), Measurable signedR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p, p ∈ endRegion e → signedR p = ASDGeometry.endTimeSign e * r e p) →
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ XT),
      (SX : Set XT) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 →
    ∀ (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (IX : X ≃L[ℝ] SX)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (value : X →L[ℝ] H),
      (∀ x : X, (fun p : P => value x p) =ᵐ[μ]
        fun p => (WithLp.toLp 2
          (fun j : Fin 12 => ((IX x : XT) 0 p) (sourceIndex.symm j)) : F)) →
    ∀ (tailNorm : ℝ → ℝ) (Zlin : H →L[ℝ] H),
      Tendsto tailNorm atTop (𝓝 0) →
      (∀ R : ℝ, 0 < R → ∀ u : H,
        (∀ᵐ p ∂μ, |signedR p| ≤ R → u p = 0) → ‖Zlin u‖ ≤ tailNorm R * ‖u‖) →
      (∀ R : ℝ, 0 < R → ∃ JR : X →L[ℝ] H,
        IsCompactOperator (JR : X → H) ∧
        ∀ x : X, (fun p => JR x p) =ᵐ[μ]
          {p | |signedR p| ≤ R}.indicator (fun p => value x p)) ∧
      IsCompactOperator (Zlin.comp value : X → H)

theorem same_original_signed_slabs_and_tail_operator_have_their_actual_compact_reads :
    actualOriginalTailCompactExpected.{u, v} := by
  unfold actualOriginalTailCompactExpected
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro μ XT F H hν hGeom signedR hMeas endRegion r hSigned hRegion hRadial
    SX hSX X _ _ _ IX sourceIndex value hValue tailNorm Zlin hTail hZ
  have hRead : ∀ R : ℝ, 0 < R → ∃ JR : X →L[ℝ] H,
      IsCompactOperator (JR : X → H) ∧
      ∀ x : X, (fun p => JR x p) =ᵐ[μ]
        {p | |signedR p| ≤ R}.indicator (fun p => value x p) := by
    intro R _hR
    obtain ⟨JR, _hNorm, hCompact, hNative⟩ :=
      OriginalASDLinearizationToNativeFredholmPRO002LocalSlabRellich.whole_original_signed_slab_has_compact_native_zero_read
        S hν hGeom signedR hMeas endRegion r hSigned hRegion hRadial SX hSX R
    exact reindex_sharp_native_read μ IX sourceIndex
      (fun x : SX => fun p : P => x.val.ofLp (0 : Fin 2) p)
      value hValue {p | |signedR p| ≤ R} JR hCompact hNative
  exact ⟨hRead,
    OriginalASDLinearizationToNativeFredholmPRO002Tail.actual_tail_small_operator_composed_with_local_rellich_is_compact
      μ value Zlin signedR tailNorm hTail hZ hRead⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualTail
