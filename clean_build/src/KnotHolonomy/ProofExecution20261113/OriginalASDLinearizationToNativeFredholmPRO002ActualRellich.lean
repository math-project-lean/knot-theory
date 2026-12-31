import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich

noncomputable section
open Set Function MeasureTheory Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open scoped Topology Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualRellich
universe u v

/-- Use the original order-one full-axis Rellich theorem and the contract's
literal sourceIndex to obtain the compact read of the given value map.
No alternate frame, source space, or realization is selected. -/
theorem actual_source_index_value_has_the_same_compact_physical_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    0 < ν → S.GeometryConditions →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IX : X ≃L[ℝ] SX)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (value : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      (∀ x : X, (fun p : P => value x p) =ᵐ[S.measure] fun p =>
        (WithLp.toLp 2 (fun j : Fin 12 =>
          ((IX x : ASDLinearization.SourceSpace S.measure 1) 0 p) (sourceIndex.symm j)) :
            EuclideanSpace ℝ (Fin 12))) →
    ∀ (A : Set (Completion.Ambient disk)), IsCompact A →
      let B : Set P := (fun q : P => q.val) ⁻¹' A;
      ∃ JK : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        IsCompactOperator (JK : X → Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure) ∧
        ∀ x, (fun p : P => JK x p) =ᵐ[S.measure] B.indicator (fun p => value x p) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro hν hGeom X _ _ SX hSX IX sourceIndex value hValue A hA B
  let F0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let F := EuclideanSpace ℝ (Fin 12)
  obtain ⟨K0, _hNorm, hCompact, hK0⟩ :=
    OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich.the_same_original_order_one_source_has_compact_native_zero_read_on_every_physical_compact
      S hν hGeom SX hSX A hA
  let e : F0 ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
  let R : F0 →L[ℝ] F := e.toContinuousLinearEquiv.toContinuousLinearMap
  let J : X →L[ℝ] Lp F0 2 S.measure := K0.comp IX.toContinuousLinearMap
  let JK : X →L[ℝ] Lp F 2 S.measure := (R.compLpL 2 S.measure).comp J
  refine ⟨JK, (hCompact.comp_clm IX.toContinuousLinearMap).clm_comp (R.compLpL 2 S.measure), ?_⟩
  intro x
  filter_upwards [R.coeFn_compLpL (p := 2) (μ := S.measure) (K0 (IX x)), hK0 (IX x), hValue x] with p h1 h2 h3
  change (R.compLpL 2 S.measure (K0 (IX x))) p = _
  rw [h1, h2]
  by_cases hp : p ∈ B
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, h3]
    rfl
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, map_zero]

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualRellich
