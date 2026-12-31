import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open private native_scalar_product_first from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
universe u

/-- The regular SOURCE supplies the original positive full-axis lifts, so both
the same weight and its reciprocal are original orbifold scalars. -/
theorem same_regular_weight_and_reciprocal_are_original_orbifold_scalars
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (isR : Bool → Prop)
    (hRegular :
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR) :
    ASDDomains.OrbifoldScalar S.bundle S.atlas S.weight ∧
      ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q => (S.weight q)⁻¹) := by
  exact ⟨KnotHolonomy.ContractRevision20261020.ASDDomains.positiveOrbifoldScalar_to_original
    S.bundle S.atlas hRegular.2,
    OriginalASDDataToCoulombQuotient.same_full_positive_lift_supplies_the_same_inverse_weight
      S hRegular.2⟩

/-- The same B1486 normalized first scalar jet controls the actual conjugated
rank-one native derivative. The assertion is pointwise, so no additional
preferred-frame measurability premise is hidden in the estimate. -/
theorem same_regular_weight_controls_the_actual_conjugated_first_derivative :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    let E := S.bundle;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    let Tan := TangentSpace (𝓡 4) (M := P);
    S.GeometryConditions → ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉
              Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
        ∃ C : ℝ, 0 < C ∧
          ∀ (b : ASDAdjoint.CovariantTensor E 1),
            CovariantSobolev.SmoothTensor ad b →
            ∀ (q : P) (U V : Tan q), g.tensor q U U ≤ 1 →
              let dφ : Tan q →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q;
              let difference := (S.weight q)⁻¹ •
                CovariantSobolev.jetAt ad g D.val (fun p => S.weight p • b p) 1 q ![U,V] -
                CovariantSobolev.jetAt ad g D.val b 1 q ![U,V];
              difference = ((S.weight q)⁻¹ * dφ U) • b q ![V] ∧
              ‖difference‖ ≤ C * ‖b q ![V]‖ := by
  intro K disk ν omega S G P E g D ad Tan hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨_, hpos, hw, hwi, hAll⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨C, hC, hBound⟩ := hAll 1
  refine ⟨C, hC, ?_⟩
  intro b hb q U V hU dφ difference
  have hUnit : ∀ i : Fin (CovariantSobolev.tensorRank 0 1),
      g.tensor q (![U] i) (![U] i) ≤ 1 := by
    intro i
    fin_cases i
    exact hU
  have hDiff := (hBound q ![U] hUnit).1
  rw [OriginalASDDataToCoulombQuotient.original_real_first_scalar_jet_eq_native_differential]
    at hDiff
  have hProduct := native_scalar_product_first S hGeom S.weight b hw hb q U V
  have hExact : difference = ((S.weight q)⁻¹ * dφ U) • b q ![V] := by
    dsimp only [difference, dφ]
    rw [hProduct]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt (hpos q)),
      one_smul]
    dsimp only [ad, g, D]
    exact add_sub_cancel_right _ _
  refine ⟨hExact, ?_⟩
  rw [hExact, norm_smul]
  exact mul_le_mul_of_nonneg_right hDiff (norm_nonneg _)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
