import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarExpansion
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCoreProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoordinateCutoffs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarExpansion
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoordinateFrameExpansion
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoordinateCutoffs
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCoreProducts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4000000

open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts

universe u v

/-- Finite tensor expansion uses only the original tangent vector space
structure; no auxiliary norm on tangent spaces is required. -/
theorem same_algebraic_real_tensor_has_its_finite_coordinate_expansion
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p n : ℕ} (T : MultilinearMap ℝ (fun _ : Fin p => E) ℝ)
    (e : Fin n → E) (v : Fin p → E) (d : Fin p → Fin n → ℝ)
    (hv : ∀ j, v j = ∑ i, d j i • e i) :
    T v = ∑ β : Fin p → Fin n, (∏ j, d j (β j)) * T (fun j => e (β j)) := by
  classical
  have heq : v = fun j => ∑ i, d j i • e i := funext hv
  rw [heq]
  calc
    T (fun j => ∑ i, d j i • e i) =
        ∑ β : Fin p → Fin n, T (fun j => d j (β j) • e (β j)) :=
      T.map_sum (fun j i => d j i • e i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro β _
      simpa only [smul_eq_mul] using
        T.map_smul_univ (fun j => d j (β j)) (fun j => e (β j))

/-- Every original smooth real tensor coordinate can multiply each admitted
higher jet of the same original rank-one core measurably. The original preferred
metric frame is kept. Four actual coordinate cutoffs, the same low IY and the
actual zero-support theorem supply the needed products without a frame premise. -/
theorem same_smooth_scalar_tensor_multiplies_every_admitted_original_jet_measurably
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (k : ℕ)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k)
      (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) p),
      CovariantSobolev.SmoothTensor ℝ T →
      ∀ (α : Fin p → Fin 4) (j : Fin (k + 1))
        (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (L : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j →L[ℝ] Z),
        AEStronglyMeasurable (fun q =>
          T q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i)) •
            L (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j q))
          S.measure := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro TY hTY IY targetFrame hRead k b p T hT α j Z _ _ L
  let w := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val
  apply aestronglyMeasurable_of_same_local_open_restrictions S.measure
  intro a
  obtain ⟨U, χ, hU, haU, hSub, hSmooth, hCoordinates⟩ :=
    the_same_fixed_chart_has_four_actual_smooth_coordinate_cutoffs P a
  obtain ⟨c, hc, hCvalue⟩ :=
    same_smooth_real_tensor_has_measured_anchored_coefficients S.measure p T hT a U hU hSub
  let ξ (i : Fin 4) (q : P) (l : Fin 4) : ℝ :=
    mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (χ i) q
      (CovariantSobolev.metricFrame S.metricData.metric q l)
  let y (i : Fin 4) (q : P) :=
    modelRows (preferredOrientationSign G q) (ξ i q) (w 0 q)
  have hY (i : Fin 4) : AEStronglyMeasurable (y i) S.measure :=
    same_original_low_target_supplies_the_actual_cutoff_symbol_measurability
      S hGeom TY hTY IY targetFrame hRead (χ i) b.val.val (hSmooth i).1 b.val.property.1
  have hRows (i : Fin 4) : y i =ᵐ[S.measure]
      fun q => modelRows (preferredOrientationSign G q) (ξ i q) (w 0 q) :=
    Eventually.of_forall fun _ => rfl
  have hMeasured := same_actual_core_cutoff_rows_supply_the_literal_physical_higher_products
    S hGeom k b 4 (preferredOrientationSign G) ξ y hY hRows j Z
      ((Fin p → Fin 4) → ℝ) c hc (scalarCoordinateAction p α L)
      (scalarCoordinateAction_continuous p α L)
  refine ⟨U, hU, haU, ?_⟩
  apply hMeasured.restrict.congr
  filter_upwards [ae_restrict_mem hU.measurableSet] with q hq
  let e : Fin 4 → TangentSpace (𝓡 4) q :=
    fun i => chartFrame a (extChartAt (𝓡 4) a q) i
  have hVectors (t : Fin p) :
      CovariantSobolev.metricFrame S.metricData.metric q (α t) =
        ∑ i : Fin 4, ξ i q (α t) • e i := by
    refine (the_same_actual_chartFrame_expands_every_tangent_vector a q (hSub hq)
      (CovariantSobolev.metricFrame S.metricData.metric q (α t))).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z : ℝ => z • e i)
      (congrArg (fun F => F (CovariantSobolev.metricFrame S.metricData.metric q (α t)))
        (hCoordinates q hq i).2).symm
  have hExpansion := same_algebraic_real_tensor_has_its_finite_coordinate_expansion
    (E := TangentSpace (𝓡 4) q) (T q).toMultilinearMap e
      (fun t => CovariantSobolev.metricFrame S.metricData.metric q (α t))
      (fun t i => ξ i q (α t)) hVectors
  change T q (fun t => CovariantSobolev.metricFrame S.metricData.metric q (α t)) =
    ∑ β : Fin p → Fin 4, (∏ t, ξ (β t) q (α t)) * T q (fun t => e (β t)) at hExpansion
  have hScalar : (∑ β : Fin p → Fin 4, c q β * ∏ t, ξ (β t) q (α t)) =
      T q (fun t => CovariantSobolev.metricFrame S.metricData.metric q (α t)) := by
    rw [hExpansion]
    apply Finset.sum_congr rfl
    intro β _
    rw [hCvalue q hq β]
    exact mul_comm _ _
  change (∑ β : Fin p → Fin 4, c q β * ∏ t, ξ (β t) q (α t)) • L (w j q) = _
  rw [hScalar]

/-- The actual B1486 regular-weight witnesses now multiply every existing
higher core slot in L2, with the same all-order physical coefficient bounds.
Measurability is asserted for these actual products, without imposing a
measurability premise on the preferred tangent frame itself. -/
theorem same_regular_source_supplies_all_normalized_scalar_products_on_its_actual_higher_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
      ∃ (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
        (hiφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (S.weight q)⁻¹)),
        let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
          S.metricData.metric S.weight hφ;
        let Jiφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
          S.metricData.metric (fun q => (S.weight q)⁻¹) hiφ;
        ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
          ∀ (k : ℕ)
            (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 1 k)
            (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4)
            (j : Fin (k + 1)) (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
            (L : CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 1 j →L[ℝ] Z),
            let w := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val;
            let cp := fun q => (S.weight q)⁻¹ *
              Jφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i));
            let cm := fun q => S.weight q *
              Jiφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i));
            MemLp (fun q => cp q • L (w j q)) 2 S.measure ∧
            MemLp (fun q => cm q • L (w j q)) 2 S.measure ∧
            ∀ q : P,
              ‖cp q • L (w j q)‖ ≤ (C * ‖L‖) * ‖w j q‖ ∧
              ‖cm q • L (w j q)‖ ≤ (C * ‖L‖) * ‖w j q‖ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead
  obtain ⟨hφ, hiφ, hAll⟩ :=
    OriginalASDRegularSourcePRO002HigherWeightCoordinates.same_regular_source_bounds_every_original_normalized_scalar_jet_coordinate
      S hGeom isR hRegular endRegion hOpen hRegion
  refine ⟨hφ, hiφ, ?_⟩
  intro Jφ Jiφ n
  obtain ⟨C, hC, hBound⟩ := hAll n
  refine ⟨C, hC, ?_⟩
  intro k b α j Z _ _ L w cp cm
  have hp := same_smooth_scalar_tensor_multiplies_every_admitted_original_jet_measurably
    S hGeom TY hTY IY targetFrame hRead k b (CovariantSobolev.tensorRank 0 n)
      (Jφ n) (OriginalASDDataToCoulombQuotient.original_real_scalar_jet_smooth
        S.metricData.metric S.weight hφ n) α j Z L
  have hm := same_smooth_scalar_tensor_multiplies_every_admitted_original_jet_measurably
    S hGeom TY hTY IY targetFrame hRead k b (CovariantSobolev.tensorRank 0 n)
      (Jiφ n) (OriginalASDDataToCoulombQuotient.original_real_scalar_jet_smooth
        S.metricData.metric (fun q => (S.weight q)⁻¹) hiφ n) α j Z L
  have hcp : AEStronglyMeasurable (fun q => cp q • L (w j q)) S.measure := by
    have h := hiφ.continuous.aestronglyMeasurable.smul hp
    apply h.congr
    exact Eventually.of_forall fun q => smul_smul _ _ _
  have hcm : AEStronglyMeasurable (fun q => cm q • L (w j q)) S.measure := by
    have h := hφ.continuous.aestronglyMeasurable.smul hm
    apply h.congr
    exact Eventually.of_forall fun q => smul_smul _ _ _
  have hNorm (q : P) :
      ‖cp q • L (w j q)‖ ≤ (C * ‖L‖) * ‖w j q‖ ∧
      ‖cm q • L (w j q)‖ ≤ (C * ‖L‖) * ‖w j q‖ := by
    have hcpBound : ‖cp q‖ ≤ C := (hBound q α).1
    have hcmBound : ‖cm q‖ ≤ C := (hBound q α).2
    constructor
    · rw [norm_smul]
      exact (mul_le_mul hcpBound (L.le_opNorm (w j q)) (norm_nonneg _) (le_of_lt hC)).trans_eq
        (mul_assoc C ‖L‖ ‖w j q‖).symm
    · rw [norm_smul]
      exact (mul_le_mul hcmBound (L.le_opNorm (w j q)) (norm_nonneg _) (le_of_lt hC)).trans_eq
        (mul_assoc C ‖L‖ ‖w j q‖).symm
  exact ⟨(b.val.property.2 j).of_le_mul hcp (Eventually.of_forall fun q => (hNorm q).1),
    (b.val.property.2 j).of_le_mul hcm (Eventually.of_forall fun q => (hNorm q).2), hNorm⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts
