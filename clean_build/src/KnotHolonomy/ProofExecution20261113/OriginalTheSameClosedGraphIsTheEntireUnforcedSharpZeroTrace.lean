import KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices
import KnotHolonomy.ProofExecution20261113.OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows
import KnotHolonomy.ProofExecution20261113.OriginalComplementCurvatureIsContinuousAlongAllSmoothNativeVectorFields
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndSliceDifferenceIsGloballyBoundedInThePhysicalConeFrame
import KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalChargedDualSuppliesItsTwoPhysicalSelfDualTests

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open scoped Matrix Matrix.Norms.Elementwise Classical
attribute [local instance] LieRing.ofAssociativeRing
open KnotHolonomy.Family.KnotComplement
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalPerturbationUncutGradientMeasure
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 64000
set_option maxHeartbeats 240000000
set_option synthInstance.maxSize 5600
set_option synthInstance.maxHeartbeats 4500000

open OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows
open OriginalASDPerturbedCoreHasItsActualEndRestrictions
open OriginalComplementCurvatureIsContinuousAlongAllSmoothNativeVectorFields
open OriginalTrueEndSliceDifferenceIsGloballyBoundedInThePhysicalConeFrame
open private uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

open private curvature_unique from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private original_pointwise_zero_tensor_has_zero_old_read from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
open private readNonzero from
  KnotHolonomy.ProofExecution20261113.OriginalChargedDualSuppliesItsTwoPhysicalSelfDualTests

open KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices
open private OriginalFlatSliceEstimate the_same_zero_parameter_has_zero_matrix_and_zero_physical_gradient from
  KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameClosedGraphIsTheEntireUnforcedSharpZeroTrace

universe u

section

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

private theorem continuous_spatialRows_on_the_same_complement
    (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)) (A : SmoothConnection K) :
    Continuous (spatialRows ν A) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 2 × Fin 2 => ℂ)).comp
    (continuous_pi fun i => ?_)
  let X := fun y : Complement K => patchedConeFrame K (ν : ℝ) 1 y (coneHodgeFirst i.1)
  let Y := fun y : Complement K => patchedConeFrame K (ν : ℝ) 1 y (coneHodgeSecond i.1)
  have hc := the_same_full_complement_curvature_is_continuous_on_every_pair_of_native_smooth_tangent_sections
    K A X Y (patchedConeFrame_contMDiff K hν.ne' 1 _) (patchedConeFrame_contMDiff K hν.ne' 1 _)
  exact (continuous_const (y := (Real.sqrt 2)⁻¹)).smul ((continuous_apply i.2.2).comp ((continuous_apply i.2.1).comp hc))

private theorem zero_end_coefficient
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    ASDReference.endCoefficient S.bundle side (ASDGeometry.endPoint S.completion side p hp) 0 = 0 := by
  let G := S.completion
  let E := S.bundle
  let q := ASDGeometry.endPoint G side p hp
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let e := if side then E.outer else E.inner
  let _ : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
  have hBase : q.val ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  have hReadZero : ASDReference.endCoefficient E side q 0 =
      e.continuousLinearMapAt ℂ q.val 0 := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hBase]
    cases side <;> rfl
  exact hReadZero.trans (map_zero _)

private theorem actual_zero_lift_on_the_same_native_end
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < (ν : ℝ))
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (hP : ∀ e, SeriesAnalyticGoal (P.family e)) (hpath : ∀ e t, timePath P e t = 0)
    (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a)) :
    actualTimedLift S P.family V (timePath P) (coreConnection S a) R 0 := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro side p ht hp v w z
  have hz := (the_same_zero_parameter_has_zero_matrix_and_zero_physical_gradient
    hν (P.family side) (V side) (hP side) (R.connection side p.2 ht)).1
  change ASDReference.endCoefficient S.bundle side (ASDGeometry.endPoint S.completion side p hp) 0 = _
  rw [zero_end_coefficient S side p hp, hpath, hz]
  apply WithLp.ofLp_injective 2
  funext i
  simp only [WithLp.ofLp_zero, Pi.zero_apply, _root_.zero_apply, smul_zero, sub_zero,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

private theorem signed_rows_are_available_at_almost_every_time
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (hNormal : ActualFlatNormalConvention S) (hFlat : S.BoundaryIsFlat)
    (hFrames : ActualSourceFrameReads S)
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (R : EndRestrictionOutput S (coreConnection S a))
    (F : ASDClosedGraph.TwoForm S.bundle) (hA : sameNativeSmoothPrototype S a A F)
    (hrows : exactForcedFrameRows S P V a R F 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
        let Z := R.connection e ⟨t, zero_lt_one.trans ht⟩ ht
        MemLp (spatialRows ν Z) 2 (endBaseVolume K ν e) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro e c hc
  let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
  obtain ⟨raw, _, _, _, _, hRead⟩ :=
    actual_continuous_reads S hG.metric.1 hG hNormal hFlat hFrames
  have hF : MemLp (readOriginalFullCurvature S F) 2 S.measure :=
    MemLp.ae_eq (hRead (actualCoreOf S a) F hA.2.2).1 (Lp.memLp (raw (actualCoreOf S a)))
  let d := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
  have hd : Integrable d S.measure :=
    ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF).div_const 2
  have htrans := (uncut_signed_curvature_transport S e c hc d hd).1
  unfold uncutRealTimeProduct at htrans
  filter_upwards [htrans.prod_right_ae] with t htInt
  intro ht Z
  have hcont := continuous_spatialRows_on_the_same_complement _ ν (Nat.cast_pos.mpr hG.metric.1) Z
  apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
  apply htInt.mono' (hcont.norm.pow 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  change ‖‖spatialRows ν Z y‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hrows e c hc t ht y).2.symm

/-- Only the two estimates for smooth connections with individually bounded
difference are used. They are independent of S.order, of the core sequence
and of any regularity assumption on a quotient. -/
private theorem one_choice_works_on_all_original_unperturbed_cores_at_both_actual_ends
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (hNormal : ActualFlatNormalConvention S) (hFlat : S.BoundaryIsFlat)
    (hFrames : ActualSourceFrameReads S)
    (hcmp : ∀ e, OriginalFlatSliceEstimate (ASDGeometry.endKnot (K := K) e)
        ν (S.boundary e) 4) :
    ∃ ε C M : Bool → ℝ, ∀ (P : CobordismPerturbations.Data K)
      (V : ∀ e, SmoothGradientOutput ν (P.family e)),
      (∀ e, SeriesAnalyticGoal (P.family e)) →
      (∀ e t, timePath P e t = 0) →
      smallSelection 0 (timePath P) ε C M (fun _ => 0) (fun _ => 0) ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle), sameNativeSmoothPrototype S a A F →
        ∃ R : EndRestrictionOutput S (coreConnection S a),
          actualTimedLift S P.family V (timePath P) (coreConnection S a) R 0 ∧
          sameUncutPhysicalSlices S P.family V (timePath P) 0 ε C M
            (fun _ => 0) (fun _ => 0) a R F 0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  have hν : 0 < (ν : ℝ) := Nat.cast_pos.mpr hG.metric.1
  choose ε C M h using fun e : Bool =>
    a_fourth_power_flat_comparison_supplies_every_actual_unforced_slice_input
      (ASDGeometry.endKnot (K := K) e) ν hν (S.boundary e) (hcmp e)
  refine ⟨ε, C, M, ?_⟩
  intro P V hP hpath
  constructor
  · intro e
    refine ⟨(h e).1, (h e).2.1, (h e).2.2.1, le_rfl, le_rfl, fun t _ => ?_⟩
    simp only [hpath, norm_zero, mul_zero, le_refl]
  intro a A F hA
  obtain ⟨R, _⟩ := the_original_perturbed_core_has_its_actual_end_restrictions S hG a
  have hlift := actual_zero_lift_on_the_same_native_end S hν P V hP hpath a R
  have hsplit :=
    (the_original_signed_slice_norm_reads_the_actual_spatial_and_temporal_rows
      S P V hG.metric.1 hG hP a).2 A R F 0 hA
  have hrows := hsplit.2 (hsplit.1.mpr hlift)
  refine ⟨R, hlift, ?_⟩
  intro e c hc
  filter_upwards [signed_rows_are_available_at_almost_every_time
    S hG hNormal hFlat hFrames P V a A R F hA hrows e c hc] with t ht
  intro ht₁ Z μ
  let τ : Completion.PositiveTime := ⟨t, zero_lt_one.trans ht₁⟩
  obtain ⟨_, N, hN, hbd, _⟩ :=
    every_actual_smooth_core_has_bounded_square_integrable_relative_rows_on_the_same_end_slice
      S hν hG a A F hA R e τ ht₁
  have hF : MemLp (spatialRows ν Z) 2 μ := ht ht₁
  let U := hF.toLp (spatialRows ν Z)
  have hU : (fun y => U y) =ᵐ[μ] spatialRows ν Z := hF.coeFn_toLp
  refine ⟨U, 0, ?_, ?_⟩
  · rw [hpath]
    exact (h e).2.2.2 (P.family e) (V e) (hP e) Z ⟨N, hN, hbd⟩ U hU
  · filter_upwards [hU, Lp.coeFn_zero (E := Triples) (p := 2) (μ := μ)] with y hu hzero
    obtain ⟨hgrad, hcurv⟩ := hrows e c hc t ht₁ y
    refine ⟨?_, temporalRows S F e τ y, ?_⟩
    · have hg := (the_same_zero_parameter_has_zero_matrix_and_zero_physical_gradient
        hν (P.family e) (V e) (hP e) Z).2 y
      rw [hpath] at hgrad
      rw [hgrad, show formRows ν ((V e).gradient 0 Z) y = (0 : Lp Triples 2 μ) y
        from hg.trans hzero.symm]
    · rw [hu]
      exact hcurv

variable (S : ASDSetup.Raw.{u} disk ν omega)

private theorem zero_self_dual_row :
    ASDClosedGraph.selfDualPart S.bundle S.metricData.metric 0 = 0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  funext q
  let _ : NormedAddCommGroup (S.bundle.Fiber q) :=
    ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : InnerProductSpace ℂ (S.bundle.Fiber q) :=
    ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : NormedSpace ℝ (S.bundle.Fiber q) :=
    ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : FiniteDimensional ℂ (S.bundle.Fiber q) :=
    ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : CompleteSpace (S.bundle.Fiber q) :=
    ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  apply ContinuousAlternatingMap.ext
  intro v
  simp [ASDClosedGraph.selfDualPart, ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply]

private theorem sharp_at_zero (Z : ℕ → Atom S) (value : ℕ → ℝ≥0)
    (further : ℕ → ℕ → ℝ≥0) (D : ℕ → ℝ≥0)
    (Ω : ActualCore S → Coefficients → PhysicalBodyRead S)
    (htable : sharpBodyTable S Z value further D Ω) (a : ActualCore S) :
    Ω a 0 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hbound, _⟩ := htable.2.2 a
  have h := hbound 0
  rw [norm_zero] at h
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  by_contra! hpos
  linarith only [h, pow_pos hpos 2]

private theorem actual_trace_has_the_same_zero_coefficient_for_any_two_sharp_tables
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (ε C M : Bool → ℝ)
    (Ω Ω' : ActualCore S → Coefficients → PhysicalBodyRead S)
    (hΩ : ∀ a, Ω a 0 = 0) (hΩ' : ∀ a, Ω' a 0 = 0)
    (x : S.Configuration) (a : ℕ → ActualCore S)
    (z : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (h : actualFullZeroTrace S P.family V (timePath P) 0 ε C M
      (fun _ => 0) (fun _ => 0) Ω 0 x a z F W) :
    actualFullZeroTrace S P.family V (timePath P) 0 ε C M
      (fun _ => 0) (fun _ => 0) Ω' 0 x a z F W := by
  refine ⟨h.1, fun n => ?_⟩
  obtain ⟨A, R, D, d, hA, hW, hcuts, hD, hr, hd, heq⟩ := h.2 n
  refine ⟨A, R, D, d, hA, hW, hcuts, hD, ?_, hd, heq⟩
  have he : Ω (a n) 0 = Ω' (a n) 0 := (hΩ _).trans (hΩ' _).symm
  rw [← he]
  exact hr

private theorem a_smooth_original_graph_pair_has_the_same_full_core_rows
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (ε C M : Bool → ℝ)
    (hrows : ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (F : ASDClosedGraph.TwoForm S.bundle), sameNativeSmoothPrototype S a A F →
      ∃ R : EndRestrictionOutput S (coreConnection S a),
        actualTimedLift S P.family V (timePath P) (coreConnection S a) R 0 ∧
        sameUncutPhysicalSlices S P.family V (timePath P) 0 ε C M
          (fun _ => 0) (fun _ => 0) a R F 0)
    (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (hΩ : ∀ a, Ω a 0 = 0)
    (u : S.Configuration × EquationSpace S)
    (hu : u ∈ ASDClosedGraph.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order (fun _ => 1)) :
    ∃ (a : ActualCore S) (F : ASDClosedGraph.TwoForm S.bundle),
      u.1 = actualCoreOf S a ∧
      fullCoreRows S P.family V (timePath P) 0 ε C M (fun _ => 0) (fun _ => 0)
        Ω 0 a u.2 F 0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  obtain ⟨a, d, F, hx, hy, hF, hplus⟩ := hu
  obtain ⟨A, H, hA⟩ := actual_core_smooth_cartan_reads_the_same_weak_row S a
  have hh := hA.2.1
  rw [hA.1] at hh
  have he := curvature_unique S.bundle (coreConnection S a) H F hh hF
  have hA' : sameNativeSmoothPrototype S a A F := he ▸ hA
  obtain ⟨R, hW, hcuts⟩ := hrows a A F hA'
  refine ⟨a, F, Subtype.ext hx, A, R, 0, d, hA', hW, hcuts, zero_self_dual_row S,
    ?_, hy, ?_⟩
  · rw [hΩ]
    filter_upwards [Lp.coeFn_zero (E := ActualReadVector) (p := 2) (μ := S.measure)] with q hq
    exact (original_pointwise_zero_tensor_has_zero_old_read S 0 q rfl).trans hq.symm
  · intro q
    have hp : d.val.val q =
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap := by
      let _ : NormedAddCommGroup (S.bundle.Fiber q) :=
        ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
      let _ : InnerProductSpace ℂ (S.bundle.Fiber q) :=
        ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
      let _ : NormedSpace ℝ (S.bundle.Fiber q) :=
        ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
      let _ : IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
        ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
      let _ : FiniteDimensional ℂ (S.bundle.Fiber q) :=
        ASDAdjoint.fiberFiniteDimensional S.bundle q
      let _ : CompleteSpace (S.bundle.Fiber q) :=
        ASDAdjoint.fiberCompleteSpace S.bundle q
      let _ : NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
        inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
      let _ : InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
        inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
      let _ : NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
        inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
      refine (hplus q).trans ?_
      rw [inv_one]
      exact one_smul ℝ _
    rw [zero_self_dual_row S, hp]
    simp

private theorem an_unforced_full_trace_lies_in_the_actual_original_equation
    (hG : S.GeometryConditions) (hNormal : ActualFlatNormalConvention S)
    (hFlat : S.BoundaryIsFlat) (hFrames : ActualSourceFrameReads S)
    (hPDE : ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1))
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (ε C M : Bool → ℝ)
    (hsel : smallSelection 0 (timePath P) ε C M (fun _ => 0) (fun _ => 0))
    (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
    (hZ : ∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q)
    (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S)
    (htable : sharpBodyTable S Z value further D Ω)
    (x : S.Configuration) (a : ℕ → ActualCore S)
    (z : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (h : actualFullZeroTrace S P.family V (timePath P) 0 ε C M
      (fun _ => 0) (fun _ => 0) Ω 0 x a z F W) :
    ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) x := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  obtain ⟨D', Ω', htable', energy⟩ :=
    the_original_forced_body_has_its_actual_global_energy_control
      S hG.metric.1 hG hNormal hFlat hFrames Z value further hZ
  have h' := actual_trace_has_the_same_zero_coefficient_for_any_two_sharp_tables
    S P V ε C M Ω Ω' (sharp_at_zero S Z value further D Ω htable)
      (sharp_at_zero S Z value further D' Ω' htable') x a z F W h
  obtain ⟨H, _, _, p, _, _, _, _, hH, _, _, _, hp, _, _, _, _, _, _, _,
      hsplit, hz, hd, _⟩ :=
    energy P.family V (timePath P) 0 ε C M (fun _ => 0) (fun _ => 0) 0 x a z F W
      le_rfl zero_lt_one hsel h'
  have hp₀ : p = 0 := by
    rw [norm_zero] at hd
    apply norm_eq_zero.mp
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra! hpos
    linarith only [hsplit, hz, hd, pow_pos hpos 2]
  rw [hp₀] at hp
  apply (hPDE x).mpr
  obtain ⟨α, dα, Fref, hphys, hweak, href, hid⟩ := hH
  refine ⟨α, dα, Fref, H, hphys, hweak, href, hid, ?_⟩
  filter_upwards [hp, Lp.coeFn_zero (E := ActualReadVector) (p := 2) (μ := S.measure)]
    with q hq hzq
  by_contra hne
  exact readNonzero S _ q hne (hq.symm.trans hzq)

end

/-- The full trace agrees with the actual original unweighted zero set.
The reverse inclusion uses the two zero-coefficient energy bounds, not a
pointwise assertion about an arbitrary representative of an L² class. -/
theorem the_same_original_closed_graph_is_the_entire_unforced_sharp_zero_trace :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → ActualFlatNormalConvention S →
    S.BoundaryIsFlat → ActualSourceFrameReads S →
    ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) →
    (∀ e, OriginalFlatSliceEstimate (ASDGeometry.endKnot (K := K) e)
        ν (S.boundary e) 4) →
    ∃ ε C M : Bool → ℝ, ∀ (P : CobordismPerturbations.Data K)
      (V : ∀ e, SmoothGradientOutput ν (P.family e)),
      (∀ e, SeriesAnalyticGoal (P.family e)) →
      (∀ e t, timePath P e t = 0) →
      smallSelection 0 (timePath P) ε C M (fun _ => 0) (fun _ => 0) ∧
      ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      sharpBodyTable S Z value further D Ω →
      {x : S.Configuration | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
         (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
         actualFullZeroTrace S P.family V (timePath P) 0 ε C M
           (fun _ => 0) (fun _ => 0) Ω 0 x a z F W} =
      {x : S.Configuration | ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) x} := by
  intro K disk ν omega S hG hNormal hFlat hFrames hPDE hcmp
  obtain ⟨ε, C, M, common⟩ :=
    one_choice_works_on_all_original_unperturbed_cores_at_both_actual_ends S hG hNormal hFlat hFrames hcmp
  refine ⟨ε, C, M, ?_⟩
  intro P V hP hpath
  obtain ⟨hsel, hrows⟩ := common P V hP hpath
  refine ⟨hsel, ?_⟩
  intro Z value further D Ω hZ htable
  apply Set.ext
  intro x
  constructor
  · rintro ⟨a, z, F, W, ht⟩
    exact an_unforced_full_trace_lies_in_the_actual_original_equation S hG hNormal hFlat hFrames
      hPDE P V ε C M hsel Z value further hZ D Ω htable x a z F W ht
  rintro ⟨z₀, hz₀, hgraph⟩
  change (x, z₀) ∈ closure (ASDClosedGraph.CoreGraph S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1)) at hgraph
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hgraph
  have rows (n : ℕ) :=
    a_smooth_original_graph_pair_has_the_same_full_core_rows
      S P V ε C M hrows Ω (sharp_at_zero S Z value further D Ω htable) (u n) (hu n)
  choose a F hpair using rows
  refine ⟨a, fun n => (u n).2, F, fun _ => 0, ⟨z₀, hz₀, ?_⟩, fun n => (hpair n).2⟩
  exact hlim.congr fun n => Prod.ext (hpair n).1 rfl

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → ActualFlatNormalConvention S →
    S.BoundaryIsFlat → ActualSourceFrameReads S →
    ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) →
    (∀ e, OriginalFlatSliceEstimate (ASDGeometry.endKnot (K := K) e)
        ν (S.boundary e) 4) →
    ∃ ε C M : Bool → ℝ, ∀ (P : CobordismPerturbations.Data K)
      (V : ∀ e, SmoothGradientOutput ν (P.family e)),
      (∀ e, SeriesAnalyticGoal (P.family e)) →
      (∀ e t, timePath P e t = 0) →
      smallSelection 0 (timePath P) ε C M (fun _ => 0) (fun _ => 0) ∧
      ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      sharpBodyTable S Z value further D Ω →
      {x : S.Configuration | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
         (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
         actualFullZeroTrace S P.family V (timePath P) 0 ε C M
           (fun _ => 0) (fun _ => 0) Ω 0 x a z F W} =
      {x : S.Configuration | ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) x} := the_same_original_closed_graph_is_the_entire_unforced_sharp_zero_trace.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameClosedGraphIsTheEntireUnforcedSharpZeroTrace
