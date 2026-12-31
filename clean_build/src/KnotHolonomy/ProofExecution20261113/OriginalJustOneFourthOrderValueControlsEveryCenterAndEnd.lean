import KnotHolonomy.ProofExecution20261113.OriginalFourSpareOrdersGiveTheSameGlobalPointwiseBoundAndTail
import KnotHolonomy.ProofExecution20261113.OriginalFourSpareSlotsAlreadyControlTheActualCenterTangents

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates
open private originalMetricVolume_hasFinitePositiveNeighborhoods from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private continuous_norm_le_of_read unit_zero_norm_sq singleton_frame_le from
  KnotHolonomy.ProofExecution20261113.OriginalFourSpareOrdersGiveTheSameGlobalPointwiseBoundAndTail
open private local_cover_diagonal_upper_bound metric_one_form_bound from
  KnotHolonomy.ProofExecution20261113.OriginalFourSpareSlotsAlreadyControlTheActualCenterTangents

namespace KnotHolonomy.ProofExecution20261113.OriginalJustOneFourthOrderValueControlsEveryCenterAndEnd

universe u

/- Transport only the membership proof.  The representative used in
the almost-everywhere identity remains the given zeroth projection. -/
private theorem zeroth_read :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  ∀ (_q₀ : P) (k : ℕ), 4 ≤ k →
    ∀ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
    let F := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0
    ∀ f : P → F, ⇑(z.val 0) =ᵐ[μ] f →
      ∃ w : Lp F ∞ μ, ⇑w =ᵐ[μ] f := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ hGeom q₀ k hk z F f hzero
  let X := originalNativeSobolevSubmodule S 1 k
  have hX : (X : Set (ASDDomains.JetSpace μ 1 k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A D 1 k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  let x : X := ⟨z.val, by
    change z.val ∈ (X : Set _)
    rw [hX]
    exact z.property⟩
  obtain ⟨_, _, hslot⟩ :=
    OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
      S hGeom q₀ 1 0
  obtain ⟨I, _, hI⟩ := hslot k hk X hX
  have hval : ⇑(I x) =ᵐ[μ] ⇑(z.val 0) := hI x
  exact ⟨I x, hval.trans hzero⟩

/- Take continuity of the physical norm at order zero.  No pointwise
choice of the Lp representative is required, even at the centers. -/
private theorem zeroth_frame_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ Z : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
    let f := fun q : P => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      g S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) Z 0 q
    ∀ k : ℕ, 4 ≤ k →
    ∀ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
    ⇑(z.val 0) =ᵐ[μ] f →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : P) (i : Fin 4),
      ‖Z q ![CovariantSobolev.metricFrame g q i]‖ ≤ B := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ hGeom hAdj hTan Z hZ f k hk z hzero
  by_cases hp : Nonempty P
  · obtain ⟨q₀⟩ := hp
    obtain ⟨w, hw⟩ := zeroth_read S hGeom q₀ k hk z f hzero
    obtain ⟨hc, _⟩ :=
      OriginalThePhysicalJetNormIsContinuousAndEverySelectedSlotVanishes.the_physical_jet_norm_is_continuous_and_every_selected_slot_vanishes
        S hGeom hAdj hTan q₀ Z hZ
    let _ : Measure.IsOpenPosMeasure μ :=
      (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
    have hnorm : ∀ q : P, ‖f q‖ ≤ ‖w‖ :=
      continuous_norm_le_of_read w f hw (hc 0)
    refine ⟨‖w‖, norm_nonneg _, ?_⟩
    intro q i
    exact (singleton_frame_le (fun v => Z q v) (CovariantSobolev.metricFrame g q)
      ‖f q‖ (norm_nonneg _) (unit_zero_norm_sq S Z q) i).trans (hnorm q)
  · exact ⟨0, le_rfl, fun q => (hp ⟨q⟩).elim⟩

/- Recover the factor w before using the upper bound w ≤ 1.  The
first estimate is the one needed for the comparison along the end. -/
private theorem restore_both_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : ℝ) (hw : 0 < w) (hu : w ≤ 1)
    (y : F) (B : ℝ) (hB : 0 ≤ B) (hy : ‖w⁻¹ • y‖ ≤ B) :
    ‖y‖ ≤ B * w ∧ ‖y‖ ≤ B := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), mul_comm,
    ← div_eq_mul_inv] at hy
  have hweighted := (div_le_iff₀ hw).mp hy
  exact ⟨hweighted, hweighted.trans (mul_le_of_le_one_right hB hu)⟩

/- The metric bound is local on the entire chart. The pullback
identity is used only after the off-axis membership proof is given. -/
private theorem cover_bound_of_frame :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  let E := S.bundle;
  let g := S.metricData.metric;
  S.GeometryConditions →
  ∀ (aa : ASDAdjoint.CovariantTensor E 1) (B : ℝ), 0 ≤ B →
    (∀ (q : P) (i : Fin 4),
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B) →
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      ∀ x : Model 4, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖ := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro E g hGeom aa B hB hslot s C x
  obtain ⟨_, gc, _, hMetric, _⟩ :=
    same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
  obtain ⟨R, hR, hdiag⟩ := local_cover_diagonal_upper_bound gc x
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  refine ⟨4 * B * R, mul_nonneg (mul_nonneg (by norm_num) hB) hR₀, ?_⟩
  filter_upwards [hdiag] with z hz
  intro hoff v
  let p : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z, hoff⟩
  let q : P := ASDAdjoint.coverPoint ν C.chart p
  let w := ASDAdjoint.coverTangent ν C.chart p v
  have hread : originalCoverMetricLinear gc p.val v v = g.tensor q w w := by
    rw [original_cover_metric_linear_value]
    exact hMetric p v v
  have hquad : g.tensor q w w ≤ R * ‖v‖ ^ 2 := by
    rw [← hread]
    exact hz v
  exact metric_one_form_bound g q (aa q) B (hslot q) w R ‖v‖ hR (norm_nonneg v) hquad

theorem just_one_fourth_order_value_controls_every_center_and_end :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  S.EndWeightConditions (fun _ => True) →
  ∀ (aa : ASDAdjoint.CovariantTensor E 1),
    let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • aa q;
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    ∀ k : ℕ, 4 ≤ k →
    ∀ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
    ⇑(z.val 0) =ᵐ[μ] row 0 →
    ∃ B : ℝ, 0 ≤ B ∧
    (∀ (q : P) (i : Fin 4),
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B * S.weight q) ∧
    (∀ (q : P) (i : Fin 4),
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      ∀ x : Model 4, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖ := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ hGeom hAdj hTan hWeight aa Z hZ row k hk z hzero
  obtain ⟨B, hB, hframe⟩ :=
    zeroth_frame_bound S hGeom hAdj hTan Z hZ k hk z hzero
  have hboth (q : P) (i : Fin 4) :
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B * S.weight q ∧
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B := by
    obtain ⟨hw, hu⟩ := hWeight.1.2.1 q
    exact restore_both_bounds (S.weight q) hw hu
      (aa q ![CovariantSobolev.metricFrame g q i]) B hB (hframe q i)
  have hslot (q : P) (i : Fin 4) :
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B :=
    (hboth q i).2
  exact ⟨B, hB, fun q i => (hboth q i).1, hslot,
    cover_bound_of_frame S hGeom aa B hB hslot⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  S.EndWeightConditions (fun _ => True) →
  ∀ (aa : ASDAdjoint.CovariantTensor E 1),
    let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • aa q;
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    ∀ k : ℕ, 4 ≤ k →
    ∀ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
    ⇑(z.val 0) =ᵐ[μ] row 0 →
    ∃ B : ℝ, 0 ≤ B ∧
    (∀ (q : P) (i : Fin 4),
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B * S.weight q) ∧
    (∀ (q : P) (i : Fin 4),
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      ∀ x : Model 4, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖ := just_one_fourth_order_value_controls_every_center_and_end.{u}

end KnotHolonomy.ProofExecution20261113.OriginalJustOneFourthOrderValueControlsEveryCenterAndEnd
