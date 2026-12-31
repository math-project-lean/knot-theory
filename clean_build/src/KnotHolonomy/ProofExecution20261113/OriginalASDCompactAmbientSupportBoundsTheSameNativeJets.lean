import KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactAmbientSupportBoundsTheSameNativeJets
universe u

def ExpectedWholeB2277 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  let Tensor := ASDAdjoint.CovariantTensor S.bundle;
  let row := fun (p : ℕ) (T : Tensor p) (j : ℕ) =>
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j;
  S.GeometryConditions →
  ∀ (p k : ℕ) (T : Tensor p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
    ∀ (Q : Set M), IsCompact Q → (∀ q : P, q.val ∉ Q → T q = 0) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ k, ∀ q : P,
        ‖row p T j q‖ ≤ B ∧ (q.val ∉ Q → row p T j q = 0)

open private actual_uniformizing_open_image from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option linter.style.haveILetI false in
/-- A compact set in the original ambient space bounds every designated
metric-unit native jet of the same supported orbifold smooth tensor. -/
theorem the_original_asd_compact_ambient_support_bounds_the_same_native_jets :
    ExpectedWholeB2277.{u} := by
  intro K disk ν omega S G P M
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro Tensor row hGeom p k T hT hOrb Q hQ hZero
  classical
  have hOnCompact (j : ℕ) : ∃ B ≥ (0 : ℝ), ∀ q : P, q.val ∈ Q → ‖row p T j q‖ ≤ B := by
    let rank := CovariantSobolev.tensorRank p j
    let W : Tensor rank := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j
    have hNested :=
      OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets.the_original_higher_covariant_tensor_is_orbifold_smooth_and_its_nested_jets_are_the_same_original_slots
        S hGeom p T hT hOrb j
    have hOrbW : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas rank W := hNested.1
    have hRead (q : P) : row p T j q =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (W q) := by
      simpa only [one_smul] using
        LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T j q (W q)
          (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j q).symm
    let Good (O : Set M) (B : ℝ) := ∀ q : P, q.val ∈ O → ‖row p T j q‖ ≤ B
    have hAxis (s : Completion.Surface disk) :
        ∃ O : Set M, IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
          ∃ B ≥ (0 : ℝ), Good O B := by
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let cover := ASDGeometry.uniformizingMap G ν C.chart
      let a := C.chart.chart.symm (Completion.surfaceMap disk s)
      have hAxisData :=
        @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
          K disk ν omega S s
      have ha : a ∈ U := hAxisData.1
      have haRead : cover a = Completion.surfaceMap disk s := hAxisData.2.2.1
      obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (C.uniformizing_open.mem_nhds ha)
      let ball := Metric.ball a (r / 2)
      let closed := Metric.closedBall a (r / 2)
      have hClosed : closed ⊆ U :=
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
      have hSub : ball ⊆ closed := Metric.ball_subset_closedBall
      have hc : IsCompact closed := isCompact_closedBall _ _
      have hOpen : IsOpen (cover '' ball) :=
        actual_uniformizing_open_image G ν hGeom.metric.1 C.chart ball Metric.isOpen_ball
          (hSub.trans hClosed)
      obtain ⟨F, hF, hFRead, _⟩ := hOrbW s
      obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn (hF.continuousOn.mono hClosed)
      obtain ⟨D, hD, hCompare⟩ :=
        same_original_raw_native_CFC_norm_le_cover_norm_on_compact S hGeom s rank closed hc
      refine ⟨cover '' ball, hOpen, ⟨a, Metric.mem_ball_self (half_pos hr), haRead⟩,
        D * max A 0, mul_nonneg hD.le (le_max_right _ _), ?_⟩
      intro q hq
      obtain ⟨z, hz, hzq⟩ := hq
      have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
        refine ⟨hClosed (hSub hz), ?_⟩
        change cover z ∉ Set.range (Completion.surfaceMap disk)
        rw [hzq]
        exact q.property
      let z' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z, hzOff⟩
      have hqRead : ASDAdjoint.coverPoint ν C.chart z' = q := Subtype.ext hzq
      rw [← hqRead, hRead]
      exact (hCompare W F hFRead z' (hSub hz)).trans
        (mul_le_mul_of_nonneg_left ((hA z (hSub hz)).trans (le_max_left _ _)) hD.le)
    have hContinuous : Continuous (fun q : P => ‖row p T j q‖) :=
      actual_original_native_smooth_jet_norm_continuous S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint ASDDomains.coefficientBasis T hT j
    have hRegular (a : P) :
        ∃ O : Set M, IsOpen O ∧ a.val ∈ O ∧ ∃ B ≥ (0 : ℝ), Good O B := by
      let L := ‖row p T j a‖ + 1
      let U := (fun q : P => ‖row p T j q‖) ⁻¹' Set.Iio L
      have hU : IsOpen U := isOpen_Iio.preimage hContinuous
      have ha : a ∈ U := by
        change ‖row p T j a‖ < ‖row p T j a‖ + 1
        exact lt_add_of_pos_right _ zero_lt_one
      refine ⟨(Subtype.val : P → M) '' U,
        G.complementOpen.isOpen.isOpenMap_subtype_val U hU, ⟨a, ha, rfl⟩,
        L, add_nonneg (norm_nonneg _) zero_le_one, ?_⟩
      intro q hq
      obtain ⟨y, hy, hyq⟩ := hq
      have h : ‖row p T j y‖ < L := hy
      rw [show y = q from Subtype.ext hyq] at h
      exact h.le
    have hLocal (x : M) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ B ≥ (0 : ℝ), Good O B := by
      by_cases hx : x ∈ Set.range (Completion.surfaceMap disk)
      · obtain ⟨s, rfl⟩ := hx
        exact hAxis s
      · exact hRegular ⟨x, hx⟩
    choose O hOpen hIn B hB hBound using hLocal
    have hCover : Q ⊆ ⋃ x : M, O x := fun x _ => mem_iUnion.mpr ⟨x, hIn x⟩
    obtain ⟨F, hF⟩ := hQ.elim_finite_subcover O hOpen hCover
    refine ⟨∑ x ∈ F, B x, Finset.sum_nonneg (fun x _ => hB x), ?_⟩
    intro q hq
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hF hq)
    obtain ⟨hxF, hxO⟩ := mem_iUnion.mp hx
    exact (hBound x q hxO).trans (Finset.single_le_sum (fun y _ => hB y) hxF)
  have hJetZero (j : ℕ) (q : P) (hq : q.val ∉ Q) : row p T j q = 0 := by
    let U : Set P := (Subtype.val : P → M) ⁻¹' Qᶜ
    have hU : IsOpen U := hQ.isClosed.isOpen_compl.preimage continuous_subtype_val
    exact actual_native_weighted_jet_zero_on_open ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      T U hU (fun z hz => hZero z hz) j q hq
  have hOrders (i : Fin (k + 1)) := hOnCompact i.val
  choose B hB hBound using hOrders
  have hSum : (0 : ℝ) ≤ ∑ i, B i := Finset.sum_nonneg (fun i _ => hB i)
  refine ⟨∑ i, B i, hSum, ?_⟩
  intro j hj q
  refine ⟨?_, hJetZero j q⟩
  by_cases hq : q.val ∈ Q
  · let i : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hBound i q hq).trans
      (Finset.single_le_sum (fun l _ => hB l) (Finset.mem_univ i))
  · rw [hJetZero j q hq, norm_zero]
    exact hSum

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactAmbientSupportBoundsTheSameNativeJets
