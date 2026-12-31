import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1497:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c692a9cda659_B1497_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open scoped InnerProductSpace

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body :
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let coeff := ASDDomains.coefficientBasis;
  S.GeometryConditions →
  ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p),
    CovariantSobolev.SmoothTensor ad T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas p T →
    ∀ (a : ℝ) (j : ℕ), ∃ D > (0 : ℝ),
      ∀ q : P, q.val ∈ originalCompletionCompactBody disk a →
        ‖CovariantSobolev.weightedJet ad g Dref.val coeff (fun _ => 1) T j q‖ ≤ D ∧
        ∀ v : Fin (CovariantSobolev.tensorRank p j) → TangentSpace (𝓡 4) q,
          (∀ i, g.tensor q (v i) (v i) ≤ 1) →
          ‖CovariantSobolev.jetAt ad g Dref.val T j q v‖ ≤ D := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E g Dref ad coeff hGeom p T hTs hTo a j
  let J := S.adjoint
  let Aref := S.reference.val.val
  let k := CovariantSobolev.tensorRank p j
  let U : ASDAdjoint.CovariantTensor E k :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hTs j
  have hUs : CovariantSobolev.SmoothTensor ad U :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hTs j
  have hUo : ASDAdjoint.OrbifoldSmoothTensor E S.atlas k U :=
    (OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets.the_original_higher_covariant_tensor_is_orbifold_smooth_and_its_nested_jets_are_the_same_original_slots
      S hGeom p T hTs hTo j).1
  run_tac liftM (recordBoundary "SAME_GENUINE_ORBIFOLD_JET")
  obtain ⟨t,Ks,V,hSets,hCover⟩ :=
    same_original_raw_compact_axis_has_finite_compact_source_cover S hGeom a
  have hLocal (s : Completion.Surface disk) : ∃ D > (0 : ℝ),
      ∀ q : P, q.val ∈ V s → ∀ v : Fin k → TangentSpace (𝓡 4) q,
        (∀ i, g.tensor q (v i) (v i) ≤ 1) → ‖U q v‖ ≤ D := by
    let C := (S.atlas.charts s).chart
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C
    obtain ⟨F,hF,hRead,hDeck⟩ := hUo s
    obtain ⟨gc,hMetric⟩ := same_original_raw_atlas_has_smooth_cover_metric S hGeom s
    obtain ⟨A,hA,hCoord⟩ :=
      original_full_axis_metric_unit_coordinates_bounded_on_compact gc (Ks s) (hSets s).1
    have hKU : Ks s ⊆ ASDGeometry.uniformizingSource G ν C := (hSets s).2.1
    have hFC : ContinuousOn F (Ks s) := hF.continuousOn.mono hKU
    have hNorm := ContinuousOn.norm (f := F) hFC
    obtain ⟨M,hM⟩ := (hSets s).1.bddAbove_image hNorm
    let B := max M 0 + 1
    have hB : 0 < B := by dsimp [B]; linarith [le_max_right M 0]
    refine ⟨B * A ^ k, mul_pos hB (pow_pos hA k), ?_⟩
    intro q hq
    obtain ⟨z,hz,hzq⟩ := (hSets s).2.2.2 q.val hq
    have hzOff : z ∈ Off := ⟨hKU hz, by rw [hzq]; exact q.property⟩
    let zz : Off := ⟨z,hzOff⟩
    let q' := ASDAdjoint.coverPoint ν C zz
    have hPoint : q' = q := Subtype.ext hzq
    have hAt : ∀ v : Fin k → TangentSpace (𝓡 4) q',
        (∀ i, g.tensor q' (v i) (v i) ≤ 1) → ‖U q' v‖ ≤ B * A ^ k := by
      intro v hv
      have ht := same_original_normal_cover_tangent_equiv G ν S.metricData hGeom.metric s
      rw [← hGeom.atlasReduction.1 s] at ht
      obtain ⟨e,he⟩ := ht zz
      let w : Fin k → Model 4 := fun i => e.symm (v i)
      have hw (i : Fin k) : ASDAdjoint.coverTangent ν C zz (w i) = v i := by
        rw [← he]
        exact e.apply_symm_apply _
      have hwn (i : Fin k) : ‖w i‖ ≤ A := by
        apply hCoord z hz (w i)
        rw [← hMetric zz (w i) (w i), hw i]
        exact hv i
      have hnorm := congrArg (fun x => ‖x‖) (hRead zz w)
      rw [(S.atlas.charts s).fiberIsometry zz |>.norm_map] at hnorm
      have hTuple : (fun i => ASDAdjoint.coverTangent ν C zz (w i)) = v := funext hw
      have hNormValue : ‖F z w‖ = ‖U q' v‖ :=
        hnorm.trans (congrArg (fun xs : Fin k → TangentSpace (𝓡 4) q' => ‖U q' xs‖) hTuple)
      have hFB : ‖F z‖ ≤ B := (hM ⟨z,hz,rfl⟩).trans
        ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
      calc
        ‖U q' v‖ = ‖F z w‖ := hNormValue.symm
        _ ≤ ‖F z‖ * (∏ i : Fin k, ‖w i‖) := (F z).le_opNorm w
        _ ≤ B * A ^ k := by
          apply mul_le_mul hFB _ (Finset.prod_nonneg (fun i _ => norm_nonneg (w i))) hB.le
          calc
            (∏ i : Fin k, ‖w i‖) ≤ ∏ _i : Fin k, A :=
              Finset.prod_le_prod₀ (fun i _ => norm_nonneg (w i)) (fun i _ => hwn i)
            _ = A ^ k := by simp
    rw [hPoint] at hAt
    exact hAt
  choose bound hBound using hLocal
  run_tac liftM (recordBoundary "METRIC_UNIT_BOUND_ON_EACH_REAL_COMPACT_COVER_SOURCE")
  let βs := Fin k → Fin 4
  let H : P → ℝ := fun q =>
    ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q coeff (U q)‖
  let ev (q : P) (β : βs) : ℝ := ‖U q (fun i => CovariantSobolev.metricFrame g q (β i))‖
  have hSq (q : P) : H q ^ 2 = ∑ β : βs, ev q β ^ 2 := by
    have h := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E)
      ad g q coeff (CFCMetricReadout.originalMetricONB g q) (U q)
    simpa only [H, ev, CFCMetricReadout.originalMetricONB_full_value,
      PhysicalTangent.physicalTensor_apply, PhysicalTangent.toNative_symm_apply] using h
  let d : ℝ := Fintype.card βs
  have hd : 0 ≤ d := by positivity
  have hEval (q : P) (v : Fin k → TangentSpace (𝓡 4) q)
      (hv : ∀ i, g.tensor q (v i) (v i) ≤ 1) : ‖U q v‖ ≤ d * H q := by
    let b := CFCMetricReadout.originalMetricONB g q
    let ξ := fun i => (PhysicalTangent.toNative g q).symm (v i)
    let c := fun i l => inner ℝ (b l) (ξ i)
    have hξ (i : Fin k) : ‖ξ i‖ ≤ 1 := by
      have hs : ‖ξ i‖ ^ 2 ≤ 1 := by rw [PhysicalTangent.norm_sq_eq_g]; exact hv i
      nlinarith [norm_nonneg (ξ i)]
    have hc (i : Fin k) (l : Fin 4) : ‖c i l‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans (by rw [b.norm_eq_one, one_mul]; exact hξ i)
    have hb (l : Fin 4) :
        PhysicalTangent.toNative g q (b l) = CovariantSobolev.metricFrame g q l := by
      change PhysicalTangent.toNative g q (CFCMetricReadout.originalMetricONB g q l) = _
      rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) l]
      exact LinearEquiv.apply_symm_apply _ _
    have he : v = fun i => ∑ l : Fin 4, c i l • CovariantSobolev.metricFrame g q l := by
      funext i
      have hh := congrArg (PhysicalTangent.toNative g q) (b.sum_repr' (ξ i))
      have hξv : PhysicalTangent.toNative g q (ξ i) = v i := LinearEquiv.apply_symm_apply _ _
      simpa only [map_sum, map_smul, hb, hξv, c] using hh.symm
    have hEntry (β : βs) : ev q β ≤ H q := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hSq q]
      exact Finset.single_le_sum (fun β _ => sq_nonneg (ev q β)) (Finset.mem_univ β)
    calc
      ‖U q v‖ ≤ ∑ β : βs, ev q β := by
        rw [he, ContinuousMultilinearMap.map_sum]
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro β _
        rw [ContinuousMultilinearMap.map_smul_univ, norm_smul]
        have hprod : ‖∏ i : Fin k, c i (β i)‖ ≤ 1 := by
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hc i (β i))
        exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans_eq (one_mul _)
      _ ≤ ∑ _β : βs, H q := Finset.sum_le_sum (fun β _ => hEntry β)
      _ = d * H q := by simp [d]
  have hHBound (q : P) (D : ℝ) (hD : 0 ≤ D)
      (hVal : ∀ v : Fin k → TangentSpace (𝓡 4) q,
        (∀ i, g.tensor q (v i) (v i) ≤ 1) → ‖U q v‖ ≤ D) : H q ≤ (d+1)*D := by
    have hEntry (β : βs) : ev q β ≤ D :=
      hVal _ (fun i => (original_preferred_metric_frame_has_native_unit_length g q (β i)).le)
    have hle : H q ^ 2 ≤ d * D ^ 2 := by
      rw [hSq q]
      calc
        (∑ β : βs, ev q β ^ 2) ≤ ∑ _β : βs, D ^ 2 :=
          Finset.sum_le_sum (fun β _ => pow_le_pow_left₀ (norm_nonneg _) (hEntry β) 2)
        _ = d * D ^ 2 := by simp [d]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      H q ^ 2 ≤ d * D ^ 2 := hle
      _ ≤ (d+1)^2 * D^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) (sq_nonneg _)
      _ = ((d+1)*D)^2 := by ring
  run_tac liftM (recordBoundary "ACTUAL_CFC_FRAME_FINITE_NORM_COMPARISONS")
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro q₀
    let e := extChartAt (𝓡 4) q₀
    let τ := trivializationAt ad (ASDAdjoint.Fiber E) q₀
    let O : Set P := e.source ∩ τ.baseSet
    have hO : IsOpen O := (isOpen_extChartAt_source q₀).inter τ.open_baseSet
    have hq₀ : q₀ ∈ O := ⟨mem_extChartAt_source q₀, mem_baseSet_trivializationAt _ _ _⟩
    let bF := InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis coeff) coeff
    let F := AdjointTensorChartReadout.localReadout E J g q₀ bF U
    have hMap : MapsTo e O (AdjointTensorChartReadout.chartDomain E J q₀) := by
      intro q hq
      rw [AdjointTensorChartReadout.chartDomain_full_value]
      exact ⟨e.map_source hq.1, by change e.symm (e q) ∈ τ.baseSet; rw [e.left_inv hq.1]; exact hq.2⟩
    have hc : ContinuousOn (fun q : P => ‖F (e q)‖) O :=
      (AdjointTensorChartReadout.localReadout_smooth E J g q₀ bF U hUs).continuousOn.norm.comp
        ((continuousOn_extChartAt (I := 𝓡 4) q₀).mono inter_subset_left) hMap
    have hOn : ContinuousOn H O := hc.congr (fun q hq => by
      have hn := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g q₀ bF coeff U (e q) (hMap hq)
      change ‖F (e q)‖ = H (e.symm (e q)) at hn
      exact (hn.trans (congrArg H (e.left_inv hq.1))).symm)
    exact hOn.continuousAt (hO.mem_nhds hq₀)
  let N := ⋃ s ∈ t, V s
  have hN : IsOpen N := isOpen_iUnion (fun s => isOpen_iUnion (fun _ => (hSets s).2.2.1))
  have hAxis (x : Completion.Surface disk)
      (hx : Completion.surfaceMap disk x ∈ originalCompletionCompactBody disk a) :
      Completion.surfaceMap disk x ∈ N := by
    obtain ⟨s,hst,hs⟩ := hCover x hx
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hst,hs⟩⟩
  let R : Set P := Subtype.val ⁻¹' (originalCompletionCompactBody disk a \ N)
  have hR : IsCompact R := original_body_away_from_axis_neighborhood_isCompact_in_complement G a N hN hAxis
  obtain ⟨B₀,hB₀⟩ := hR.bddAbove_image hH.continuousOn
  let B := max B₀ 0 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right B₀ 0]
  have hReg (q : P) (hq : q ∈ R) : H q ≤ B :=
    (hB₀ ⟨q,hq,rfl⟩).trans ((le_max_left B₀ 0).trans (le_add_of_nonneg_right zero_le_one))
  run_tac liftM (recordBoundary "ACTUAL_REGULAR_REMAINDER_COMPACT_NORM_BOUND")
  let A := ∑ s ∈ t, bound s
  have hA : 0 ≤ A := Finset.sum_nonneg (fun s _ => (hBound s).1.le)
  let C := (d+1)*B + A
  have hC : 0 < C := add_pos_of_pos_of_nonneg (mul_pos (by positivity) hB) hA
  have hBody (q : P) (hq : q.val ∈ originalCompletionCompactBody disk a)
      (v : Fin k → TangentSpace (𝓡 4) q) (hv : ∀ i, g.tensor q (v i) (v i) ≤ 1) :
      ‖U q v‖ ≤ C := by
    by_cases hqN : q.val ∈ N
    · obtain ⟨s,hs⟩ := mem_iUnion.mp hqN
      obtain ⟨hst,hqs⟩ := mem_iUnion.mp hs
      have hle : bound s ≤ A := Finset.single_le_sum (fun s _ => (hBound s).1.le) hst
      exact ((hBound s).2 q hqs v hv).trans (hle.trans (le_add_of_nonneg_left (by positivity)))
    · exact (hEval q v hv).trans ((mul_le_mul_of_nonneg_left (hReg q ⟨hq,hqN⟩) hd).trans
        ((mul_le_mul_of_nonneg_right (by linarith) hB.le).trans (le_add_of_nonneg_right hA)))
  refine ⟨(d+1)*C, mul_pos (by positivity) hC, ?_⟩
  intro q hq
  have hRead := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
    E J g Aref Dref T hTs j) q
  constructor
  · rw [← hRead]
    exact hHBound q C hC.le (hBody q hq)
  · intro v hv
    rw [← congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hTs j q) v]
    exact (hBody q hq v hv).trans (le_mul_of_one_le_left hC.le (by linarith))

run_cmd recordBoundary "ORIGINAL_WEIGHTED_READOUT_AND_METRIC_UNIT_JETS_BOUNDED_ON_THE_SAME_BODY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
