import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisPhysicalCellsControlTheirActualFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffsKeepTheirActualCompactFullCover
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSingularPhysicalCellsControlTheirActualFirstJet
universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2321 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let g := S.metricData.metric;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let drow := fun (β : F) (q : P) (i j k : Fin 4) =>
    CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q ![e q i,e q j,e q k];
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 => drow β q i.1 i.2.1 i.2.2) :
      EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4));
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let E := Model 4;
    ∃ (V : Set M) (c : ℝ),
      IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧ V ⊆ C.chart.target ∧ 0 < c ∧
      ∀ (β : F) (Q : Set M) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
        CovariantSobolev.SmoothTensor ℝ (tensor β) →
        (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
        IsCompact Q → Q ⊆ V → (∀ q : P, q.val ∉ Q → β q = 0) →
        MemLp (readZero β) 2 μ → MemLp (readOne β) 2 μ →
        ContDiffOn ℝ ∞ lift U →
        (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
        let formSquare := fun q : P => ∑ k : Fin 6,
          (β q ![e q (ASDGeometry.pairFirst k),e q (ASDGeometry.pairSecond k)]) ^ 2;
        let jetSquare := fun q : P => ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          (drow β q i j k) ^ 2;
        let deltaSquare := fun q : P => ∑ i : Fin 4, (-(∑ j : Fin 4, drow β q j j i)) ^ 2;
        Integrable formSquare μ ∧ Integrable jetSquare μ ∧ Integrable deltaSquare μ ∧
          (∫ q, jetSquare q ∂μ) ≤ c * ((∫ q, deltaSquare q ∂μ) + ∫ q, formSquare q ∂μ)


open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis

open private same_physical_energies_in_local_axes pairSquare orderedSquare
  integral_restrict_eq_on_support
  from KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet
open private continuous_reads_agree_on_open_source
  from KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality
open private scalar_first_tensor_zero_of_zero_germ
  from KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets
open private finiteCodifferential
  from KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential

set_option linter.style.haveILetI false in
/-- The same full-axis cell energy bounds the intrinsic scalar energy of each
physical test supported in the corresponding original singular neighborhood. -/
theorem the_same_original_scalar_singular_physical_cells_control_their_actual_first_jet :
    ExpectedWholeB2321.{u} := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ g F e tensor Dref drow readZero readOne hG s C U D φ j E
  let x₀ := C.chart.symm (Completion.surfaceMap disk s)
  have hCenter : x₀ ∈ U :=
    (@OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      K disk ν omega S s).1
  obtain ⟨_, _, _, _, hCells⟩ :=
    OriginalScalarAxisPhysicalCellsControlTheirActualFirstJet.the_original_scalar_axis_physical_cells_control_their_actual_first_jet
      S hG s
  obtain ⟨W, A, _, _, _, _, hW, hxW, _, _, _, _, hOrtho, _, _, _, _, _, _, _,
    hSelfCover, hPullJet, c, hc, hCoverEnergy⟩ := hCells x₀ hCenter
  have hCompactWindow :=
    OriginalScalarAxisCutoffsKeepTheirActualCompactFullCover.the_same_original_scalar_axis_cutoffs_keep_their_actual_compact_full_cover
      S hG.metric.1 s W hW hxW
  obtain ⟨r, _, hBall, hOpenV, hCenterV, _, hCompactPull⟩ := hCompactWindow
  let pCover := ASDGeometry.uniformizingMap G ν C
  let V := pCover '' Metric.ball x₀ r
  have hVTarget : V ⊆ C.chart.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact C.chart.map_source (hBall (Metric.ball_subset_closedBall hy)).1
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let μc := (volume : Measure E).withDensity (fun z => ENNReal.ofReal (ρ z))
  let μd := Measure.comap (fun z : D => z.val) μc
  let chartTarget : Set P := {q | q.val ∈ C.chart.target}
  let axis : Set E := {z | ASDGeometry.normalProjection z = 0}
  obtain ⟨hOff, hClose, hNull, _, _, hMeasure, _⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality
      S hG s
  have hChartMeas : MeasurableSet chartTarget := by
    apply IsOpen.measurableSet
    change IsOpen ((Subtype.val : P → M) ⁻¹' C.chart.target)
    exact C.chart.open_target.preimage continuous_subtype_val
  have hOffAxis : (D : Set E) = U \ axis := hOff
  have hDMeas : MeasurableSet (D : Set E) := by
    rw [hOffAxis]
    exact hU.measurableSet.diff
      (isClosed_eq ASDGeometry.normalProjection.continuous continuous_const).measurableSet
  have hAeDU : (D : Set E) =ᵐ[μc] U := by
    have hNoAxis : ∀ᵐ y ∂μc, y ∉ axis := compl_mem_ae_iff.mpr hNull
    filter_upwards [hNoAxis] with y hy
    change (y ∈ (D : Set E)) = (y ∈ U)
    apply propext
    rw [hOffAxis]
    exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
  refine ⟨V, c, hOpenV, hCenterV, hVTarget, hc, ?_⟩
  intro β Q lift hSmooth hSelf hQ hQV hβSupport hMemZero hMemOne hLiftSmooth hLift
    formSquare jetSquare deltaSquare
  let Qlift := U ∩ pCover ⁻¹' Q
  obtain ⟨hQL, _, hQLW, _⟩ := hCompactPull Q hQ hQV
  let void := U \ Qlift
  have hVoid : IsOpen void := hU.sdiff hQL.isClosed
  have hDenseVoid : void ⊆ closure (void ∩ (D : Set E)) := by
    intro y hy
    apply hVoid.inter_closure
    refine ⟨hy, ?_⟩
    rw [hClose]
    exact subset_closure hy.1
  have hLiftZero (y : E) (hyU : y ∈ U) (hyQ : y ∉ Qlift) : lift y = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    let ev : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ v).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
    have hCont : ContinuousOn (fun z => lift z v) void :=
      (ev.continuous.comp_continuousOn hLiftSmooth.continuousOn).mono (fun _ hz => hz.1)
    have hEq : EqOn (fun z => lift z v) (fun _ => 0) (void ∩ (D : Set E)) := by
      intro z hz
      let dz : D := ⟨z, hz.2⟩
      have hOut : (φ dz).val ∉ Q := fun h => hz.1.2 ⟨hz.1.1, h⟩
      change lift dz.val v = 0
      rw [hLift dz, hβSupport (φ dz) hOut]
      rfl
    exact continuous_reads_agree_on_open_source hVoid hDenseVoid hCont continuousOn_const hEq
      ⟨hyU, hyQ⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hEnergy⟩ :=
    hCoverEnergy lift Qlift hLiftSmooth hQL hQLW hLiftZero (hSelfCover β lift hLiftSmooth hLift hSelf)
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let f (i : Fin 4) (x : E) := A x (b i)
  let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  let Γ₀ := originalCoverChristoffelLinear gc
  let row (x u v w : E) :=
    fderiv ℝ (fun y => lift y ![v,w]) x u -
      lift x ![Γ₀ x u v,w] - lift x ![v,Γ₀ x u w]
  let coverForm (x : E) := if x ∈ U then
    ∑ k : Fin 6, (lift x ![f (ASDGeometry.pairFirst k) x,f (ASDGeometry.pairSecond k) x])^2 else 0
  let coverJet (x : E) := if x ∈ U then
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (row x (f i x) (f j x) (f k x))^2 else 0
  let coverDelta (x : E) := if x ∈ U then
    ∑ i : Fin 4, (-(∑ j : Fin 4, row x (f j x) (f j x) (f i x)))^2 else 0
  let J (q : P) := FirstCovariantTensor.firstTensor ℝ g Dref (tensor β) hSmooth q
  have hJValue (q : P) (v : Fin 3 → TangentSpace (𝓡 4) q) :
      J q v = CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q v :=
    congrFun (FirstCovariantTensor.firstTensor_full_value ℝ g Dref (tensor β) hSmooth q) v
  have hJPhys (q : P) (i j k : Fin 4) : J q ![e q i,e q j,e q k] = drow β q i j k :=
    hJValue q _
  have hJZero (q : P) (hq : q.val ∉ Q) : J q = 0 := by
    apply scalar_first_tensor_zero_of_zero_germ g (tensor β) hSmooth q
    have hN : ∀ᶠ x : P in 𝓝 q, x.val ∉ Q :=
      ((hQ.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hq)
    filter_upwards [hN] with x hx
    change (β x).toContinuousMultilinearMap = 0
    rw [hβSupport x hx]
    rfl
  have hPhysVoid (q : P) (hq : q.val ∉ Q) :
      formSquare q = 0 ∧ jetSquare q = 0 ∧ deltaSquare q = 0 := by
    have hRowZero (i j k : Fin 4) : drow β q i j k = 0 := by
      rw [← hJPhys, hJZero q hq, zero_apply]
    simp [formSquare, jetSquare, deltaSquare, hβSupport q hq, hRowZero]
  let dir (z : D) (i : Fin 4) := j z (f i z.val)
  have hRead (z : D) (i k : Fin 4) :
      lift z.val ![f i z.val, f k z.val] = β (φ z) ![dir z i, dir z k] := by
    rw [hLift z]
    apply congrArg (β (φ z))
    funext a
    fin_cases a <;> rfl
  have hJetRead (z : D) (a b k : Fin 4) :
      row z.val (f a z.val) (f b z.val) (f k z.val) =
        J (φ z) ![dir z a,dir z b,dir z k] := by
    rw [hJValue]
    exact (hPullJet β lift hSmooth hLiftSmooth hLift z (f a z.val) (f b z.val) (f k z.val)).symm
  have hRowsMatch (z : D) :
      formSquare (φ z) = coverForm z.val ∧ jetSquare (φ z) = coverJet z.val ∧
        deltaSquare (φ z) = coverDelta z.val := by
    have hzU : z.val ∈ U := z.property.1
    simp only [coverForm, coverJet, coverDelta, ite_eq_left hzU, hRead, hJetRead]
    by_cases hzW : z.val ∈ W
    · have hDir (i k : Fin 4) : g.tensor (φ z) (dir z i) (dir z k) = if i = k then 1 else 0 := by
        exact (actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z
          (f i z.val) (f k z.val)).trans (hOrtho z.val (subset_closure hzW) i k)
      simp only [formSquare, jetSquare, deltaSquare, ← hJPhys]
      exact same_physical_energies_in_local_axes g (φ z) (dir z) hDir (β (φ z)) (J (φ z))
    · have hOutside : (φ z).val ∉ Q := fun h => hzW (hQLW ⟨hzU, h⟩)
      obtain ⟨h0, h1, h2⟩ := hPhysVoid (φ z) hOutside
      simp [h0, h1, h2, hβSupport (φ z) hOutside, hJZero (φ z) hOutside]
  let readDelta : P → E := finiteCodifferential ∘ readOne β
  have hMemDelta : MemLp readDelta 2 μ := finiteCodifferential.comp_memLp' hMemOne
  have hFormNorm (q : P) : formSquare q = ‖readZero β q‖^2 :=
    (EuclideanSpace.real_norm_sq_eq (readZero β q)).symm
  have hJetNorm (q : P) : jetSquare q = ‖readOne β q‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_prod_type]
    rfl
  have hDeltaNorm (q : P) : deltaSquare q = ‖readDelta q‖^2 :=
    (EuclideanSpace.real_norm_sq_eq (readDelta q)).symm
  have hFormInt : Integrable formSquare μ := by
    rw [funext hFormNorm]
    exact hMemZero.integrable_norm_pow (p := 2) (by decide)
  have hJetInt : Integrable jetSquare μ := by
    rw [funext hJetNorm]
    exact hMemOne.integrable_norm_pow (p := 2) (by decide)
  have hDeltaInt : Integrable deltaSquare μ := by
    rw [funext hDeltaNorm]
    exact hMemDelta.integrable_norm_pow (p := 2) (by decide)
  have hTransfer (u : E → ℝ) (v : P → ℝ) (hv : Integrable v μ)
      (hVoidU : ∀ y ∉ U, u y = 0) (hVoidTarget : ∀ q ∉ chartTarget, v q = 0)
      (hMatch : ∀ z : D, v (φ z) = u z.val) :
      (∫ q, v q ∂μ) = ∫ y, u y ∂μc := by
    have hvMap : AEStronglyMeasurable v (Measure.map φ μd) := by
      rw [hMeasure.map_eq]
      exact (hv.mono_measure Measure.restrict_le_self).aestronglyMeasurable
    calc
      _ = ∫ q, v q ∂μ.restrict chartTarget :=
        (integral_restrict_eq_on_support μ hChartMeas v hVoidTarget).symm
      _ = ∫ q, v q ∂Measure.map φ μd := by rw [hMeasure.map_eq]
      _ = ∫ z, v (φ z) ∂μd := integral_map hMeasure.measurable.aemeasurable hvMap
      _ = ∫ z : D, u z.val ∂μd := integral_congr_ae (Filter.Eventually.of_forall hMatch)
      _ = ∫ y in (D : Set E), u y ∂μc := by
        rw [← map_comap_subtype_coe hDMeas μc]
        exact ((MeasurableEmbedding.subtype_coe hDMeas).integral_map u).symm
      _ = ∫ y in U, u y ∂μc := by rw [Measure.restrict_congr_set hAeDU]
      _ = _ := integral_restrict_eq_on_support μc hU.measurableSet u hVoidU
  have hOutsideTarget (q : P) (hq : q ∉ chartTarget) : q.val ∉ Q :=
    fun h => hq (hVTarget (hQV h))
  have hFormTransfer := hTransfer coverForm formSquare hFormInt
    (fun y hy => ite_eq_right hy) (fun q hq => (hPhysVoid q (hOutsideTarget q hq)).1)
    (fun z => (hRowsMatch z).1)
  have hJetTransfer := hTransfer coverJet jetSquare hJetInt
    (fun y hy => ite_eq_right hy) (fun q hq => (hPhysVoid q (hOutsideTarget q hq)).2.1)
    (fun z => (hRowsMatch z).2.1)
  have hDeltaTransfer := hTransfer coverDelta deltaSquare hDeltaInt
    (fun y hy => ite_eq_right hy) (fun q hq => (hPhysVoid q (hOutsideTarget q hq)).2.2)
    (fun z => (hRowsMatch z).2.2)
  refine ⟨hFormInt, hJetInt, hDeltaInt, ?_⟩
  rw [hJetTransfer, hDeltaTransfer, hFormTransfer]
  exact hEnergy

end KnotHolonomy.ProofExecution20261113.OriginalScalarSingularPhysicalCellsControlTheirActualFirstJet
