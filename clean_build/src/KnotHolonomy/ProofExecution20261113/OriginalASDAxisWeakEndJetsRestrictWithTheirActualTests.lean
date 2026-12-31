import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeGivesItsActualAxisNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPatchErrorsConvergeToTheActualWeakJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDAxisWeakEndJetsRestrictWithTheirActualTests
universe u


open private frameEnd frameEnd_value frameEnd_continuous cover_frame_inverse_continuous
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp

section Measure
variable {Coord : Type*} [MeasurableSpace Coord]

private theorem restrict_agreeing_density {μ : Measure Coord} {B C : Set Coord}
    {raw density : Coord → ℝ} (hC : MeasurableSet C) (hCB : C ⊆ B)
    (hDensity : ∀ z ∈ C, density z = raw z) :
    (μ.restrict C).withDensity (fun z => ENNReal.ofReal (density z)) =
      ((μ.restrict B).withDensity (fun z => ENNReal.ofReal (raw z))).restrict C := by
  rw [restrict_withDensity hC, Measure.restrict_restrict_of_subset hCB]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hC (μ := μ)] with z hz
  rw [hDensity z hz]

private theorem ae_of_agreeing_positive_density {μ : Measure Coord} {C : Set Coord}
    {density : Coord → ℝ} {p : Coord → Prop}
    (hC : MeasurableSet C) (hMeas : Measurable density)
    (hPos : ∀ z ∈ C, 0 < density z)
    (hp : ∀ᵐ z ∂(μ.restrict C).withDensity (fun z => ENNReal.ofReal (density z)), p z) :
    ∀ᵐ z ∂μ.restrict C, p z := by
  have h := (ae_withDensity_iff hMeas.ennreal_ofReal).mp hp
  filter_upwards [h, ae_restrict_mem hC (μ := μ)] with z hz hmem
  exact hz (ne_of_gt (ENNReal.ofReal_pos.mpr (hPos z hmem)))

end Measure

section Tests
variable {Coord X A : Type*}
  [NormedAddCommGroup Coord] [NormedSpace ℝ Coord]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

private def testWeight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (density : Coord → ℝ) (e : Coord) (v : Coord → F) (z : Coord) : F :=
  fderiv ℝ v z e + (fderiv ℝ density z e / density z) • v z

omit [NormedSpace ℝ Coord] in
private theorem encoded_test_support (enc : X ≃ₗᵢ[ℝ] A) (v : Coord → X) :
    tsupport (fun z => enc (v z)) ⊆ tsupport v := by
  apply closure_mono
  intro z hz
  show v z ≠ 0
  intro h
  exact hz (by change enc (v z) = 0
               rw [h, map_zero])

private theorem encoded_test_weight {enc : X ≃ₗᵢ[ℝ] A} {v : Coord → X}
    (hv : ContDiff ℝ ∞ v) (density : Coord → ℝ) (e z : Coord) :
    testWeight density e (fun y => enc (v y)) z = enc (testWeight density e v z) := by
  let L := enc.toContinuousLinearEquiv.toContinuousLinearMap
  have hvz := (hv.differentiable (by simp) z).hasFDerivAt
  have hD : fderiv ℝ (fun y => enc (v y)) z = L.comp (fderiv ℝ v z) :=
    (L.hasFDerivAt.comp z hvz).fderiv
  unfold testWeight
  rw [hD, map_add, map_smul]
  rfl

private theorem weight_eq_of_density_eqOn {density raw : Coord → ℝ}
    {O : Set Coord} (hO : IsOpen O) (hEq : EqOn density raw O)
    {z : Coord} (hz : z ∈ O) (e : Coord) (v : Coord → X) :
    testWeight raw e v z = testWeight density e v z := by
  have hGerm : raw =ᶠ[𝓝 z] density := by
    filter_upwards [hO.mem_nhds hz] with y hy
    exact (hEq hy).symm
  unfold testWeight
  rw [hGerm.fderiv_eq, hEq hz]

omit [NormedSpace ℝ Coord] [InnerProductSpace ℝ X] in
private theorem test_eq_zero_off {v : Coord → X} {B : Set Coord}
    (hSupport : tsupport v ⊆ B) {z : Coord} (hz : z ∉ B) : v z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz (hSupport h))

private theorem testWeight_eq_zero_off {v : Coord → X} {B : Set Coord}
    (hSupport : tsupport v ⊆ B) (density : Coord → ℝ) (e : Coord)
    {z : Coord} (hz : z ∉ B) : testWeight density e v z = 0 := by
  have hD : (fun y => fderiv ℝ v y e) z = 0 :=
    test_eq_zero_off ((tsupport_fderiv_apply_subset ℝ e).trans hSupport) hz
  simp only [testWeight, hD, test_eq_zero_off hSupport hz, smul_zero, add_zero]

private theorem inner_decode_left (enc : X ≃ₗᵢ[ℝ] A) (a : A) (x : X) :
    inner ℝ a (enc x) = inner ℝ (enc.symm a) x := by
  simpa only [enc.apply_symm_apply] using enc.inner_map_map (enc.symm a) x

omit [NormedAddCommGroup Coord] [NormedSpace ℝ Coord] in
private theorem restrict_test_pairing [MeasurableSpace Coord] {large small : Measure Coord} {B : Set Coord}
    (hSmall : small = large.restrict B) (f v : Coord → X)
    (hZero : ∀ z ∉ B, v z = 0) :
    (∫ z, inner ℝ (f z) (v z) ∂large) = ∫ z, inner ℝ (f z) (v z) ∂small := by
  rw [hSmall]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [hZero z hz, inner_zero_right])

end Tests


theorem the_same_actual_axis_weak_slots_restrict_with_the_original_tests_and_zero_read :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let W := fun k : ℕ => Fin k → Fin 4;
  let w₀ : W 0 := fun i => Fin.elim0 i;
  let δ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let m := S.order;
  let g := S.metricData.metric;
  let μ := S.measure;
  let a := S.reference.val.val;
  let DE := S.nativeEnd;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := Y);
  let Test := fun (O : Set Z) (v : Z → X) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _;
    let c := C.chart.chart.symm (Completion.surfaceMap disk s);
    let Ω := (fun z : Z => c + z) ⁻¹' U;
    let Ω₀ := (fun z : Z => c + z) ⁻¹' U₀;
    let Axis := {z : Z | ASDGeometry.normalProjection z = 0};
    let rawρ := fun z : Z => OriginalASDDataToCoulombQuotient.originalConeVolumeDensity
      ν (S.metricData.surfaceMetrics s) (c + z);
    let readF := fun (z : U₀) (t : Y (ASDAdjoint.coverPoint ν C.chart z)) =>
      let q := ASDAdjoint.coverPoint ν C.chart z;
      let F := C.unitaryFrame z;
      ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) t).comp
          F.symm.toContinuousLinearEquiv.toContinuousLinearMap));
    ∀ (R r₀ r : ℝ), 0 < r → r < r₀ → r₀ < R → Metric.closedBall c R ⊆ U →
    let B := Metric.ball (0 : Z) R;
    let Q := Metric.closedBall (0 : Z) r₀;
    let B' := Metric.ball (0 : Z) r;
    let large := ((volume : Measure Z).restrict B).withDensity (fun z => ENNReal.ofReal (rawρ z));
    ∀ ρ : Z → ℝ, Measurable ρ → ContDiffOn ℝ ∞ ρ Ω →
      (∀ z ∈ Ω, 0 < ρ z ∧ ρ z = rawρ z) →
    let small := ((volume : Measure Z).restrict B').withDensity (fun z => ENNReal.ofReal (ρ z));
    ∀ (enc : X ≃ₗᵢ[ℝ] A) (gc : SmoothMetric (n := 4) Z)
      (D : Z → Z →L[ℝ] X →L[ℝ] X),
    let E₁ := fun (i : Fin 4) (z : Z) => D (c+z) (δ i);
    let Γ := fun (z : Z) (i j l : Fin 4) =>
      (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc
        (c+z) (δ i) (δ j)).ofLp l;
    let corr := fun (k : ℕ) (i : Fin 4) (w : W k) (f : W k → X) (z : Z) =>
      E₁ i z (f w) - ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • f (Function.update w l j);
    ∀ (u : ASDWeightedGauge.ContinuousGauge E) (jets : ASDWeightedGauge.PositiveJetSpace μ m)
      (T₀ : ASDWeightedGauge.WeakJets E m),
      ASDWeightedGauge.WeakJetRealization E H g μ a DE m u jets T₀ →
    let rankEq : ∀ k : ℕ, CovariantSobolev.tensorRank 0 k = k := fun k =>
      Nat.rec (motive := fun n => CovariantSobolev.tensorRank 0 n = n)
        rfl (fun n ih => congrArg Nat.succ ih) k;
    let T : ∀ k : ℕ, Tensor k := fun k => if hk : k ≤ m then
      cast (congrArg Tensor (rankEq k)) (T₀ ⟨k, Nat.lt_succ_of_le hk⟩)
      else 0;
    let read := fun (k : ℕ) (w : W k) (x : Z) =>
      if hx : c+x ∈ U₀ then
        let z : U₀ := ⟨c+x,hx⟩;
        let q := ASDAdjoint.coverPoint ν C.chart z;
        readF z (T k q (fun l => ASDAdjoint.coverTangent ν C.chart z (δ (w l))))
      else 0;
    let native := fun x : Z => if hx : c+x ∈ U₀ then
      let z : U₀ := ⟨c+x,hx⟩;
      let q := ASDAdjoint.coverPoint ν C.chart z;
      readF z (show Y q from (u.map q).toContinuousLinearMap)
      else 0;
    ∀ (J : ∀ k : ℕ, W k → Lp A 2 large) (u₀ : Z → A),
      (∀ k w, (fun z : Z => J k w z) =ᵐ[large] fun z => enc (read k w z)) →
      Continuous u₀ → ((fun z : Z => u₀ z) =ᵐ[large.restrict Q] fun z => J 0 w₀ z) →
      (∀ k, k < m → ∀ (i : Fin 4) (w : W k) (v : Z → A),
        ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B \ Axis →
        let δρ := fun z => fderiv ℝ v z (δ i) + (fderiv ℝ rawρ z (δ i) / rawρ z) • v z;
        (∫ z : Z, inner ℝ (J (k+1) (Fin.cons i w) z) (v z) ∂large) =
          -(∫ z : Z, inner ℝ (J k w z) (δρ z) ∂large) +
          (∫ z : Z, inner ℝ (enc (corr k i w (fun j => enc.symm (J k j z)) z)) (v z) ∂large)) →
      small = large.restrict B' ∧ ContinuousOn native Ω₀ ∧
      (∀ z ∈ Ω₀ ∩ Metric.ball (0 : Z) r₀, enc.symm (u₀ z) = native z) ∧
      ∃ VJ : ∀ k : ℕ, W k → Lp X 2 small,
        (∀ k w, MemLp (read k w) 2 small ∧
          ((fun z : Z => VJ k w z) =ᵐ[small] read k w) ∧
          ((fun z : Z => VJ k w z) =ᵐ[small] fun z => enc.symm (J k w z))) ∧
        ((fun z : Z => VJ 0 w₀ z) =ᵐ[small] native) ∧
        ∀ k, k < m → ∀ (i : Fin 4) (w : W k) (v : Z → X),
          Test (B' \ Axis) v →
          let δρ := fun z => fderiv ℝ v z (δ i) + (fderiv ℝ ρ z (δ i) / ρ z) • v z;
          (∫ z : Z, inner ℝ (VJ (k+1) (Fin.cons i w) z) (v z) ∂small) =
            -(∫ z : Z, inner ℝ (VJ k w z) (δρ z) ∂small) +
            (∫ z : Z, inner ℝ (corr k i w (fun j => VJ k j z) z) (v z) ∂small) := by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ : MeasurableSpace M := borel M
  intro Z A W w₀ δ op ofOp m g μ a DE Tensor Test hGeom s C U U₀
  let _ : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _
  intro c Ω Ω₀ Axis rawρ readF R r₀ r hr hrr₀ hr₀R hCover B Q B' large ρ hρMeas hρSmooth
    hρAgreement small enc gc D E₁ Γ corr u jets T₀ hReal rankEq T read native J u₀ hJ hu₀Cont hu₀AE hWeak

  have hShift : Continuous (fun z : Z => c + z) := continuous_const.add continuous_id
  have hΩ : IsOpen Ω := C.uniformizing_open.preimage hShift
  have hΩ₀ : IsOpen Ω₀ := C.offAxis_open.preimage hShift
  have hBΩ : B ⊆ Ω := by
    intro z hz
    have hzR : dist z 0 < R := hz
    apply hCover
    change dist (c + z) c ≤ R
    exact le_of_lt (by
      simpa only [dist_eq_norm (c + z) c, add_sub_cancel_left, dist_zero_right] using hzR)
  have hB'B : B' ⊆ B := Metric.ball_subset_ball (hrr₀.trans hr₀R).le
  have hB'Ω := hB'B.trans hBΩ
  have hSmall : small = large.restrict B' :=
    restrict_agreeing_density Metric.isOpen_ball.measurableSet hB'B
      (fun z hz => (hρAgreement z (hB'Ω hz)).2)

  have hT₀ : T₀ 0 = ASDWeightedGauge.gaugeTensor E u := hReal.1
  have hTzero : T 0 = ASDWeightedGauge.gaugeTensor E u := by
    dsimp only [T]
    rw [dite_eq_left (Nat.zero_le m)]
    change T₀ 0 = _
    exact hT₀
  have hReadzero : read 0 w₀ = native := by
    funext z
    by_cases hz : c + z ∈ U₀
    · simp only [read, native, dite_eq_left hz, hTzero]
      rfl
    · simp only [read, native, dite_eq_right hz]

  let cover := ASDAdjoint.coverPoint ν C.chart
  have hFrameInv (v : V) :
      Continuous (fun z : U₀ =>
        (⟨cover z, (C.unitaryFrame z).symm v⟩ : ASDWeightedGauge.OriginalTotal E)) :=
    cover_frame_inverse_continuous E C v
  have hNative : ContinuousOn native Ω₀ := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let shift (z : Ω₀) : U₀ := ⟨c + z.val, z.property⟩
    have hSubShift : Continuous shift := (hShift.comp continuous_subtype_val).subtype_mk _
    have hC := frameEnd_continuous E cover C.unitaryFrame
      (fun z => (show Y (cover z) from (u.map (cover z)).toContinuousLinearMap))
      hFrameInv (fun v => u.continuous.comp (hFrameInv v))
    apply (hC.comp hSubShift).congr
    intro z
    have hz : c + z.val ∈ U₀ := z.property
    change frameEnd (C.unitaryFrame (shift z))
      (show Y (cover (shift z)) from (u.map (cover (shift z))).toContinuousLinearMap) =
        native z.val
    rw [frameEnd_value]
    simp only [native, dite_eq_left hz]
    rfl

  let O := Ω₀ ∩ Metric.ball (0 : Z) r₀
  have hO : IsOpen O := hΩ₀.inter Metric.isOpen_ball
  have hOB : O ⊆ B := inter_subset_right.trans (Metric.ball_subset_ball hr₀R.le)
  have hOQ : O ⊆ Q := inter_subset_right.trans Metric.ball_subset_closedBall
  have hOΩ := hOB.trans hBΩ
  have hLargeO : ((volume : Measure Z).restrict O).withDensity
      (fun z => ENNReal.ofReal (ρ z)) = large.restrict O :=
    restrict_agreeing_density hO.measurableSet hOB
      (fun z hz => (hρAgreement z (hOΩ hz)).2)
  have hRankAE : (fun z => enc.symm (u₀ z)) =ᵐ[large.restrict O] native := by
    have huO : (fun z => u₀ z) =ᵐ[large.restrict O] fun z => J 0 w₀ z :=
      ae_restrict_of_ae_restrict_of_subset hOQ hu₀AE
    have hJO : (fun z => J 0 w₀ z) =ᵐ[large.restrict O] fun z => enc (read 0 w₀ z) :=
      ae_restrict_of_ae (hJ 0 w₀)
    filter_upwards [huO, hJO] with z hz hJz
    rw [hz, hJz, enc.symm_apply_apply, hReadzero]
  have hRankVolume : (fun z => enc.symm (u₀ z)) =ᵐ[(volume : Measure Z).restrict O] native :=
    ae_of_agreeing_positive_density hO.measurableSet hρMeas
      (fun z hz => (hρAgreement z (hOΩ hz)).1) (hLargeO.symm ▸ hRankAE)
  have hPointwise : EqOn (fun z => enc.symm (u₀ z)) native O :=
    Measure.eqOn_open_of_ae_eq hRankVolume hO (enc.symm.continuous.comp hu₀Cont).continuousOn
      (hNative.mono inter_subset_left)

  let decoded (k : ℕ) (w : W k) (z : Z) := enc.symm (J k w z)
  have hDecodedMem (k : ℕ) (w : W k) : MemLp (decoded k w) 2 small := by
    have hRestr : MemLp (fun z : Z => J k w z) 2 small := by
      rw [hSmall]
      exact (Lp.memLp (J k w)).restrict B'
    exact enc.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hRestr
  have hDecodeRead (k : ℕ) (w : W k) : decoded k w =ᵐ[small] read k w := by
    have hSmallJ : (fun z : Z => J k w z) =ᵐ[small] fun z => enc (read k w z) := by
      rw [hSmall]
      exact ae_restrict_of_ae (hJ k w)
    filter_upwards [hSmallJ] with z hz
    change enc.symm (J k w z) = read k w z
    rw [hz, enc.symm_apply_apply]
  let VJ (k : ℕ) (w : W k) : Lp X 2 small := (hDecodedMem k w).toLp (decoded k w)
  have hVJ (k : ℕ) (w : W k) : (fun z : Z => VJ k w z) =ᵐ[small] decoded k w :=
    (hDecodedMem k w).coeFn_toLp
  have hVJread (k : ℕ) (w : W k) : (fun z : Z => VJ k w z) =ᵐ[small] read k w :=
    (hVJ k w).trans (hDecodeRead k w)
  refine ⟨hSmall, hNative, fun z hz => hPointwise hz, VJ, ?_, ?_, ?_⟩
  · intro k w
    exact ⟨(hDecodedMem k w).ae_eq (hDecodeRead k w), hVJread k w, hVJ k w⟩
  · simpa only [hReadzero] using hVJread 0 w₀
  intro k hk i w v hv
  obtain ⟨hvSmooth, hvCompact, hvSupport⟩ := hv
  have hSmallSupport : tsupport v ⊆ B' := hvSupport.trans sdiff_subset
  let vA (z : Z) := enc (v z)
  have hvASmooth : ContDiff ℝ ∞ vA :=
    enc.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hvSmooth
  have hvASub : tsupport vA ⊆ tsupport v := encoded_test_support enc v
  have hvACompact : HasCompactSupport vA := hvCompact.of_isClosed_subset (isClosed_tsupport vA) hvASub
  have hvASupport : tsupport vA ⊆ B \ Axis :=
    hvASub.trans (hvSupport.trans (fun _ hz => ⟨hB'B hz.1, hz.2⟩))
  have hLargeTest := hWeak k hk i w vA hvASmooth hvACompact hvASupport
  change (∫ z, inner ℝ (J (k+1) (Fin.cons i w) z) (enc (v z)) ∂large) =
    -(∫ z, inner ℝ (J k w z) (testWeight rawρ (δ i) vA z) ∂large) +
      (∫ z, inner ℝ (enc (corr k i w (fun j => decoded k j z) z)) (enc (v z)) ∂large)
    at hLargeTest
  have hEncodedWeight (z : Z) : testWeight rawρ (δ i) vA z =
      enc (testWeight rawρ (δ i) v z) := encoded_test_weight hvSmooth rawρ (δ i) z
  simp_rw [hEncodedWeight, inner_decode_left enc, enc.symm_apply_apply] at hLargeTest
  change (∫ z, inner ℝ (decoded (k+1) (Fin.cons i w) z) (v z) ∂large) =
    -(∫ z, inner ℝ (decoded k w z) (testWeight rawρ (δ i) v z) ∂large) +
      (∫ z, inner ℝ (corr k i w (fun j => decoded k j z) z) (v z) ∂large)
    at hLargeTest
  have hVzero : ∀ z ∉ B', v z = 0 := fun _ hz => test_eq_zero_off hSmallSupport hz
  have hWtzero : ∀ z ∉ B', testWeight rawρ (δ i) v z = 0 :=
    fun _ hz => testWeight_eq_zero_off hSmallSupport rawρ (δ i) hz
  rw [restrict_test_pairing hSmall (decoded (k+1) (Fin.cons i w)) v hVzero,
    restrict_test_pairing hSmall (decoded k w) (testWeight rawρ (δ i) v) hWtzero,
    restrict_test_pairing hSmall (fun z => corr k i w (fun j => decoded k j z) z) v hVzero]
    at hLargeTest
  have hB'AE : ∀ᵐ z ∂small, z ∈ B' := by
    rw [hSmall]
    exact ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hSlots : ∀ᵐ z ∂small, ∀ j : W k, VJ k j z = decoded k j z :=
    ae_all_iff.mpr (fun j => hVJ k j)
  have hFirst : (∫ z, inner ℝ (VJ (k+1) (Fin.cons i w) z) (v z) ∂small) =
      ∫ z, inner ℝ (decoded (k+1) (Fin.cons i w) z) (v z) ∂small := by
    apply integral_congr_ae
    filter_upwards [hVJ (k+1) (Fin.cons i w)] with z hz
    rw [hz]
  have hSecond : (∫ z, inner ℝ (VJ k w z) (testWeight ρ (δ i) v z) ∂small) =
      ∫ z, inner ℝ (decoded k w z) (testWeight rawρ (δ i) v z) ∂small := by
    apply integral_congr_ae
    filter_upwards [hVJ k w, hB'AE] with z hz hB'z
    rw [hz, weight_eq_of_density_eqOn hΩ
      (fun _ hmem => (hρAgreement _ hmem).2) (hB'Ω hB'z)]
  have hThird : (∫ z, inner ℝ (corr k i w (fun j => VJ k j z) z) (v z) ∂small) =
      ∫ z, inner ℝ (corr k i w (fun j => decoded k j z) z) (v z) ∂small := by
    apply integral_congr_ae
    filter_upwards [hSlots] with z hz
    rw [show (fun j => VJ k j z) = (fun j => decoded k j z) from funext hz]
  change (∫ z, inner ℝ (VJ (k+1) (Fin.cons i w) z) (v z) ∂small) =
    -(∫ z, inner ℝ (VJ k w z) (testWeight ρ (δ i) v z) ∂small) +
      (∫ z, inner ℝ (corr k i w (fun j => VJ k j z) z) (v z) ∂small)
  rw [hFirst, hSecond, hThird]
  exact hLargeTest


end KnotHolonomy.ProofExecution20261113.OriginalASDAxisWeakEndJetsRestrictWithTheirActualTests
