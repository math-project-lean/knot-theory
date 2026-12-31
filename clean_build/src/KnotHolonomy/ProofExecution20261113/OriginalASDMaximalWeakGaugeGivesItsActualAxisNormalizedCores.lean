import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests
import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCorrectionsCommuteWithTheActualCover
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 24000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeGivesItsActualAxisNormalizedCores
universe u

private def expectedType : Prop :=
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
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let W := fun k : ℕ => Fin k → Fin 4;
  let w₀ : W 0 := fun i => Fin.elim0 i;
  let δ := fun (v : Z → A) (i : Fin 4) (x : Z) => fderiv ℝ v x (dir i);
  let δword := fun (word : List (Fin 4)) (v : Z → A) =>
    word.foldr (fun i v => fun x => δ v i x) v;
  let Test := fun (O : Set Z) (v : Z → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk),
    let ACh := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν ACh.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν ACh.chart;
    letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _;
    let c := ACh.chart.chart.symm (Completion.surfaceMap disk s);
    let Axis := {z : Z | ASDGeometry.normalProjection z = 0};
    let ρ := fun z : Z => OriginalASDDataToCoulombQuotient.originalConeVolumeDensity
      ν (S.metricData.surfaceMetrics s) (c+z);
    let fiberRead := fun (z : U₀) (t : Y (ASDAdjoint.coverPoint ν ACh.chart z)) =>
      let q := ASDAdjoint.coverPoint ν ACh.chart z;
      let F := ACh.unitaryFrame z;
      ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) t).comp
          F.symm.toContinuousLinearEquiv.toContinuousLinearMap));
    (∃ r : ℝ, 0 < r ∧ r < Real.pi ∧ Metric.closedBall c r ⊆ U) ∧
    ∃ (enc : X ≃ₗᵢ[ℝ] A)
      (Gamma : Subgroup ((Z ≃ₗᵢ[ℝ] Z) × (A ≃ₗᵢ[ℝ] A))) (_ : Fintype Gamma),
      let decode := enc.symm.toContinuousLinearEquiv;
      let act := fun (h : Gamma) (f : Z → A) (x : Z) => h.val.2 (f (h.val.1.symm x));
      let IsActual := fun (h : Gamma) (k : ℤ) =>
        (∀ z : Z, h.val.1 z = ASDAdjoint.deckCoordinates ν k z) ∧
        ∀ (T : X) (v : V), op (enc.symm (h.val.2 (enc T))) v =
          ASDAdjoint.deckUnitaryAction ν ACh.ell k
            (op T (ASDAdjoint.deckUnitaryAction ν ACh.ell (-k) v));
      (∀ h : Gamma, ∃ k : ℤ, IsActual h k) ∧
      (∀ k : ℤ, ∃ h : Gamma, IsActual h k) ∧
      ∀ (radius radius₀ : ℝ), 0 < radius → radius < Real.pi →
        Metric.closedBall c radius ⊆ U → 0 < radius₀ → radius₀ < radius →
      let B := Metric.ball (0 : Z) radius;
      let Q := Metric.closedBall (0 : Z) radius₀;
      let phys := ((volume : Measure Z).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x));
      let δphys := fun (v : Z → A) (i : Fin 4) (x : Z) =>
        δ v i x + (fderiv ℝ ρ x (dir i) / ρ x) • v x;
      ∃ (gc : SmoothMetric (n := 4) Z)
        (D : Z → Z →L[ℝ] X →L[ℝ] X),
        (∀ (z : U₀) (u v : Z), gc.tensor z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          S.metricData.metric.tensor (ASDAdjoint.coverPoint ν ACh.chart z)
            (ASDAdjoint.coverTangent ν ACh.chart z u) (ASDAdjoint.coverTangent ν ACh.chart z v)) ∧
        (∀ v : Z, ContDiffOn ℝ ∞
          (fun z => (D z v : ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel)) U) ∧
        (∀ t : ASDWeightedGauge.EndSection E, ASDWeightedGauge.SmoothEndSection E H t →
          let a : Z → X := fun z => if hz : z ∈ U₀ then
            fiberRead ⟨z,hz⟩ (t (ASDAdjoint.coverPoint ν ACh.chart ⟨z,hz⟩)) else 0;
          ContDiffOn ℝ ∞ a U₀ ∧
          ∀ (z : U₀) (v : Z), fderiv ℝ a z.val v + D z.val v (a z.val) =
            fiberRead z (S.nativeEnd.val t (ASDAdjoint.coverPoint ν ACh.chart z)
              (ASDAdjoint.coverTangent ν ACh.chart z v))) ∧
      let D' := fun (i : Fin 4) (z : Z) =>
        enc.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((D (c+z) (dir i)).comp enc.symm.toContinuousLinearEquiv.toContinuousLinearMap);
      let Γ' := fun (z : Z) (i j l : Fin 4) =>
        (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc
          (c+z) (dir i) (dir j)).ofLp l;
      let correction := fun (k : ℕ) (i : Fin 4) (w : W k) (u : W k → A) (x : Z) =>
        D' i x (u w) - ∑ l : Fin k, ∑ j : Fin 4, Γ' x i (w l) j • u (Function.update w l j);
      ∀ (vGauge : ASDWeightedGauge.ContinuousGauge E) (m : ℕ)
        (jets : ASDWeightedGauge.PositiveJetSpace (G := G) S.measure m)
        (T₀ : ASDWeightedGauge.WeakJets E m), 4 ≤ m →
        ASDWeightedGauge.WeakJetRealization E H S.metricData.metric S.measure
          S.reference.val.val S.nativeEnd m vGauge jets T₀ →
      let rank_eq : ∀ k : ℕ, CovariantSobolev.tensorRank 0 k = k := fun k =>
        Nat.rec (motive := fun n => CovariantSobolev.tensorRank 0 n = n)
          rfl (fun n ih => congrArg Nat.succ ih) k;
      let T : ∀ k : ℕ, CovariantSobolev.Tensor (n := 4) (V := Y) k := fun k =>
        if hk : k ≤ m then
          cast (congrArg (fun n => CovariantSobolev.Tensor (n := 4) (V := Y) n) (rank_eq k))
            (T₀ ⟨k,Nat.lt_succ_of_le hk⟩)
        else 0;
      let read := fun (k : ℕ) (w : W k) (z : Z) =>
        if hz : z ∈ U₀ then
          let q := ASDAdjoint.coverPoint ν ACh.chart ⟨z,hz⟩;
          fiberRead ⟨z,hz⟩ (T k q (fun l => ASDAdjoint.coverTangent ν ACh.chart
            ⟨z,hz⟩ (dir (w l))))
        else 0;
      ∃ (J : ∀ k : ℕ, W k → Lp A 2 phys),
      (∀ k w, (fun z : Z => J k w z) =ᵐ[phys] (fun z => enc (read k w (c+z)))) ∧
      (∀ (k : ℕ), k < m → ∀ (i : Fin 4) (w : W k) (v : Z → A), Test (B \ Axis) v →
        (∫ x : Z, inner ℝ (J (k+1) (Fin.cons i w) x) (v x) ∂phys) =
          -(∫ x : Z, inner ℝ (J k w x) (δphys v i x) ∂phys) +
          (∫ x : Z, inner ℝ (correction k i w (fun a => J k a x) x) (v x) ∂phys)) ∧
      ∃ (Dcov : ∀ k : ℕ, (Z → A) → W k → Z → A),
            (∀ v, Dcov 0 v w₀ = v) ∧
            (∀ (k : ℕ) (v : Z → A) (i : Fin 4) (w : W k) (x : Z),
              Dcov (k+1) v (Fin.cons i w) x = δ (Dcov k v w) i x +
                correction k i w (fun a => Dcov k v a x) x) ∧
            ∃ (P : X →L[ℝ] X) (R : X → X) (χ : ℝ → ℝ),
              ContDiff ℝ ∞ R ∧
              (∀ a, R a = (Real.sqrt (‖P a‖ ^ 2 + χ (‖P a‖ ^ 2)))⁻¹ • P a) ∧
              ∃ (Kc : Set Z) (raw normalized : ℕ → Z → A) (u : Z → A) (n₀ : ℕ),
                IsCompact Kc ∧ Kc ⊆ B ∧
                (∀ n, ContDiff ℝ ∞ (raw n) ∧ HasCompactSupport (raw n) ∧ tsupport (raw n) ⊆ Kc ∧
                  ∀ h : Gamma, act h (raw n) = raw n) ∧
                (∀ n, normalized n = fun x => decode.symm (R (decode (raw n x)))) ∧
                (∀ n, ContDiff ℝ ∞ (normalized n) ∧ HasCompactSupport (normalized n) ∧
                  tsupport (normalized n) ⊆ Kc ∧ ∀ h : Gamma, act h (normalized n) = normalized n) ∧
                Continuous u ∧ TendstoUniformly raw u atTop ∧
                (∀ h : Gamma, act h u = u) ∧
                ((fun x : Z => u x) =ᵐ[phys.restrict Q] fun x => J 0 w₀ x) ∧
                ((fun x : Z => u x) =ᵐ[phys.restrict Q] fun x => enc (read 0 w₀ (c+x))) ∧
                (∀ x ∈ Q, SU (decode (u x))) ∧
                (∀ n ≥ n₀, ∀ x ∈ Q, SU (decode (normalized n x))) ∧
                TendstoUniformlyOn normalized u atTop Q ∧
                ∃ (ordinary : List (Fin 4) → Lp A 2 phys)
                  (rawOrd : List (Fin 4) → ℕ → Lp A 2 phys)
                  (actual : ∀ k : ℕ, W k → Lp A 2 phys)
                  (normNative : ∀ k : ℕ, W k → ℕ → Lp A 2 phys),
                  (∀ word, word.length ≤ m →
                    (∀ n, (fun x : Z => rawOrd word n x) =ᵐ[phys] δword word (raw n)) ∧
                    Tendsto (rawOrd word) atTop (nhds (ordinary word))) ∧
                  ∀ k, k ≤ m → ∀ w : W k,
                    ((fun x : Z => actual k w x) =ᵐ[phys.restrict Q] fun x => J k w x) ∧
                    ((fun x : Z => actual k w x) =ᵐ[phys.restrict Q] fun x => enc (read k w (c+x))) ∧
                    (∀ n, (fun x : Z => normNative k w n x) =ᵐ[phys] Dcov k (normalized n) w) ∧
                    Tendsto (normNative k w) atTop (nhds (actual k w))


set_option Elab.async false
set_option maxHeartbeats 1100000

open OriginalASDDataToCoulombQuotient
open private quarter_turn_value
  from KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
open private actualCoverGram density_eq_scaled_coverGram
  from KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart

private theorem weak_cast_step
    {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : M → Type*} [∀ x, NormedAddCommGroup (Y x)] [∀ x, InnerProductSpace ℝ (Y x)]
    [TopologicalSpace (TotalSpace F Y)] [FiberBundle F Y] [VectorBundle ℝ F Y]
    [ContMDiffVectorBundle ∞ F Y (𝓡 4)]
    (g : SmoothMetric (n := 4) M) (D : CovariantDerivative (𝓡 4) F Y)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F) {p q : ℕ} (h : p = q)
    {a : CovariantSobolev.Tensor (n := 4) (V := Y) p}
    {da : CovariantSobolev.Tensor (n := 4) (V := Y) (p+1)}
    (ha : CovariantWeakSobolev.WeakCovariantDerivative F g D b a da) :
    CovariantWeakSobolev.WeakCovariantDerivative F g D b
      (cast (congrArg (fun n => CovariantSobolev.Tensor (n := 4) (V := Y) n) h) a)
      (cast (congrArg (fun n => CovariantSobolev.Tensor (n := 4) (V := Y) (n+1)) h) da) := by
  subst q
  exact ha

private theorem weighted_cast_memLp
    {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] [MeasurableSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : M → Type*} [∀ x, NormedAddCommGroup (Y x)] [∀ x, InnerProductSpace ℝ (Y x)]
    [TopologicalSpace (TotalSpace F Y)] [FiberBundle F Y] [VectorBundle ℝ F Y]
    [ContMDiffVectorBundle ∞ F Y (𝓡 4)]
    (g : SmoothMetric (n := 4) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    {μ : Measure M} {p q : ℕ} (h : p = q)
    {a : CovariantSobolev.Tensor (n := 4) (V := Y) p}
    (ha : MemLp (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a) 2 μ) :
    MemLp (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (cast (congrArg (fun n => CovariantSobolev.Tensor (n := 4) (V := Y) n) h) a)) 2 μ := by
  subst q
  exact ha

private abbrev Z₀ := Model 4

private theorem cover_pairing_formula
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Z₀) :
    originalFullAxisConePairing ν b a z u v =
      let B := ASDGeometry.baseCoordinates
      let N := ASDGeometry.normalProjection
      let J : Model 2 → Model 2 := fun x =>
        WithLp.toLp 2 (fun (i : Fin 2) => if i = 0 then -x 1 else x 0)
      let shear := fun x : Z₀ => N x + (a (B z) (B x) / (ν : ℝ)) • J (N z)
      b.tensor (B z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (B z)).symm (B u))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (B z)).symm (B v)) +
        inner ℝ (shear u) (shear v) := by
  simp only [originalFullAxisConePairing, originalCoverNormalShear, quarter_turn_value,
    div_eq_mul_inv, mul_comm ((ν : ℝ)⁻¹)]

private theorem compact_open_at {O : Set Z₀} (hO : IsOpen O) {x : Z₀} (hx : x ∈ O) :
    ∃ W : Set Z₀, IsOpen W ∧ x ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ O := by
  obtain ⟨r, hr, hRO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  have hClosure : closure (Metric.ball x (r/2)) ⊆ Metric.closedBall x (r/2) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  exact ⟨Metric.ball x (r/2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
    (isCompact_closedBall x (r/2)).of_isClosed_subset isClosed_closure hClosure,
    hClosure.trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hRO)⟩

private theorem restrict_physical {O W : Set Z₀} (hW : IsOpen W) (hWO : W ⊆ O)
    (ρ : Z₀ → ℝ) :
    (((volume : Measure Z₀).restrict O).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict W =
      ((volume : Measure Z₀).restrict W).withDensity (fun z => ENNReal.ofReal (ρ z)) := by
  rw [restrict_withDensity hW.measurableSet, Measure.restrict_restrict_of_subset hWO]

private theorem covariant_physical_test {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Z₀} [IsFiniteMeasureOnCompacts μ] {W : Set Z₀}
    {a da aLocal daLocal corr test dtest : Z₀ → F}
    (hW : ∀ᵐ x ∂μ, x ∈ W)
    (ha : ∀ x ∈ W, aLocal x = a x)
    (hda : ∀ x ∈ W, daLocal x = da x - corr x)
    (hMem : MemLp da 2 μ) (hTest : ContDiff ℝ ∞ test) (hCompact : HasCompactSupport test)
    (hI : Integrable (fun x => inner ℝ (daLocal x) (test x)) μ)
    (hLocal :
      (∫ x, inner ℝ (daLocal x) (test x) ∂μ) =
        -(∫ x, inner ℝ (aLocal x) (dtest x) ∂μ)) :
    (∫ x, inner ℝ (da x) (test x) ∂μ) =
      -(∫ x, inner ℝ (a x) (dtest x) ∂μ) + (∫ x, inner ℝ (corr x) (test x) ∂μ) := by
  have hv : MemLp test 2 μ := hTest.continuous.memLp_of_hasCompactSupport hCompact
  have hdaInt : Integrable (fun x => inner ℝ (da x) (test x)) μ := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hMem.toLp da) (hv.toLp test)).congr
    filter_upwards [hMem.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hSplit : (fun x => inner ℝ (da x) (test x)) =ᵐ[μ]
      (fun x => inner ℝ (daLocal x) (test x) + inner ℝ (corr x) (test x)) := by
    filter_upwards [hW] with x hx
    have hSum : da x = daLocal x + corr x := (eq_sub_iff_add_eq.mp (hda x hx)).symm
    rw [hSum, inner_add_left]
  have hCorrInt : Integrable (fun x => inner ℝ (corr x) (test x)) μ := by
    refine (hdaInt.sub hI).congr (hSplit.mono ?_)
    intro x hx
    exact sub_eq_iff_eq_add.mpr (hx.trans (add_comm _ _))
  have hRead :
      (∫ x, inner ℝ (aLocal x) (dtest x) ∂μ) = ∫ x, inner ℝ (a x) (dtest x) ∂μ :=
    integral_congr_ae (hW.mono fun x hx => congrArg (fun y => inner ℝ y (dtest x)) (ha x hx))
  calc
    _ = ∫ x, (inner ℝ (daLocal x) (test x) + inner ℝ (corr x) (test x)) ∂μ :=
      integral_congr_ae hSplit
    _ = (∫ x, inner ℝ (daLocal x) (test x) ∂μ) + (∫ x, inner ℝ (corr x) (test x) ∂μ) :=
      integral_add hI hCorrInt
    _ = _ := by rw [hLocal, hRead]


set_option linter.style.haveILetI false in
set_option maxHeartbeats 1800000 in
theorem the_actual_maximal_weak_gauge_has_its_normalized_axis_cores_with_the_same_original_jets :
    expectedType := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace M := borel M
  intro Z A dir W w₀ δ δword Test op ofOp twoDet SU hGeo s ACh U U₀
  letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _
  intro c Axis ρ fiberRead
  have hν : 0 < ν := hGeo.metric.1
  obtain ⟨hRad, enc, Gamma, finGamma, hDeck, hDeckAll, hNormalize⟩ :=
    OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores.the_same_original_weak_end_jets_have_their_normalized_cores_on_the_actual_centered_cover
      S hGeo s
  refine ⟨hRad, enc, Gamma, finGamma, hDeck, hDeckAll, ?_⟩
  let b := S.metricData.surfaceMetrics s
  let α := S.metricData.normalConnections s
  let ρ₀ := originalConeVolumeDensity ν b
  obtain ⟨hOff, hDense, _, _, hMetric, hGramSmooth, _, _, _, _⟩ :=
    OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density
      S hGeo s
  change closure U₀ = closure U at hDense
  change ContDiff ℝ ∞ (fun z => Real.sqrt (Matrix.det (actualCoverGram ν b α z))) at hGramSmooth
  have hρ₀Smooth : ContDiff ℝ ∞ ρ₀ := by
    change ContDiff ℝ ∞ (originalConeVolumeDensity ν b)
    rw [density_eq_scaled_coverGram ν b α]
    exact contDiff_const.mul hGramSmooth
  have hρ₀Pos (z : Z) : 0 < ρ₀ z := original_cone_volume_density_pos hν b z
  let gc := originalFullAxisCoverMetric ν b α (hGeo.metric.2.1.2.1 s)
  have hGC (z : U₀) (u v : Z) :
      gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
      S.metricData.metric.tensor (ASDAdjoint.coverPoint ν ACh.chart z)
        (ASDAdjoint.coverTangent ν ACh.chart z u) (ASDAdjoint.coverTangent ν ACh.chart z v) := by
    change originalFullAxisCoverTensor ν b α z.val _ _ = _
    rw [original_full_axis_cover_tensor_value, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, cover_pairing_formula]
    exact (hMetric z u v).symm
  obtain ⟨BAdj, hAdj⟩ := hGeo.coverConnection s
  obtain ⟨D, hD, _, _, _, hDread⟩ :=
    OriginalASDEndCoverHasItsActualNativeFrobeniusConnection.the_native_frobenius_connection_extends_from_the_same_actual_cover_adjoint_coefficients
      S s BAdj hAdj
  have hU₀Open : IsOpen U₀ := ACh.offAxis_open
  intro radius radius₀ hr hrPi hClosed hr₀ hrlt B Q phys δphys
  refine ⟨gc, D, hGC, hD, hDread, ?_⟩
  intro D' Γ' correction vGauge m jets T₀ hm hReal rank_eq T read
  let Cball := Metric.closedBall c radius
  let O := Metric.ball c radius
  let O₀ := O ∩ U₀
  let μC := ((volume : Measure Z).restrict Cball).withDensity (fun z => ENNReal.ofReal (ρ₀ z))
  let μ := ((volume : Measure Z).restrict O).withDensity (fun z => ENNReal.ofReal (ρ₀ z))
  let Γ := originalCoverChristoffelLinear gc
  let corr (k : ℕ) (i : Fin 4) (w : W k) (z : Z) :=
    D z (dir i) (read k w z) - ∑ l : Fin k, ∑ j : Fin 4,
      (Γ z (dir i) (dir (w l))).ofLp j • read k (Function.update w l j) z
  let TestX (P : Set Z) (v : Z → X) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ P
  let δ₀ (i : Fin 4) (v : Z → X) (z : Z) :=
    fderiv ℝ v z (dir i) + (fderiv ℝ ρ₀ z (dir i) / ρ₀ z) • v z
  have hO : IsOpen O := Metric.isOpen_ball
  have hO₀ : IsOpen O₀ := hO.inter hU₀Open
  have hμ : μ = μC.restrict O := (restrict_physical hO Metric.ball_subset_closedBall ρ₀).symm
  have hμC : μ ≤ μC := by
    rw [hμ]
    exact Measure.restrict_le_self
  have hcU : c ∈ U := hClosed (Metric.mem_closedBall_self hr.le)
  have hHasOffAxis : U₀.Nonempty := by
    have hc : c ∈ closure U₀ := by rw [hDense]; exact subset_closure hcU
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, closure_empty] at hc
    exact hc
  obtain ⟨z₀, hz₀⟩ := hHasOffAxis
  let q₀ := ASDAdjoint.coverPoint ν ACh.chart ⟨z₀,hz₀⟩
  obtain ⟨hZeroLp, hPositiveLp⟩ :=
    OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp.the_same_actual_native_weak_end_tensors_have_their_local_physical_frobenius_L2_slots
      S hGeo s q₀ Cball (isCompact_closedBall c radius) hClosed
  let coeff := ASDWeightedGauge.endCoefficientBasis
  let cd := ASDWeightedGauge.endCoefficientDimension
  have hBase : T₀ 0 = ASDWeightedGauge.gaugeTensor E vGauge := hReal.1
  have hRealStep (j : Fin m) :
      CovariantWeakSobolev.WeakCovariantDerivative X S.metricData.metric S.nativeEnd.val
        coeff (T₀ j.castSucc) (T₀ j.succ) := hReal.2.1 j
  have hTZero : T 0 = ASDWeightedGauge.gaugeTensor E vGauge := by
    simp only [T, dite_eq_left (Nat.zero_le m)]
    exact hBase
  have hStep (k : ℕ) (hk : k < m) :
      CovariantWeakSobolev.WeakCovariantDerivative X S.metricData.metric S.nativeEnd.val
        coeff (T k) (T (k+1)) := by
    let j : Fin m := ⟨k,hk⟩
    have hk₀ : k ≤ m := hk.le
    have hk₁ : k+1 ≤ m := Nat.succ_le_of_lt hk
    have hLeft : (⟨k, Nat.lt_succ_of_le hk₀⟩ : Fin (m+1)) = j.castSucc := Fin.ext rfl
    have hRight : (⟨k+1, Nat.lt_succ_of_le hk₁⟩ : Fin (m+1)) = j.succ := Fin.ext rfl
    have hs := weak_cast_step S.metricData.metric S.nativeEnd.val coeff (rank_eq k) (hRealStep j)
    simp only [T, dite_eq_left hk₀, dite_eq_left hk₁]
    exact hs
  have hGlobal (k : ℕ) (hk : k < m) :
      MemLp (CovariantWeakSobolev.weightedTensor X S.metricData.metric coeff
        (fun _ => 1) (T (k+1))) 2 S.measure := by
    let j : Fin m := ⟨k,hk⟩
    have hclass :
        (CovariantWeakSobolev.weightedTensor X S.metricData.metric coeff (fun _ => 1)
          (T₀ j.succ)) =ᵐ[S.measure] (jets j) := hReal.2.2 j
    have hJetMem := Lp.memLp (jets.ofLp j)
    have hMem : MemLp (CovariantWeakSobolev.weightedTensor X S.metricData.metric coeff
        (fun _ => 1) (T₀ j.succ)) 2 S.measure := MemLp.ae_eq hclass.symm hJetMem
    have hk₁ : k+1 ≤ m := Nat.succ_le_of_lt hk
    have hRight : (⟨k+1, Nat.lt_succ_of_le hk₁⟩ : Fin (m+1)) = j.succ := Fin.ext rfl
    have hs := weighted_cast_memLp S.metricData.metric coeff (rank_eq (k+1)) hMem
    simp only [T, dite_eq_left hk₁]
    exact hs
  have hLpClosed (k : ℕ) (w : W k) : MemLp (read k w) 2 μC := by
    by_cases hkm : k ≤ m
    · cases k with
      | zero =>
          have hw : w = w₀ := Subsingleton.elim _ _
          rw [hw]
          simpa only [read, hTZero] using (hZeroLp vGauge).2.1
      | succ k =>
          have hk : k < m := Nat.lt_of_succ_le hkm
          obtain ⟨_, _, hBound⟩ := hPositiveLp (k+1)
          exact (hBound (T (k+1)) (hStep k hk).2.1 (hGlobal k hk) w).2.1
    · have hZero : read k w = 0 := by
        funext z
        by_cases hz : z ∈ U₀
        · let z₁ : U₀ := ⟨z,hz⟩
          let q := ASDAdjoint.coverPoint ν ACh.chart z₁
          let F := ACh.unitaryFrame z₁
          simp only [read, dite_eq_left hz, T, dite_eq_right hkm, Pi.zero_apply, fiberRead]
          change ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((0 : E.Fiber q →L[ℂ] E.Fiber q).comp F.symm.toContinuousLinearEquiv.toContinuousLinearMap)) = 0
          simp [ofOp]
        · simp only [read, dite_eq_right hz, Pi.zero_apply]
      rw [hZero]
      exact MemLp.zero
  have hLp (k : ℕ) (w : W k) : MemLp (read k w) 2 μ :=
    (hLpClosed k w).mono_measure hμC

  have hLocal (x : Z) (hx : x ∈ O₀) :
      ∃ W₁ : Set Z, IsOpen W₁ ∧ x ∈ W₁ ∧ IsCompact (closure W₁) ∧ closure W₁ ⊆ O₀ ∧
        ∀ (k : ℕ) (i : Fin 4) (w : W k) (v : Z → X), k < m → TestX W₁ v →
          (∫ z : Z, inner ℝ (read (k+1) (Fin.cons i w) z) (v z) ∂(μ.restrict W₁)) =
            -(∫ z : Z, inner ℝ (read k w z) (δ₀ i v z) ∂(μ.restrict W₁)) +
            (∫ z : Z, inner ℝ (corr k i w z) (v z) ∂(μ.restrict W₁)) := by
    let x₀ : U₀ := ⟨x,hx.2⟩
    let q := ASDAdjoint.coverPoint ν ACh.chart x₀
    obtain ⟨e, hSource, hxe, hTarget, he, heInv, heValue, heTangent, hRecoder⟩ :=
      OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding.each_actual_end_cover_point_has_the_same_ordinary_coordinate_and_tensor_read
        S hν.ne' s x₀
    obtain ⟨W₁, hOpen, hxW, hComp, hSub⟩ :=
      compact_open_at (e.open_source.inter hO₀) (show x ∈ e.source ∩ O₀ from ⟨hxe,hx⟩)
    have hWe : closure W₁ ⊆ e.source := hSub.trans inter_subset_left
    have hWO₀ : closure W₁ ⊆ O₀ := hSub.trans inter_subset_right
    have hWO : W₁ ⊆ O := subset_closure.trans (hWO₀.trans inter_subset_left)
    have hWdom : (e : Z → Z) '' closure W₁ ⊆
        CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) q := by
      rintro _ ⟨z, hz, rfl⟩
      exact hTarget (e.map_source (hWe hz))
    let μW := ((volume : Measure Z).restrict W₁).withDensity
      (fun z => ENNReal.ofReal (ρ₀ z))
    have hμW : μ.restrict W₁ = μW := restrict_physical hOpen hWO ρ₀
    have hWAe : ∀ᵐ z ∂μW, z ∈ W₁ :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem hOpen.measurableSet (μ := (volume : Measure Z)))
    letI : IsLocallyFiniteMeasure μW := IsLocallyFiniteMeasure.withDensity_ofReal hρ₀Smooth.continuous
    let slot (k : ℕ) (w : W k) (z : U₀) :=
      let pc := ASDAdjoint.coverPoint ν ACh.chart z
      fiberRead z (T k pc (fun l => ASDAdjoint.coverTangent ν ACh.chart z (dir (w l))))
    have hReadAt (z : Z) (hz : z ∈ e.source) (k : ℕ) (w : W k) :
        read k w z = slot k w ⟨z,hSource hz⟩ := dite_eq_left (hSource hz)
    have hExactCorrection :=
      OriginalASDWeakEndCorrectionsCommuteWithTheActualCover.the_same_native_weak_tensor_partial_has_the_exact_frobenius_cover_corrections
        S s gc hGC D hD hDread q e hSource hTarget he heInv heValue heTangent

    refine ⟨W₁,hOpen,hxW,hComp,hWO₀,?_⟩
    intro k i w v hk hv
    obtain ⟨Rec, hRecSmooth, hRecValue⟩ := hRecoder k w
    let P := EuclideanSpace ℝ ((Fin k → Fin 4) × Fin cd)
    let u (y : Z) : P := WithLp.toLp 2 fun a =>
      CovariantWeakSobolev.tensorCoefficient X coeff (T k) q a.1 a.2 y
    let du (j : Fin 4) (y : Z) : P := WithLp.toLp 2 fun a =>
      CovariantWeakSobolev.weakPartialCoefficient X S.metricData.metric S.nativeEnd.val
        coeff (T k) (T (k+1)) q j a.1 a.2 y
    let aW (z : Z) : X := Rec z (u (e z))
    let daW (j : Fin 4) (z : Z) : X :=
      fderiv ℝ Rec z (dir j) (u (e z)) +
        Rec z (∑ l : Fin 4, (fderiv ℝ (fun y : Z => e y) z (dir j)).ofLp l • du l (e z))
    have hTrans :=
      OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests.the_original_weak_covariant_tensors_have_their_actual_density_chart_identity
        S k q (T k) (T (k+1)) (hStep k hk) e W₁ hOpen hComp hWe hWdom he heInv Rec
          hRecSmooth ρ₀ hρ₀Smooth.contDiffOn (fun z _ => hρ₀Pos z)
    obtain ⟨_, _, _, _, _, _, _, hTransportTest⟩ := hTrans
    obtain ⟨hInt, _, hEq⟩ := hTransportTest i v hv.1 hv.2.1 hv.2.2
    have hAOn (z : Z) (hz : z ∈ W₁) : aW z = read k w z := by
      have hze := hWe (subset_closure hz)
      rw [hReadAt z hze k w]
      exact hRecValue (T k) z hze
    have hDAOn (z : Z) (hz : z ∈ W₁) :
        daW i z = read (k+1) (Fin.cons i w) z - corr k i w z := by
      have hze := hWe (subset_closure hz)
      let p : U₀ := ⟨z,hSource hze⟩
      have hDSlot : daW i z =
          slot (k+1) (Fin.cons i w) p - D z (dir i) (slot k w p) +
            ∑ l : Fin k, ∑ j : Fin 4, (Γ z (dir i) (dir (w l))).ofLp j •
              slot k (Function.update w l j) p :=
        hExactCorrection k w Rec hRecSmooth hRecValue (T k) (T (k+1)) z hze i
      rw [hDSlot]
      simp only [corr, hReadAt z hze]
      abel
    have hNextLp : MemLp (read (k+1) (Fin.cons i w)) 2 μW := by
      rw [← hμW]
      exact (hLp (k+1) (Fin.cons i w)).mono_measure Measure.restrict_le_self
    rw [hμW]
    exact covariant_physical_test (aLocal := aW) (daLocal := daW i) (dtest := δ₀ i v)
      hWAe hAOn hDAOn hNextLp hv.1 hv.2.1 hInt hEq

  obtain ⟨_, _, _, _, _, _, J, hJRead, _, hJWeak⟩ :=
    OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart.the_same_native_cover_tensors_have_the_glued_centered_weak_equations
      S hGeo s radius hr hClosed gc D enc hD m T hLp hLocal
  have hWeakCentered (k : ℕ) (hk : k < m) (i : Fin 4) (w : W k) (v : Z → A)
      (hv : Test (B \ Axis) v) :
      (∫ x : Z, inner ℝ (J (k+1) (Fin.cons i w) x) (v x) ∂phys) =
        -(∫ x : Z, inner ℝ (J k w x) (δphys v i x) ∂phys) +
        (∫ x : Z, inner ℝ (correction k i w (fun a => J k a x) x) (v x) ∂phys) :=
    hJWeak k i w v hk hv
  refine ⟨J,hJRead,hWeakCentered,?_⟩
  exact hNormalize radius radius₀ hr hrPi hClosed hr₀ hrlt gc D hGC hD hDread
    vGauge m T J hm hTZero hJRead hWeakCentered

end KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeGivesItsActualAxisNormalizedCores
