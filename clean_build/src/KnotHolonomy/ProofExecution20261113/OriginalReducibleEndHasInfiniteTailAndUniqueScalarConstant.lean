import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientRegionalH1L4Slabs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B998:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3e01de5e521e_B998_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B998" then
    IO.FS.withFile "B998_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

set_option linter.style.haveILetI false in
private theorem native_open_positive
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (Ω : Set (ASDGeometry.Complement G)), IsOpen Ω → Ω.Nonempty → 0 < μ Ω := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ Ω hΩ hNonempty
  obtain ⟨x, hx⟩ := hNonempty
  let e := extChartAt (𝓡 4) x
  let U := Ω ∩ e.source
  have hU : IsOpen U := hΩ.inter (isOpen_extChartAt_source x)
  have hUx : x ∈ U := ⟨hx, mem_extChartAt_source x⟩
  have hUS : U ⊆ e.source := Set.inter_subset_right
  have hEU : e '' U = e.target ∩ e.symm ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.map_source (hUS hy), ?_⟩
      change e.symm (e y) ∈ U
      rw [e.left_inv (hUS hy)]
      exact hy
    · rintro ⟨hz, hzU⟩
      exact ⟨e.symm z, hzU, e.right_inv hz⟩
  have hImage : IsOpen (e '' U) := hEU.symm ▸
    (continuousOn_extChartAt_symm (I := 𝓡 4) x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU
  have hTarget : e '' U ⊆ e.target := fun z hz => (hEU ▸ hz).1
  let m : Measure (Model 4) := volume
  let ρ := AdjointCoordinateDensity.density G g x
  have hFormula : μ U = ∫⁻ z in e '' U, ENNReal.ofReal (ρ z) :=
    original_metric_volume_preferred_chart_image G g μ hμ x U hU.measurableSet hUS
  have hMass : 0 < m (e '' U) := hImage.measure_pos m ⟨e x, ⟨x, hUx, rfl⟩⟩
  have hMeas : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) (m.restrict (e '' U)) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((AdjointCoordinateDensity.density_contDiffOn g x).continuousOn.mono hTarget)
      |>.aemeasurable hImage.measurableSet
  have hPos : 0 < μ U := by
    by_contra hn
    have hZero : μ U = 0 := le_zero_iff.mp (le_of_not_gt hn)
    have hAeZero := (lintegral_eq_zero_iff' hMeas).mp (hFormula.symm.trans hZero)
    have hFalse : ∀ᵐ _ ∂(m.restrict (e '' U)), False := by
      filter_upwards [ae_restrict_mem (μ := m) hImage.measurableSet, hAeZero] with z hz hzZero
      exact (ENNReal.ofReal_pos.2 (AdjointCoordinateDensity.density_pos g x z (hTarget hz))).ne' hzZero
    have hm0 : m (e '' U) = 0 := by
      simpa only [Set.ofPred_true, not_false_eq_true, Measure.restrict_apply_univ] using ae_iff.mp hFalse
    exact hMass.ne' hm0
  exact hPos.trans_le (measure_mono Set.inter_subset_left)

run_cmd recordBoundary "ORIGINAL_METRIC_VOLUME_IS_POSITIVE_ON_THE_ACTUAL_NATIVE_SLAB"

private theorem constant_one_regional_mass {P : Type v} [MeasurableSpace P]
    (μ : Measure P) (U : Set P) :
    eLpNorm (fun _ : P => (1 : ℝ)) 1 (μ.restrict U) = μ U := by
  rw [eLpNorm_one_eq_lintegral_enorm aestronglyMeasurable_const]
  simp

set_option linter.style.haveILetI false in
private theorem native_infinite_tail
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    S.GeometryConditions →
    ∀ (region : Set P) (time : P → ℝ), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G false z hz = q) →
      (∀ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val → time (ASDGeometry.endPoint G false z hz) = z.2.val) →
      (∃ (z : UnitS3 × Completion.PositiveTime),
        1 < z.2.val ∧ ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)) →
      ∀ T : ℝ, ∃ Z : Set P, MeasurableSet Z ∧ S.measure Z = ⊤ ∧
        Z ⊆ {q | q ∈ region ∧ T ≤ time q} := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro hS region time hRegion hRead hTime hPoint T
  obtain ⟨z₀, ht₀, hz₀⟩ := hPoint
  let ε : ℝ := min ((z₀.2.val - 1)/2) (1/4)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεa : ε ≤ (z₀.2.val - 1)/2 := min_le_left _ _
  have hεb : ε ≤ (1/4 : ℝ) := min_le_right _ _
  let lower : ℝ := z₀.2.val - ε
  let upper : ℝ := z₀.2.val + ε
  have hLower : 1 ≤ lower := by dsimp only [lower]; linarith
  have hWidth : upper ≤ lower + 1 := by dsimp only [upper, lower]; linarith
  let slab := originalNativeEndOpenSlab G false lower upper
  have hOpen : IsOpen slab := original_native_end_open_slab_isOpen G false lower upper
  have hSlab : slab ⊆ region :=
    original_native_end_open_slab_subset_original_end G false region hRead lower upper hLower
  have hSlabPt : (ASDGeometry.endPoint G false z₀ hz₀) ∈ slab := by
    refine ⟨z₀, ⟨?_, ?_⟩, rfl⟩
    · change lower < z₀.2.val
      dsimp only [lower]
      linarith
    · change z₀.2.val < upper
      dsimp only [upper]
      linarith
  have hMass : 0 < S.measure slab :=
    native_open_positive G S.metricData.metric S.measure hS.volume slab hOpen ⟨_, hSlabPt⟩
  let offset := max 0 (T - lower)
  let shift (k : ℕ) := offset + (k : ℝ)
  have hShift (k : ℕ) : 0 ≤ shift k := add_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  let slabs (k : ℕ) := originalNativeEndOpenSlab G false (lower + shift k) (upper + shift k)
  have hSlabsOpen (k : ℕ) : IsOpen (slabs k) := original_native_end_open_slab_isOpen G false _ _
  have hSlabsRead (k : ℕ) (q : P) (hq : q ∈ slabs k) :
      q ∈ region ∧ lower + shift k < time q ∧ time q < upper + shift k := by
    have hLow : 1 ≤ lower + shift k := hLower.trans (le_add_of_nonneg_right (hShift k))
    obtain ⟨z, hz, hzq⟩ := hq
    have hOff : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk) := by
      rw [hzq]
      exact q.property
    have ht : 1 < z.2.val := hLow.trans_lt hz.1
    have heq : ASDGeometry.endPoint G false z hOff = q := Subtype.ext hzq
    exact ⟨(hRead q).2 ⟨z, hOff, ht, heq⟩, by rw [← heq, hTime z hOff ht]; exact hz⟩
  have hMeasures (k : ℕ) : S.measure (slabs k) = S.measure slab := by
    obtain ⟨f, hfSrc, _, hf, _, hfMetric, hfForward, _⟩ :=
      original_actual_whole_end_has_smooth_partial_time_isometry G ν S.metricData hS.metric
        false region hRegion hRead z₀ hz₀ (shift k) (hShift k)
    have hSrc : slab ⊆ f.source := hfSrc.symm ▸ hSlab
    have hMet (q : P) (hq : q ∈ f.source) := hfMetric q (hfSrc ▸ hq)
    have hImg : f '' slab = slabs k :=
      original_actual_time_map_image_of_native_open_slab G false (shift k) (hShift k) f
        hfForward lower upper hLower
    have hNorm := original_native_smooth_partial_isometry_open_regional_eLpNorm_comp G
      S.metricData.metric S.measure hS.volume f hf hMet slab hOpen hSrc (fun _ : P => (1 : ℝ))
      aestronglyMeasurable_const 1
    have hEq : eLpNorm (fun _ : P => (1 : ℝ)) 1 (S.measure.restrict slab) =
        eLpNorm (fun _ : P => (1 : ℝ)) 1 (S.measure.restrict (f '' slab)) := hNorm
    rw [constant_one_regional_mass, constant_one_regional_mass, hImg] at hEq
    exact hEq.symm
  have hDisjoint : Pairwise (Disjoint on slabs) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro q hqi hqj
    have hi := (hSlabsRead i q hqi).2
    have hj := (hSlabsRead j q hqj).2
    rcases lt_or_gt_of_ne hij with h | h
    · have he : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      dsimp only [shift] at hi hj
      linarith [hi.2, hj.1]
    · have he : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      dsimp only [shift] at hi hj
      linarith [hj.2, hi.1]
  let Z := ⋃ k : ℕ, slabs k
  have hZv : S.measure Z = ⊤ := by
    calc
      _ = ∑' k : ℕ, S.measure (slabs k) := measure_iUnion hDisjoint
        (fun k => (hSlabsOpen k).measurableSet)
      _ = ∑' _ : ℕ, S.measure slab := tsum_congr hMeasures
      _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hMass.ne'
  refine ⟨Z, MeasurableSet.iUnion (fun k => (hSlabsOpen k).measurableSet), hZv, ?_⟩
  intro q hq
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hq
  obtain ⟨hqReg, hqTime, _⟩ := hSlabsRead k q hk
  refine ⟨hqReg, ?_⟩
  have ho : T - lower ≤ offset := le_max_right _ _
  dsimp only [shift] at hqTime
  linarith [Nat.cast_nonneg (α := ℝ) k]

run_cmd recordBoundary "ACTUAL_ISOMETRIC_TIME_TRANSLATES_GIVE_THE_SAME_INFINITE_TAIL"

private theorem constant_zero_of_infinite_tail {P Y : Type} [MeasurableSpace P]
    [NormedAddCommGroup Y] (μ : Measure P) (Z : Set P) (hZ : μ Z = ⊤)
    (z : Lp Y 2 μ) (c : ℝ) (h : ∀ᵐ q ∂(μ.restrict Z), |c| ≤ ‖z q‖) : c = 0 := by
  have hnorm : eLpNorm (fun _ : P => c) 2 (μ.restrict Z) ≤ eLpNorm z 2 (μ.restrict Z) :=
    eLpNorm_mono_ae aestronglyMeasurable_const (by simpa only [Real.norm_eq_abs] using h)
  have hfinite := hnorm.trans_lt ((Lp.memLp z).mono_measure Measure.restrict_le_self).eLpNorm_lt_top
  have hcase := (eLpNorm_const_lt_top_iff_enorm (c := c) (μ := μ.restrict Z) (p := 2)
    (by simp) (by norm_num) (by norm_num)).mp hfinite
  simpa only [Measure.restrict_apply_univ, hZ, lt_self_iff_false, or_false, enorm_eq_zero] using hcase

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_original_R_end_has_infinite_tail_and_the_same_scalar_constant_splits_uniquely :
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
  S.GeometryConditions →
  ∀ (region : Set P) (time : P → ℝ), IsOpen region →
    (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G false z hz = q) →
    (∀ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
      1 < z.2.val → time (ASDGeometry.endPoint G false z hz) = z.2.val) →
    (∃ (z : UnitS3 × Completion.PositiveTime),
      1 < z.2.val ∧ ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)) →
    (∀ T : ℝ, ∃ Z : Set P, MeasurableSet Z ∧ S.measure Z = ⊤ ∧
      Z ⊆ {q | q ∈ region ∧ T ≤ time q}) ∧
    (∀ (k : ℕ),
      let W := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k;
      let Tensor₀ := ASDAdjoint.CovariantTensor S.bundle 0;
      ∀ (φ : P → ℝ), (∀ q, 0 < φ q) → (∀ q ∈ region, φ q ≤ 1) →
      ∀ (ζ : Tensor₀) (χ : P → ℝ) (T : ℝ), (∀ q ∈ region, ‖ζ q 0‖ = 1) →
        (∀ q ∈ region, T ≤ time q → χ q = 1) →
      ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (enc : X ≃ₜ W) (read : X → Tensor₀),
        (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 0 k φ (enc x) (read x)) →
        (∀ x y (c : ℝ), read (x + c • y) = read x + c • read y) →
        let cR : Tensor₀ := fun q => χ q • ζ q;
        let D := WithLp 2 (X × ℝ);
        let readD : D → Tensor₀ := fun x => read (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR;
        ∀ (x : D) (c : ℝ), readD x = c • cR → (WithLp.ofLp x).1 = 0 ∧ (WithLp.ofLp x).2 = c) := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro hS region time hRegion hRead hTime hPoint
  have hTail := native_infinite_tail S hS region time hRegion hRead hTime hPoint
  refine ⟨hTail, ?_⟩
  intro k W Tensor₀ φ hφ hφBound ζ χ T hζ hχ X iX₁ iX₂ enc read hImplementation hLinear cR D readD x c hx
  let a : X := (WithLp.ofLp x).1
  let s : ℝ := (WithLp.ofLp x).2
  let δ := c - s
  have hReadConst : read a = δ • cR := by
    change read a + s • cR = c • cR at hx
    calc
      read a = c • cR - s • cR := eq_sub_of_add_eq hx
      _ = δ • cR := (sub_smul c s cR).symm
  let z := fun y : X => ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 0 k (enc y)
  let cfc := fun (U : Tensor₀) (q : P) => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
    ASDDomains.coefficientBasis (U q)
  have hCFCRead (U : Tensor₀) (q : P) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) U q = cfc U q := by
    simp only [CovariantWeakSobolev.weightedTensor, cfc, CFCMetricReadout.originalTensorReadout_full_value, one_mul]
  have hRealization (y : X) : cfc (read y) =ᵐ[S.measure] (fun q => φ q • z y q) := by
    have he := hImplementation y
    change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) (read y) q) =ᵐ[S.measure] (fun q => φ q • z y q) at he
    filter_upwards [he] with q hq
    exact (hCFCRead (read y) q).symm.trans hq
  obtain ⟨Z, hZM, hZ, hZTail⟩ := hTail T
  have hBound : ∀ᵐ q ∂(S.measure.restrict Z), |δ| ≤ ‖z a q‖ := by
    filter_upwards [(hRealization a).filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      ae_restrict_mem (μ := S.measure) hZM] with q hReal hqZ
    obtain ⟨hq, hTimeq⟩ := hZTail hqZ
    have hζread : (read a q) 0 = δ • ζ q 0 := by
      have h := congrArg (fun U : Tensor₀ => U q 0) hReadConst
      change (read a q) 0 = δ • (χ q • ζ q 0) at h
      rwa [hχ q hq hTimeq, one_smul] at h
    have hNorm : ‖cfc (read a) q‖ = |δ| := by
      change ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (read a q)‖ = _
      rw [original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm S.bundle S.adjoint S.metricData.metric,
        hζread, norm_smul, Real.norm_eq_abs, hζ q hq, mul_one]
    calc
      |δ| = ‖φ q • z a q‖ := by rw [← hReal, hNorm]
      _ = φ q * ‖z a q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hφ q)]
      _ ≤ ‖z a q‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφBound q hq) (norm_nonneg _)
  have hδ : δ = 0 := constant_zero_of_infinite_tail S.measure Z hZ (z a) δ hBound
  have hZeroRead : read (0 : X) = 0 := by
    have he : read (0 : X) = read 0 + read 0 := by simpa only [one_smul, add_zero] using hLinear 0 0 1
    exact add_left_cancel (show read 0 + read 0 = read 0 + 0 by simpa only [add_zero] using he.symm)
  have hReadZero : read a = read 0 := by
    calc
      read a = δ • cR := hReadConst
      _ = (0 : ℝ) • cR := congrArg (fun h : ℝ => h • cR) hδ
      _ = 0 := zero_smul ℝ cR
      _ = read 0 := hZeroRead.symm
  have hJet : z a = z 0 := by
    apply Lp.ext
    filter_upwards [hRealization a, hRealization 0] with q haq h0q
    have heq : φ q • z a q = φ q • z 0 q := by rw [← haq, ← h0q, hReadZero]
    calc
      z a q = (φ q)⁻¹ • (φ q • z a q) := by rw [smul_smul, inv_mul_cancel₀ (hφ q).ne', one_smul]
      _ = (φ q)⁻¹ • (φ q • z 0 q) := by rw [heq]
      _ = z 0 q := by rw [smul_smul, inv_mul_cancel₀ (hφ q).ne', one_smul]
  have hFaithful := AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 k hS.volume
  have ha : a = 0 := enc.injective (hFaithful hJet)
  exact ⟨ha, (sub_eq_zero.mp hδ).symm⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant
