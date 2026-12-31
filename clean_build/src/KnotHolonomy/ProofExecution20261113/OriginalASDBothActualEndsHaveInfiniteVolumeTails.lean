import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBothActualEndsHaveInfiniteVolumeTails

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1073:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_34dbfd33c257_B1073_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113

theorem each_same_original_physical_end_tail_has_infinite_volume :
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
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (readTime e)) →
      (∀ e, 0 < (baseVol e) Set.univ ∧ (baseVol e) Set.univ < ⊤) ∧
      ∀ (e : Bool) (a : ℝ),
        let tail := {q : P | q ∈ region e ∧ a ≤ readTime e q};
        MeasurableSet tail ∧ S.measure tail = ⊤
:= by
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hS region readTime hOpen hRegion hTime hMeas
  let Time := ↥(Set.Ioi (1 : ℝ))
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ)
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ)
  obtain ⟨cyl, _, _, hMap, hShell, M, hMtop, hM⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hS region readTime hOpen hRegion hTime
  let _ : Measure.IsOpenPosMeasure S.measure :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G S.metricData.metric S.measure hS.volume
  have hRegionNonempty (e : Bool) : (region e).Nonempty := by
    obtain ⟨p⟩ := KnotHolonomy.Family.KnotComplement.complement_nonempty
      (ASDGeometry.endKnot (K := K) e)
    let t : Time := ⟨2, by change (1 : ℝ) < 2; norm_num⟩
    let q := cyl e (p,t)
    exact ⟨q.val,q.property⟩
  have hBasePositive (e : Bool) : 0 < (baseVol e) Set.univ := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have hBaseZero : baseVol e = 0 := Measure.measure_univ_eq_zero.mp he
    have hRestrictZero : S.measure.restrict (region e) = 0 := by
      rw [← hMap e]
      change Measure.map (fun p : E e × Time => (cyl e p).val) ((baseVol e).prod timeVol) = 0
      rw [hBaseZero, Measure.zero_prod, Measure.map_zero]
    have hRegionZero : S.measure (region e) = 0 := by
      calc
        S.measure (region e) = (S.measure.restrict (region e)) Set.univ :=
          (Measure.restrict_apply_univ (region e)).symm
        _ = (0 : Measure P) Set.univ :=
          congrArg (fun m : Measure P => m Set.univ) hRestrictZero
        _ = 0 := rfl
    exact (hOpen e).measure_ne_zero S.measure (hRegionNonempty e) hRegionZero
  have hUnitShell (e : Bool) (b : ℝ) (hb : 1 < b) :
      S.measure {q : P | q ∈ region e ∧ readTime e q ∈ Set.Icc b (b + 1)} =
        (baseVol e) Set.univ := by
    have hs := hShell e b (b + 1) hb (by linarith)
    have hLen : (volume : Measure ℝ) (Set.Icc b (b + 1)) = 1 := by
      rw [Real.volume_Icc, show b + 1 - b = 1 by ring, ENNReal.ofReal_one]
    simpa only [hLen, mul_one] using hs
  have hBaseFinite (e : Bool) : (baseVol e) Set.univ < ⊤ := by
    have hs : S.measure {q : P | q ∈ region e ∧ readTime e q ∈ Set.Icc 3 4} =
        (baseVol e) Set.univ := by
      simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using hUnitShell e 3 (by norm_num)
    have hBound : S.measure {q : P | q ∈ region e ∧ readTime e q ∈ Set.Icc 3 4} ≤ M := by
      simpa only [Nat.cast_zero, add_zero] using hM e 0
    exact (hs ▸ hBound).trans_lt hMtop
  refine ⟨fun e => ⟨hBasePositive e, hBaseFinite e⟩, ?_⟩
  intro e a
  let tail := {q : P | q ∈ region e ∧ a ≤ readTime e q}
  change MeasurableSet tail ∧ S.measure tail = ⊤
  refine ⟨(hOpen e).measurableSet.inter (measurableSet_le measurable_const (hMeas e)), ?_⟩
  let lower := fun n : ℕ => max 2 a + 2 * (n : ℝ)
  let slabs := fun n : ℕ => {q : P | q ∈ region e ∧ readTime e q ∈ Set.Icc (lower n) (lower n + 1)}
  have hLower (n : ℕ) : max 2 a ≤ lower n :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
  have hOrdered {i j : ℕ} (hij : i < j) : lower i + 1 < lower j := by
    have hstep : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
    dsimp only [lower]
    linarith
  have hDisjoint : Pairwise (fun i j : ℕ => Disjoint (slabs i) (slabs j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_le_of_gt (hOrdered h)) (hj.2.1.trans hi.2.2)
    · exact (not_le_of_gt (hOrdered h)) (hi.2.1.trans hj.2.2)
  have hSlabMeas (n : ℕ) : MeasurableSet (slabs n) :=
    (hOpen e).measurableSet.inter (measurableSet_Icc.preimage (hMeas e))
  have hSlabMass (n : ℕ) : S.measure (slabs n) = (baseVol e) Set.univ :=
    hUnitShell e (lower n)
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_left 2 a).trans (hLower n)))
  have hWithin : (⋃ n, slabs n) ⊆ tail := by
    intro q hq
    obtain ⟨n, hn⟩ := mem_iUnion.mp hq
    exact ⟨hn.1, ((le_max_right 2 a).trans (hLower n)).trans hn.2.1⟩
  have hInfinite : S.measure (⋃ n, slabs n) = ⊤ := by
    calc
      S.measure (⋃ n, slabs n) = ∑' n : ℕ, S.measure (slabs n) :=
        measure_iUnion hDisjoint hSlabMeas
      _ = ∑' _ : ℕ, (baseVol e) Set.univ := tsum_congr hSlabMass
      _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero (hBasePositive e).ne'
  exact top_unique (hInfinite ▸ measure_mono hWithin)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDBothActualEndsHaveInfiniteVolumeTails
