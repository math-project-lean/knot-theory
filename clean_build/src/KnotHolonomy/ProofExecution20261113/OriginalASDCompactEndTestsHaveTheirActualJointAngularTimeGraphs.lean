import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreEndSlicesGiveTheActualBoundedAngularGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndCoreHasItsActualMeasurableTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndLaplacianHasItsActualReciprocalWeightedSplit

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndTestsHaveTheirActualJointAngularTimeGraphs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1255:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_05735d5462b2_B1255_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
private theorem memLp_of_bounded_slab {B C : Type*} [MeasurableSpace B]
    [NormedAddCommGroup C] (μ : Measure B) [IsFiniteMeasure μ]
    {a b M : ℝ} {f : B × ℝ → C} (hf : StronglyMeasurable f)
    (hBound : ∀ p, ‖f p‖ ≤ M) (hOff : ∀ p, p.2 ∉ Set.Icc a b → f p = 0) :
    MemLp f 2 (μ.prod volume) := by
  let Q : Set (B × ℝ) := univ ×ˢ Set.Icc a b
  have hQ : MeasurableSet Q := MeasurableSet.univ.prod measurableSet_Icc
  have hFiniteQ : (μ.prod volume) Q < (⊤ : ℝ≥0∞) := by
    rw [show Q = univ ×ˢ Set.Icc a b by rfl, Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top μ univ) (measure_Icc_lt_top (μ := volume))
  letI : IsFiniteMeasure ((μ.prod volume).restrict Q) :=
    isFiniteMeasure_restrict.mpr hFiniteQ.ne
  have hc : MemLp f 2 ((μ.prod volume).restrict Q) :=
    MemLp.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hBound)
  have he : Q.indicator f = f := by
    funext p
    by_cases hp : p ∈ Q
    · exact indicator_of_mem hp f
    · rw [indicator_of_notMem hp, hOff p (fun ht => hp ⟨mem_univ _, ht⟩)]
  rw [← he]
  exact (memLp_indicator_iff_restrict hQ).mpr hc

private theorem norm_le_of_native_zero_form_coordinate_bound
    (K : Representative) (ν : ℝ) (z₀ : Circle)
    (q : KnotHolonomy.Family.KnotComplement.Complement K → SU2HilbertTrace.HilbertSU2)
    (y : KnotHolonomy.Family.KnotComplement.Complement K) (M : ℝ)
    (h : ‖FixedCone.fieldCoordinates K ν z₀ (FixedCone.nativeZeroForm K q) y‖ ≤ M) :
    ‖q y‖ ≤ M := by
  rw [FixedCone.nativeZeroForm_coordinates, FixedCone.zeroFormInclusion_norm] at h
  exact h

run_cmd recordBoundary "FINITE_SLAB_AND_ANGULAR_NORM"

set_option linter.style.haveILetI false in
theorem the_same_compact_end_core_has_its_joint_angular_and_time_test :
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
  letI := G.ambientT2;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  let μ := S.measure;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let μb := patchedConeMeasure Kb (ν : ℝ);
    let EndR := Lp C 2 μb;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μb] fun y => FixedCone.zeroFormInclusion (f y)) →
    S.BoundaryIsFlat →
    let dt := (volume : Measure ℝ);
    let read := fun (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
      (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
    ∃ hp : ∀ (y : B) (tm : Completion.PositiveTime), off e (y.val,tm),
      let point := fun y tm => ASDGeometry.endPoint G e (y.val,tm) (hp y tm);
      ∀ (core : Core) (a b : ℝ), 1 < a → a ≤ b →
        let T := core.val.val;
        (∀ (y : B) (tm : Completion.PositiveTime), 1 < tm.val → tm.val ∉ Set.Icc a b →
          T (point y tm) 0 = 0) →
        let coeff := fun (y : B) (tm : Completion.PositiveTime) (s : ℝ) =>
          (idColor (OriginalASDDataToCoulombQuotient.originalModelAdjointCoefficientRetraction
            ((OriginalASDDataToCoulombQuotient.originalActualAdjointEndSection E e
              (fun q => T q 0)
              (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm)).restrictScalars ℝ)) : C);
        ∃ (M : ℝ) (f : Fin 3 → B × ℝ → C) (fww : B × ℝ → C),
          0 ≤ M ∧
          (∀ j, StronglyMeasurable (f j)) ∧ StronglyMeasurable fww ∧
          (∀ (j : Fin 2) (y : B) (t : ℝ),
            HasDerivAt (fun s : ℝ => f j.castSucc (y,s)) (f j.succ (y,t)) t) ∧
          (∀ y : B, Continuous (fun t : ℝ => f 2 (y,t))) ∧
          (∀ j y t, ‖f j (y,t)‖ ≤ M) ∧ (∀ y t, ‖fww (y,t)‖ ≤ M) ∧
          (∀ (y : B) (t : ℝ), t ∉ Set.Icc a b → (∀ j : Fin 3, f j (y,t) = 0) ∧ fww (y,t) = 0) ∧
          MemLp fww 2 (μb.prod dt) ∧
          (∀ (t : ℝ), ∃ (s a2 : EndR) (v : EndH),
            ((fun y : B => s y) =ᵐ[μb] fun y => f 0 (y,t)) ∧
            ((fun y : B => a2 y) =ᵐ[μb] fun y => fww (y,t)) ∧
            (ι s,v) ∈ H.graph ∧ (v,ι a2) ∈ H.graph) ∧
          ∀ (tm : Completion.PositiveTime), 1 < tm.val →
            ∃ sl : ConeSmoothSection Kb C,
              ∀ y : B,
                let q := point y tm;
                sl y = read q (T q 0) ∧ fww (y,tm.val) = -(div (d sl) y) ∧
                f 0 (y,tm.val) = sl y ∧
                f 1 (y,tm.val) = deriv (coeff y tm) tm.val ∧
                f 2 (y,tm.val) = deriv (deriv (coeff y tm)) tm.val ∧
                read q (Δ T q 0) = fww (y,tm.val) - f 2 (y,tm.val) ∧
                read q ((φ q)⁻¹ • Δ (fun p : P => φ p • T p) q 0) =
                  fww (y,tm.val) - f 2 (y,tm.val) -
                    (2 * κ e) • f 1 (y,tm.val) - (κ e)^2 • f 0 (y,tm.val) ∧
                read q (φ q • Δ (fun p : P => (φ p)⁻¹ • T p) q 0) =
                  fww (y,tm.val) - f 2 (y,tm.val) +
                    (2 * κ e) • f 1 (y,tm.val) - (κ e)^2 • f 0 (y,tm.val) := by
  classical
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
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref cyl off C idColor Δ φ κ μ Core hGeom hReg e U hU hRegion hν z₀
    Kb B μb EndR EndH A hA hreg cov hcov d div H ι hι hFlat dt read
  have hWeight : S.EndWeightConditions (fun e : Bool => e = false) :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hReg).1
  obtain ⟨hp, hProfiles⟩ :=
    OriginalASDCompactEndCoreHasItsActualMeasurableTimeProfiles.the_same_compact_physical_end_test_has_its_three_real_time_profiles
      S hGeom hWeight e U hU hRegion
  refine ⟨hp, ?_⟩
  intro point core a b ha hab T hOff coeff
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := core.val.property.1
  obtain ⟨M, hM, hAngular⟩ :=
    OriginalASDCompactCoreEndSlicesGiveTheActualBoundedAngularGraphs.the_same_compact_physical_end_core_has_bounded_angular_hessian_graphs
      S hGeom hWeight e U hU hRegion hν z₀ ι hι hFlat core a b ha hab
  run_tac liftM (recordBoundary "SAME_CORE_AND_ANGULAR_SLAB_BOUND")
  have hSlab (tm : Completion.PositiveTime) (ht : tm.val ∈ Set.Icc a b) :
      ∃ sl : ConeSmoothSection Kb C,
        (∀ y : B, sl y = read (point y tm) (T (point y tm) 0)) ∧
        (∀ y : B, ‖sl y‖ ≤ M ∧ ‖deriv (coeff y tm) tm.val‖ ≤ M ∧
          ‖deriv (deriv (coeff y tm)) tm.val‖ ≤ M) ∧
        (∀ y : B, ‖-(div (d sl) y)‖ ≤ M) ∧
        (∀ y : B, read (point y tm) (Δ T (point y tm) 0) =
          -(div (d sl) y) - deriv (deriv (coeff y tm)) tm.val) ∧
        ∃ (s a2 : EndR) (v : EndH),
          ((fun y : B => s y) =ᵐ[μb] fun y => sl y) ∧
          ((fun y : B => a2 y) =ᵐ[μb] fun y => -(div (d sl) y)) ∧
          (ι s,v) ∈ H.graph ∧ (v,ι a2) ∈ H.graph := by
    obtain ⟨_, sl, hRead, hBounds, hf, hΔ, h1, hFirst, hSecond, _⟩ := hAngular tm ht
    refine ⟨sl, fun y => (hRead y).1, ?_, ?_, fun y => (hRead y).2.2.2.1,
      _, _, _, hf.coeFn_toLp, hΔ.coeFn_toLp, hFirst, hSecond⟩
    · intro y
      exact ⟨norm_le_of_native_zero_form_coordinate_bound Kb (ν : ℝ) z₀
          (fun x => sl x) y M (hBounds y).1,
        (hBounds y).2.2.2.1, (hBounds y).2.2.2.2⟩
    · intro y
      exact norm_le_of_native_zero_form_coordinate_bound Kb (ν : ℝ) z₀
        (fun x => -(div (d sl) x)) y M (hBounds y).2.2.1
  have hTimeBound (y : B) (tm : Completion.PositiveTime) (ht : tm.val ∈ Set.Icc a b) :
      ‖read (point y tm) (T (point y tm) 0)‖ ≤ M ∧
      ‖deriv (coeff y tm) tm.val‖ ≤ M ∧ ‖deriv (deriv (coeff y tm)) tm.val‖ ≤ M := by
    obtain ⟨sl, hSl, hB, _⟩ := hSlab tm ht
    rw [← hSl y]
    exact hB y
  obtain ⟨f, hMeas, hDeriv, hCont2, hBound, hZero, hVal⟩ :=
    hProfiles T hT a b M ha hab hM.le hOff hTimeBound
  run_tac liftM (recordBoundary "SAME_THREE_TIME_PROFILES_AND_ANGULAR_GRAPH_REPRESENTATIVES")
  let σ : ASDAdjoint.Section E := fun q => Δ T q 0
  have hσ : ASDAdjoint.SmoothSection E J σ :=
    original_smooth_scalar_tensor_section E J (Δ T)
      (original_scalar_native_delta_core_smooth E J g Aref Dref T hT)
  let L : (SU2Model →L[ℝ] SU2Model) →L[ℝ] C :=
    idColor.toLinearIsometry.toContinuousLinearMap.comp originalModelAdjointCoefficientRetraction
  let W := originalActualAdjointEndSection E e σ
  let tmAt (p : B × ℝ) : Completion.PositiveTime :=
    ⟨max a p.2, (zero_lt_one.trans ha).trans_le (le_max_left _ _)⟩
  let zAt (p : B × ℝ) : cyl := (p.1.val, tmAt p)
  let lapColor (p : B × ℝ) : C := L (W (zAt p))
  have hLap : Continuous lapColor := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have htm : Continuous tmAt := (continuous_const.max continuous_snd).subtype_mk _
    have hz : Continuous zAt := (continuous_subtype_val.comp continuous_fst).prodMk htm
    exact L.continuous.continuousAt.comp
      ((original_actual_adjoint_endSection_smooth E J e σ hσ (zAt p) (hp p.1 (tmAt p))).continuousAt.comp hz.continuousAt)
  have hLapValue (y : B) (tm : Completion.PositiveTime) (ht : tm.val ∈ Set.Icc a b) :
      lapColor (y,tm.val) = read (point y tm) (Δ T (point y tm) 0) := by
    have hz : zAt (y,tm.val) = (y.val,tm) := Prod.ext rfl (Subtype.ext (max_eq_right ht.1))
    change L (W (zAt (y,tm.val))) = _
    rw [hz]
    have hs : ASDGeometry.openEndMap (d := disk) e (y.val,tm) ∉ range (Completion.surfaceMap disk) :=
      hp y tm
    simp only [W, originalActualAdjointEndSection, dite_eq_left hs]
    rfl
  let slab : Set (B × ℝ) := univ ×ˢ Set.Icc a b
  let fww : B × ℝ → C := slab.indicator fun p => lapColor p + f 2 p
  have hWWMeas : StronglyMeasurable fww :=
    (hLap.stronglyMeasurable.add (hMeas 2)).indicator (MeasurableSet.univ.prod measurableSet_Icc)
  have hWWOn (y : B) (tm : Completion.PositiveTime) (ht : tm.val ∈ Set.Icc a b) :
      fww (y,tm.val) = read (point y tm) (Δ T (point y tm) 0) + f 2 (y,tm.val) := by
    change slab.indicator (fun p => lapColor p + f 2 p) (y,tm.val) = _
    rw [indicator_of_mem (show (y,tm.val) ∈ slab from ⟨mem_univ _, ht⟩)]
    rw [hLapValue y tm ht]
  have hWWOff (y : B) (t : ℝ) (ht : t ∉ Set.Icc a b) : fww (y,t) = 0 :=
    indicator_of_notMem (fun h : (y,t) ∈ slab => ht h.2) _
  have hWWBound (y : B) (t : ℝ) : ‖fww (y,t)‖ ≤ M := by
    by_cases ht : t ∈ Set.Icc a b
    · have ht' : 1 < t := ha.trans_le ht.1
      let tm : Completion.PositiveTime := ⟨t, zero_lt_one.trans ht'⟩
      obtain ⟨sl, _, _, hB, hΔ, _⟩ := hSlab tm ht
      change ‖fww (y,tm.val)‖ ≤ M
      rw [hWWOn y tm ht, hΔ y, (hVal y tm ht').2.2, sub_add_cancel]
      exact hB y
    · rw [hWWOff y t ht, norm_zero]
      exact hM.le
  have hWWLp : MemLp fww 2 (μb.prod dt) := by
    letI : IsFiniteMeasure μb := patchedConeMeasure_isFinite Kb hν
    exact memLp_of_bounded_slab μb hWWMeas (fun p => hWWBound p.1 p.2)
      (fun p hp => hWWOff p.1 p.2 hp)
  run_tac liftM (recordBoundary "SAME_PHYSICAL_DELTA_COLOR_AND_FINITE_SLAB_L2")
  have hGraph (t : ℝ) : ∃ (s a2 : EndR) (v : EndH),
      ((fun y : B => s y) =ᵐ[μb] fun y => f 0 (y,t)) ∧
      ((fun y : B => a2 y) =ᵐ[μb] fun y => fww (y,t)) ∧
      (ι s,v) ∈ H.graph ∧ (v,ι a2) ∈ H.graph := by
    by_cases ht : t ∈ Set.Icc a b
    · have ht' : 1 < t := ha.trans_le ht.1
      let tm : Completion.PositiveTime := ⟨t, zero_lt_one.trans ht'⟩
      obtain ⟨sl, hSl, _, _, hDelta, s, a2, v, hs, ha2, hv1, hv2⟩ := hSlab tm ht
      refine ⟨s,a2,v,hs.trans (Eventually.of_forall fun y => ?_),
        ha2.trans (Eventually.of_forall fun y => ?_),hv1,hv2⟩
      · exact (hSl y).trans (hVal y tm ht').1.symm
      · change -(div (d sl) y) = fww (y,tm.val)
        rw [hWWOn y tm ht, hDelta y, (hVal y tm ht').2.2, sub_add_cancel]
    · refine ⟨0,0,0,?_,?_,?_,?_⟩
      · filter_upwards [Lp.coeFn_zero C 2 μb] with y hy
        exact hy.trans (hZero 0 y t ht).symm
      · filter_upwards [Lp.coeFn_zero C 2 μb] with y hy
        exact hy.trans (hWWOff y t ht).symm
      · rw [map_zero]
        change (0 : EndH × EndH) ∈ H.graph
        exact H.graph.zero_mem
      · rw [map_zero]
        change (0 : EndH × EndH) ∈ H.graph
        exact H.graph.zero_mem
  refine ⟨M,f,fww,hM.le,hMeas,hWWMeas,hDeriv,hCont2,hBound,hWWBound,
    fun y t ht => ⟨fun j => hZero j y t ht,hWWOff y t ht⟩,hWWLp,hGraph,?_⟩
  intro tm ht
  obtain ⟨hp', sl, hSl, hSplit⟩ :=
    OriginalASDPhysicalEndLaplacianHasItsActualReciprocalWeightedSplit.the_same_original_physical_product_has_the_reciprocal_weighted_scalar_split
      S hGeom hReg e U hU hRegion hν z₀ tm ht T hT
  have hSameRead (y : B) : sl y = read (point y tm) (T (point y tm) 0) := hSl y
  have hWWAngular (y : B) : fww (y,tm.val) = -(div (d sl) y) := by
    by_cases htm : tm.val ∈ Set.Icc a b
    · have hΔ : read (point y tm) (Δ T (point y tm) 0) =
          -(div (d sl) y) - deriv (deriv (coeff y tm)) tm.val := (hSplit y).2.2.1
      have h₂ : f 2 (y,tm.val) = deriv (deriv (coeff y tm)) tm.val := (hVal y tm ht).2.2
      rw [hWWOn y tm htm, hΔ, h₂, sub_add_cancel]
    · have hs : sl = 0 := by
        apply ContMDiffSection.ext
        intro y'
        change sl y' = 0
        exact (hSameRead y').trans ((hVal y' tm ht).1.symm.trans (hZero 0 y' tm.val htm))
      rw [hWWOff y tm.val htm, hs, map_zero, map_zero]
      change (0 : C) = -(0 : C)
      rw [neg_zero]
  refine ⟨sl, ?_⟩
  intro y q
  obtain ⟨h0, htime, htime2⟩ := hVal y tm ht
  obtain ⟨_, _, hUnweighted, hForward, hReciprocal⟩ := hSplit y
  refine ⟨hSameRead y,hWWAngular y,h0.trans (hSameRead y).symm,htime,htime2,?_,?_,?_⟩
  · rw [hWWAngular y, htime2]
    exact hUnweighted
  · rw [hWWAngular y, htime2, htime, h0.trans (hSameRead y).symm]
    exact hForward
  · rw [hWWAngular y, htime2, htime, h0.trans (hSameRead y).symm]
    exact hReciprocal

run_cmd recordBoundary "SAME_ACTUAL_END_GRAPHS_AND_BOTH_SIGNED_READS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndTestsHaveTheirActualJointAngularTimeGraphs
