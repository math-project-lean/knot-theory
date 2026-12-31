import KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndTestsHaveTheirActualJointAngularTimeGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarColorTimeDerivativesAreStrongInActualBoundaryL2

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHarmonicColorsHaveTheirActualNativeTimeDerivative

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1378:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_333a91b7c202_B1378_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

elab "time1378% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDEndScalarHasItsLiteralTimeDerivatives"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

private theorem exp_smul_time_derivative {C : Type*}
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : ℝ → C} {d : C} {t : ℝ} (a : ℝ) (hf : HasDerivAt f d t) :
    HasDerivAt (fun s => Real.exp (a*s) • f s)
      (Real.exp (a*t) • (d + a • f t)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (a*s)) (Real.exp (a*t) * a) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul a).exp
  simpa only [smul_add,smul_smul] using he.fun_smul hf

run_cmd recordBoundary "ACTUAL_END_TIME_HELPERS_READY"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_physical_color_has_its_native_time_derivative_and_measured_local_envelope :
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
  let Dref := S.nativeAdjoint;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.GeometryConditions → S.BoundaryIsFlat →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
      let Kb := ASDGeometry.endKnot (K := K) e;
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
      let μb := patchedConeMeasure Kb (ν : ℝ);
      let EndR := Lp C 2 μb;
      let EndH := FixedCone.H Kb (ν : ℝ);
      let I := Set.Ioi (1 : ℝ);
      let Time := ↥I;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let read := fun (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
        (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
      ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
        (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μb] fun y => FixedCone.zeroFormInclusion (f y)) →
      ∀ (cylRead : (B × Time) ≃ₜ (region e : Set P))
        (hCyl : ∀ p : B × Time,
          (((cylRead p).val : P).val : Completion.Ambient disk) =
            ASDGeometry.openEndMap (d := disk) e
              (p.1.val, ⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)),
      ∀ v : Tensor, CovariantSobolev.SmoothTensor ad v →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v →
      let pos := fun (t : Time) =>
        (⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩ : Completion.PositiveTime);
      let hOff := fun (y : B) (t : Time) =>
        show off e (y.val,pos t) from by
          change ASDGeometry.openEndMap (d := disk) e (y.val,pos t) ∉ Set.range (Completion.surfaceMap disk)
          rw [show ASDGeometry.openEndMap (d := disk) e (y.val,pos t) =
            (((cylRead (y,t)).val : P).val : Completion.Ambient disk) from (hCyl (y,t)).symm]
          exact (cylRead (y,t)).val.property;
      let p := fun (y : B) (t : Time) => ASDGeometry.endPoint G e (y.val,pos t) (hOff y t);
      let τ := fun (y : B) (t : Time) => ASDGeometry.endVector G e (y.val,pos t) (hOff y t) (0,1);
      let F := fun (z : B × ℝ) =>
        if ht : z.2 ∈ I then
          let q := p z.1 ⟨z.2,ht⟩;
          read q (v q 0)
        else 0;
      let dF := fun (z : B × ℝ) =>
        if ht : z.2 ∈ I then
          let q := p z.1 ⟨z.2,ht⟩;
          read q (Dref.val (fun x => v x 0) q (τ z.1 ⟨z.2,ht⟩))
        else 0;
      (∀ y : B, ∀ t ∈ I, HasDerivAt (fun s : ℝ => F (y,s)) (dF (y,t)) t) ∧
      (∀ t ∈ I, AEStronglyMeasurable (fun y : B => F (y,t)) μb ∧
        AEStronglyMeasurable (fun y : B => dF (y,t)) μb) ∧
      (∀ t₀ ∈ I, ∃ lo hi : ℝ, 1 ≤ lo ∧ lo < t₀ ∧ t₀ < hi ∧
        ∃ M : B → ℝ, MemLp M 2 μb ∧
          ∀ᵐ y ∂μb, ∀ t ∈ Set.Ioo lo hi,
            HasDerivAt (fun s : ℝ => F (y,s)) (dF (y,t)) t ∧
            ‖F (y,t)‖ ≤ M y ∧ ‖dF (y,t)‖ ≤ M y)
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref cyl off C idColor ad Adj Tan AdjMap TanMap hAdj hTan
    hGeom hFlat hReg region r hOpen hDisj hRegion hTime e hν z₀
    Kb B μb EndR EndH I Time Tensor read ι hι cylRead hCyl v hv hvOrb pos hOff p τ F dF
  let σ : ASDAdjoint.Section E := fun q => v q 0
  have hSection : ASDAdjoint.SmoothSection E J σ :=
    original_smooth_scalar_tensor_has_smooth_native_section E J v hv
  have hNative (y : B) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s : ℝ => F (y,s)) (dF (y,t)) t := by
    let z : cyl := (y.val, pos ⟨t,ht⟩)
    have hz : (time1378% "timeCurveAt") z t = z :=
      (time1378% "timeCurveAt_center") z
    have h := ((time1378% "actual_end_section_time_derivative") S hGeom e σ hSection
      z t ht z hz (hOff y ⟨t,ht⟩)).2.2
    have hD : HasDerivAt (fun s : ℝ =>
        (time1378% "endColorProjection")
          (originalActualAdjointEndSection E e σ ((time1378% "timeCurveAt") z s)))
        (dF (y,t)) t := by
      simpa only [dF,dite_eq_left ht] using h
    apply hD.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hs₀ : 0 < s := zero_lt_one.trans hs
    have hLine : (time1378% "timeCurveAt") z s = (y.val, pos ⟨s,hs⟩) := by
      change (z.1, if hk : 0 < s then (⟨s,hk⟩ : Completion.PositiveTime) else z.2) = _
      rw [dite_eq_left hs₀]
    rw [hLine]
    change (if hs' : s ∈ I then read (p y ⟨s,hs'⟩) (v (p y ⟨s,hs'⟩) 0) else 0) = _
    rw [dite_eq_left hs]
    let q := p y ⟨s,hs⟩
    have he : ASDGeometry.openEndMap (d := disk) e (y.val,pos ⟨s,hs⟩) ∉
        Set.range (Completion.surfaceMap disk) := hOff y ⟨s,hs⟩
    have hRead : originalActualAdjointEndSection E e σ (y.val,pos ⟨s,hs⟩) =
        (originalActualEndomorphismCoefficient E e q (σ q)).restrictScalars ℝ := by
      unfold originalActualAdjointEndSection
      rw [dite_eq_left he]
    exact (congrArg (time1378% "endColorProjection") hRead).symm
  run_tac liftM (recordBoundary "ACTUAL_REFERENCE_NATIVE_TIME_DIRECTION_EQUALS_COLOR_DERIVATIVE")
  have hCompactCore :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hGeom hAdj hTan
  have hStrip :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_smooth_scalar_has_its_native_h2_tests_on_every_physical_end_strip
      S hGeom hAdj hTan ⟨hCompactCore,hReg⟩ region r hOpen hDisj hRegion hTime e
  obtain ⟨hp,hTests⟩ :=
    OriginalASDCompactEndTestsHaveTheirActualJointAngularTimeGraphs.the_same_compact_end_core_has_its_joint_angular_and_time_test
      S hGeom hReg e (region e) (hOpen e) (hRegion e) hν z₀ ι hι hFlat
  have hWeight : S.EndWeightConditions (fun e : Bool => e = false) :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hReg).1
  let κ : ℝ := if e = false then -S.delta e else 0
  let Opp := -κ
  have hWeightAt (y : B) (t : Time) : S.weight (p y t) = Real.exp (κ * t.val) := by
    have hW := hWeight.1.2.2.2 e (y.val,pos t) t.property (hOff y t)
    calc
      S.weight (p y t) =
        @ite ℝ (e = false) (Classical.propDecidable _) (Real.exp (-(S.delta e)*t.val)) 1 := hW
      _ = _ := by
        by_cases he : e = false
        · simp [κ,he]
        · simp [κ,he]
  have hReadSmul (q : P) (a : ASDAdjoint.Fiber E q) (c : ℝ) :
      read q (c • a) = c • read q a := by
    let L : ASDAdjoint.Fiber E q →L[ℝ] C :=
      idColor.toLinearIsometry.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear E e q)
    have hL (w : ASDAdjoint.Fiber E q) : L w = read q w := by
      change idColor (originalActualAdjointEndCoefficientLinear E e q w) = _
      rw [original_actual_adjoint_end_coefficient_linear_full_value]
    simpa only [hL] using L.map_smul c a
  have hLocal (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
      ∃ lo hi : ℝ, 1 < lo ∧ lo < t₀ ∧ t₀ < hi ∧
        ∃ N : ℝ,
          (∀ t ∈ Ioo lo hi,
            AEStronglyMeasurable (fun y : B => F (y,t)) μb ∧
              AEStronglyMeasurable (fun y : B => dF (y,t)) μb) ∧
          ∀ (y : B) (t : ℝ), t ∈ Ioo lo hi → ‖F (y,t)‖ ≤ N ∧ ‖dF (y,t)‖ ≤ N := by
    let lo : ℝ := (1+t₀)/2
    let hi : ℝ := t₀+1
    have ht : 1 < t₀ := ht₀
    have hlo : 1 < lo := by dsimp only [lo]; linarith
    have hlo₀ : lo < t₀ := by dsimp only [lo]; linarith
    have hhi₀ : t₀ < hi := by dsimp only [hi]; linarith
    obtain ⟨a,b,χA,ha,hA,hB,_,_,_,_,_,hCore⟩ :=
      hStrip lo hi hlo (hlo₀.trans hhi₀).le
    obtain ⟨core,hCoreValue,hCoreRead⟩ := hCore v hv hvOrb
    have hCoreOff (y : B) (tm : Completion.PositiveTime) (_ht : 1 < tm.val)
        (ho : tm.val ∉ Set.Icc a b) :
        core.val.val (ASDGeometry.endPoint G e (y.val,tm) (hp y tm)) 0 = 0 := by
      exact congrArg (fun T => T 0) ((hCoreRead (y.val,tm) (hp y tm)).1 ho)
    obtain ⟨M,f,_,hM,hMeas,_,hDeriv,_,hFBound,_,_,_,_,hSl⟩ :=
      hTests core a b ha ((hA.trans hlo₀).trans (hhi₀.trans hB)).le hCoreOff
    have hValue (y : B) (t : ℝ) (ht : t ∈ Ioo lo hi) :
        F (y,t) = Real.exp (Opp*t) • f 0 (y,t) := by
      have hti : t ∈ I := hlo.trans ht.1
      let tm := pos ⟨t,hti⟩
      let q := p y ⟨t,hti⟩
      obtain ⟨sl,hRead⟩ := hSl tm hti
      have hf : f 0 (y,t) = read q (core.val.val q 0) :=
        (hRead y).2.2.1.trans (hRead y).1
      have hInner : core.val.val q = S.weight q • v q :=
        (hCoreRead (y.val,tm) (hOff y ⟨t,hti⟩)).2 ⟨ht.1.le,ht.2.le⟩
      have hLocalWeight : S.weight q = Real.exp (κ*t) := hWeightAt y ⟨t,hti⟩
      rw [hf,hInner]
      change F (y,t) = Real.exp (Opp*t) • read q (S.weight q • v q 0)
      rw [hReadSmul, hLocalWeight, smul_smul, ← Real.exp_add,
        show Opp*t + κ*t = 0 by dsimp only [Opp]; ring, Real.exp_zero, one_smul]
      exact dite_eq_left hti
    have hValueD (y : B) (t : ℝ) (ht : t ∈ Ioo lo hi) :
        dF (y,t) = Real.exp (Opp*t) • (f 1 (y,t) + Opp • f 0 (y,t)) := by
      have hti : t ∈ I := hlo.trans ht.1
      have hd : HasDerivAt (fun s : ℝ => f 0 (y,s)) (f 1 (y,t)) t :=
        hDeriv (0 : Fin 2) y t
      have hh := exp_smul_time_derivative Opp hd
      have hh' := hh.congr_of_eventuallyEq (f₁ := fun s : ℝ => F (y,s)) (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hValue y s hs)
      exact (hNative y t hti).unique hh'
    run_tac liftM (recordBoundary "SAME_WEIGHTED_STRIP_PROFILES_RECOVER_EXACT_UNWEIGHTED_VALUE_AND_DERIVATIVE")
    let Pmax := Real.exp (|Opp| * hi)
    refine ⟨lo,hi,hlo,hlo₀,hhi₀,Pmax * (M + |Opp| * M),?_,?_⟩
    · intro t ht
      have hEmb : Measurable (fun y : B => (y,t)) := measurable_id.prodMk measurable_const
      have h0 : StronglyMeasurable (fun y : B => f 0 (y,t)) := (hMeas 0).comp_measurable hEmb
      have h1 : StronglyMeasurable (fun y : B => f 1 (y,t)) := (hMeas 1).comp_measurable hEmb
      have hF0 := h0.const_smul (Real.exp (Opp*t))
      have hdF0 := (h1.add (h0.const_smul Opp)).const_smul (Real.exp (Opp*t))
      exact ⟨hF0.aestronglyMeasurable.congr
        (Eventually.of_forall fun y => (hValue y t ht).symm),
        hdF0.aestronglyMeasurable.congr
        (Eventually.of_forall fun y => (hValueD y t ht).symm)⟩
    · intro y t ht
      have htPos : 0 ≤ t := zero_le_one.trans (hlo.le.trans ht.1.le)
      have hExp : Real.exp (Opp*t) ≤ Pmax :=
        Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right (le_abs_self Opp) htPos).trans
            (mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)))
      have hLe : M ≤ M + |Opp| * M :=
        le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hM)
      constructor
      · rw [hValue y t ht,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul hExp (hFBound 0 y t) (norm_nonneg _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hLe (Real.exp_pos _).le)
      · have hSum : ‖f 1 (y,t) + Opp • f 0 (y,t)‖ ≤ M + |Opp| * M := by
          apply (norm_add_le _ _).trans
          rw [norm_smul,Real.norm_eq_abs]
          exact add_le_add (hFBound 1 y t)
            (mul_le_mul_of_nonneg_left (hFBound 0 y t) (abs_nonneg _))
        rw [hValueD y t ht,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hExp hSum (norm_nonneg _) (Real.exp_pos _).le
  letI : IsFiniteMeasure μb := patchedConeMeasure_isFinite Kb hν
  refine ⟨hNative,?_,?_⟩
  · intro t ht
    obtain ⟨lo,hi,_,hlo,hhi,M,hM,_⟩ := hLocal t ht
    exact hM t ⟨hlo,hhi⟩
  · intro t₀ ht₀
    obtain ⟨lo,hi,hlo,hlo₀,hhi₀,N,_,hM⟩ := hLocal t₀ ht₀
    refine ⟨lo,hi,hlo.le,hlo₀,hhi₀,fun _ => N,memLp_const N,?_⟩
    exact Eventually.of_forall fun y t ht =>
      ⟨hNative y t (hlo.trans ht.1),(hM y t ht).1,(hM y t ht).2⟩

run_cmd recordBoundary "ACTUAL_PHYSICAL_TIME_READ_AND_LOCAL_ENVELOPE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHarmonicColorsHaveTheirActualNativeTimeDerivative
