import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHarmonicColorsHaveTheirActualNativeTimeDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndTestsHaveTheirActualJointAngularTimeGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarComplexificationHasTheActualFourierInput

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceColorAndNativeSpeedAreJointlyMeasurable

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1387:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c19f402e2668_B1387_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem exp_smul_time_derivative {C : Type*}
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : ℝ → C} {d : C} {t : ℝ} (a : ℝ) (hf : HasDerivAt f d t) :
    HasDerivAt (fun s => Real.exp (a*s) • f s)
      (Real.exp (a*t) • (d + a • f t)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (a*s)) (Real.exp (a*t) * a) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul a).exp
  simpa only [smul_add,smul_smul] using he.fun_smul hf

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem the_same_physical_reference_color_and_native_time_derivative_are_jointly_measurable :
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
      StronglyMeasurable F ∧ StronglyMeasurable dF := by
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
  have hNative (y : B) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s : ℝ => F (y,s)) (dF (y,t)) t :=
    (OriginalASDReferenceHarmonicColorsHaveTheirActualNativeTimeDerivative.the_same_original_physical_color_has_its_native_time_derivative_and_measured_local_envelope
      S hAdj hTan hGeom hFlat hReg region r hOpen hDisj hRegion hTime e hν z₀
      ι hι cylRead hCyl v hv hvOrb).1 y t ht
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
  run_tac liftM (recordBoundary "SAME_NATIVE_TIME_DERIVATIVE_AND_SIGNED_WEIGHT")
  have hLocal (lo hi : ℝ) (hlo : 1 < lo) (hOrd : lo ≤ hi) :
      ∃ L : B × ℝ → C × C, StronglyMeasurable L ∧
        ∀ z : B × ℝ, z.2 ∈ Ioo lo hi → L z = (F z,dF z) := by
    obtain ⟨a,b,χA,ha,hA,hB,_,_,_,_,_,hCore⟩ := hStrip lo hi hlo hOrd
    obtain ⟨core,hCoreValue,hCoreRead⟩ := hCore v hv hvOrb
    have hCoreOff (y : B) (tm : Completion.PositiveTime) (_ht : 1 < tm.val)
        (ho : tm.val ∉ Set.Icc a b) :
        core.val.val (ASDGeometry.endPoint G e (y.val,tm) (hp y tm)) 0 = 0 := by
      exact congrArg (fun T => T 0) ((hCoreRead (y.val,tm) (hp y tm)).1 ho)
    obtain ⟨M,f,_,hM,hMeas,_,hDeriv,_,hFBound,_,_,_,_,hSl⟩ :=
      hTests core a b ha ((hA.le.trans hOrd).trans hB.le) hCoreOff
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
      rw [hReadSmul,hLocalWeight,smul_smul,← Real.exp_add,
        show Opp*t + κ*t = 0 by dsimp only [Opp]; ring,Real.exp_zero,one_smul]
      exact dite_eq_left hti
    have hValueD (y : B) (t : ℝ) (ht : t ∈ Ioo lo hi) :
        dF (y,t) = Real.exp (Opp*t) • (f 1 (y,t) + Opp • f 0 (y,t)) := by
      have hti : t ∈ I := hlo.trans ht.1
      have hd : HasDerivAt (fun s : ℝ => f 0 (y,s)) (f 1 (y,t)) t := hDeriv (0 : Fin 2) y t
      have hh := exp_smul_time_derivative Opp hd
      have hh' := hh.congr_of_eventuallyEq (f₁ := fun s : ℝ => F (y,s)) (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hValue y s hs)
      exact (hNative y t hti).unique hh'
    let expWeight (z : B × ℝ) := Real.exp (Opp*z.2)
    have hExp : StronglyMeasurable expWeight :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable.comp_measurable measurable_snd
    let f₀ (z : B × ℝ) := expWeight z • f 0 z
    let f₁ (z : B × ℝ) := expWeight z • (f 1 z + Opp • f 0 z)
    have hf₀ : StronglyMeasurable f₀ := hExp.smul (hMeas 0)
    have hf₁ : StronglyMeasurable f₁ := hExp.smul ((hMeas 1).add ((hMeas 0).const_smul Opp))
    refine ⟨fun z => (f₀ z,f₁ z),hf₀.prodMk hf₁,?_⟩
    intro ⟨y,t⟩ ht
    exact Prod.ext (hValue y t ht).symm (hValueD y t ht).symm
  run_tac liftM (recordBoundary "ACTUAL_BOTH_COLOR_FIELDS_STRONGLY_MEASURABLE_ON_LITERAL_INTERIOR_STRIPS")
  let lo (n : ℕ) := 1 + 1 / ((n : ℝ) + 1)
  let hi (n : ℕ) := 2 + (n : ℝ)
  have hlo (n : ℕ) : 1 < lo n := by
    dsimp [lo]
    exact lt_add_of_pos_right _ (by positivity)
  have hOrd (n : ℕ) : lo n ≤ hi n := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [lo,hi]
    linarith
  choose L hL hReadL using (fun n : ℕ => hLocal (lo n) (hi n) (hlo n) (hOrd n))
  let mask (n : ℕ) : Set (B × ℝ) := Prod.snd ⁻¹' Ioo (lo n) (hi n)
  let Y (n : ℕ) := (mask n).indicator (L n)
  have hY (n : ℕ) : StronglyMeasurable (Y n) :=
    (hL n).indicator (isOpen_Ioo.measurableSet.preimage measurable_snd)
  have hLow : Tendsto lo atTop (𝓝 (1 : ℝ)) := by
    simpa only [lo,add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hPoint (z : B × ℝ) : ∀ᶠ n in atTop, Y n z = (F z,dF z) := by
    by_cases hz : z.2 ∈ I
    · have h₁ : ∀ᶠ n in atTop, lo n < z.2 := (tendsto_order.1 hLow).2 z.2 hz
      obtain ⟨N,hN⟩ := exists_nat_gt z.2
      have h₂ : ∀ᶠ n in atTop, z.2 < hi n := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have hNN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [hi]
        linarith
      filter_upwards [h₁,h₂] with n hn₁ hn₂
      have hb : z ∈ mask n := ⟨hn₁,hn₂⟩
      change (mask n).indicator (L n) z = _
      rw [indicator_of_mem hb]
      exact hReadL n z ⟨hn₁,hn₂⟩
    · exact Eventually.of_forall fun n => by
        have hb : z ∉ mask n := fun hn => hz ((hlo n).trans hn.1)
        change (mask n).indicator (L n) z = _
        rw [indicator_of_notMem hb]
        have hF : F z = 0 := dite_eq_right hz
        have hD : dF z = 0 := dite_eq_right hz
        rw [hF,hD] <;> rfl
  have hT : Tendsto Y atTop (𝓝 (fun z : B × ℝ => (F z,dF z))) := by
    apply tendsto_pi_nhds.mpr
    intro z
    have hEq : (fun n : ℕ => Y n z) =ᶠ[atTop] (fun _ => (F z,dF z)) := hPoint z
    exact tendsto_const_nhds.congr' hEq.symm
  have h := stronglyMeasurable_of_tendsto atTop hY hT
  exact ⟨h.fst,h.snd⟩

run_cmd recordBoundary "SAME_PHYSICAL_VALUE_AND_SPEED_JOINTLY_STRONGLY_MEASURABLE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceColorAndNativeSpeedAreJointlyMeasurable
