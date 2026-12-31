import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDUniformizingEndHasTheActualOffAxisProductCoordinates

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndCoreHasItsActualMeasurableTimeProfiles

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1247:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c8fa561fa895_B1247_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def timeDeriv {B C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (f : B × ℝ → C) (p : B × ℝ) : C := deriv (fun s => f (p.1,s)) p.2

private theorem smooth_timeDeriv {E H B C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ B] (f : B × ℝ → C)
    (hf : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ f) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ (timeDeriv f) := by
  intro p
  let Ip := I.prod 𝓘(ℝ,ℝ)
  let F (x : B × ℝ) (s : ℝ) := f (x.1,s)
  have hProjection : ContMDiffAt (Ip.prod 𝓘(ℝ,ℝ)) Ip ∞
      (fun x : (B × ℝ) × ℝ => (x.1.1,x.2)) (p,p.2) :=
    (contMDiffAt_fst.comp (p,p.2) contMDiffAt_fst).prodMk contMDiffAt_snd
  have hUncurry : ContMDiffAt (Ip.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞
      (Function.uncurry F) (p,p.2) := (hf p).comp (p,p.2) hProjection
  have hh := ContMDiffAt.mfderiv_apply (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,C))
    (J := Ip) (J' := Ip) (m := ∞) (n := ∞) (x₀ := p)
    F Prod.snd id (fun _ => (1 : ℝ)) hUncurry contMDiffAt_snd contMDiffAt_id
    contMDiffAt_const (by simp)
  apply hh.congr_of_eventuallyEq
  filter_upwards with x
  simp only [inTangentCoordinates_model_space,id_eq,mfderiv_eq_fderiv]
  rfl

private theorem smooth_time_slice {E H B C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (I : ModelWithCorners ℝ E H) (f : B × ℝ → C)
    (hf : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ f) (y : B) :
    ContDiff ℝ ∞ (fun s : ℝ => f (y,s)) :=
  contMDiff_iff_contDiff.mp (hf.comp (contMDiff_const.prodMk contMDiff_id))

private theorem timeDeriv_zero_off_slab {B C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {a b : ℝ} {f : B × ℝ → C} (h : ∀ y t, t ∉ Set.Icc a b → f (y,t) = 0) :
    ∀ y t, t ∉ Set.Icc a b → timeDeriv f (y,t) = 0 := by
  intro y t ht
  have hNear : ∀ᶠ s in 𝓝 t, s ∈ (Set.Icc a b)ᶜ :=
    isClosed_Icc.isOpen_compl.mem_nhds ht
  have hGerm : (fun s => f (y,s)) =ᶠ[𝓝 t] (fun _ => 0) :=
    hNear.mono (fun s hs => h y s hs)
  exact hGerm.deriv_eq.trans (deriv_const t (0 : C))

private def positiveTimeOrOne (t : ℝ) : Completion.PositiveTime :=
  if ht : 0 < t then ⟨t,ht⟩ else ⟨1,by
    change (0 : ℝ) < 1
    exact zero_lt_one⟩

run_cmd recordBoundary "JOINT_SMOOTH_TIME_DERIVATIVE_AND_EXTERIOR_GERM_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_compact_physical_end_test_has_its_three_real_time_profiles :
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
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  let Kb := ASDGeometry.endKnot (K := K) e;
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
  let C := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let read := fun (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
    (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
  ∃ hp : ∀ (y : B) (tm : Completion.PositiveTime), off e (y.val,tm),
    let point := fun y tm => ASDGeometry.endPoint G e (y.val,tm) (hp y tm);
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      let coeff := fun (y : B) (tm : Completion.PositiveTime) (s : ℝ) =>
        (idColor (OriginalASDDataToCoulombQuotient.originalModelAdjointCoefficientRetraction
          ((OriginalASDDataToCoulombQuotient.originalActualAdjointEndSection E e
            (fun q => T q 0)
            (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm)).restrictScalars ℝ)) : C);
      ∀ (a b M : ℝ), 1 < a → a ≤ b → 0 ≤ M →
        (∀ (y : B) (tm : Completion.PositiveTime), 1 < tm.val → tm.val ∉ Set.Icc a b →
          T (point y tm) 0 = 0) →
        (∀ (y : B) (tm : Completion.PositiveTime), tm.val ∈ Set.Icc a b →
          ‖read (point y tm) (T (point y tm) 0)‖ ≤ M ∧
          ‖deriv (coeff y tm) tm.val‖ ≤ M ∧ ‖deriv (deriv (coeff y tm)) tm.val‖ ≤ M) →
        ∃ f : Fin 3 → B × ℝ → C,
          (∀ j, StronglyMeasurable (f j)) ∧
          (∀ (j : Fin 2) (y : B) (t : ℝ),
            HasDerivAt (fun s : ℝ => f j.castSucc (y,s)) (f j.succ (y,t)) t) ∧
          (∀ y : B, Continuous (fun t : ℝ => f 2 (y,t))) ∧
          (∀ j y t, ‖f j (y,t)‖ ≤ M) ∧
          (∀ (j : Fin 3) (y : B) (t : ℝ), t ∉ Set.Icc a b → f j (y,t) = 0) ∧
          ∀ (y : B) (tm : Completion.PositiveTime), 1 < tm.val →
            f 0 (y,tm.val) = read (point y tm) (T (point y tm) 0) ∧
            f 1 (y,tm.val) = deriv (coeff y tm) tm.val ∧
            f 2 (y,tm.val) = deriv (deriv (coeff y tm)) tm.val
 := by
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
  letI : MeasurableSpace P := borel P
  intro E ad cyl off hGeom hWeight e U hU hRegion Kb B C idColor read
  have hp : ∀ (y : B) (tm : Completion.PositiveTime), off e (y.val,tm) := by
    intro y tm
    cases e
    · change (y.val,tm) ∉ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
      rw [G.innerOpenEnd_surface_preimage]
      exact y.property
    · change (y.val,tm) ∉ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
      rw [G.outerOpenEnd_surface_preimage]
      exact y.property
  refine ⟨hp,?_⟩
  intro point T hT coeff a b M ha _ hM hOff hBound
  let σ : ASDAdjoint.Section E := fun q => T q 0
  have hσ : ASDAdjoint.SmoothSection E S.adjoint σ :=
    original_smooth_scalar_tensor_section E S.adjoint T hT
  let L : (SU2Model →L[ℝ] SU2Model) →L[ℝ] C :=
    idColor.toLinearIsometry.toContinuousLinearMap.comp originalModelAdjointCoefficientRetraction
  let W := originalActualAdjointEndSection E e σ
  let tmAt (p : B × ℝ) := positiveTimeOrOne p.2
  let zAt (p : B × ℝ) : cyl := (p.1.val,tmAt p)
  let f₀ : B × ℝ → C := fun p => if 1 < p.2 then L (W (zAt p)) else 0
  have hCenter (y : B) (tm : Completion.PositiveTime) (ht : 1 < tm.val) :
      coeff y tm tm.val = read (point y tm) (T (point y tm) 0) := by
    have h := OriginalASDEndScalarHasItsLiteralTimeDerivatives.same_original_scalar_temporal_jets_are_the_exact_color_derivatives
      S hGeom hWeight e U hU hRegion T hT (y.val,tm) (hp y tm) ht
    exact h.2.1
  have hGerm (y : B) (tm : Completion.PositiveTime) (ht : 1 < tm.val) :
      (fun s => f₀ (y,s)) =ᶠ[𝓝 tm.val] coeff y tm := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 1 < s := hs
    have hPos : 0 < s := lt_trans zero_lt_one hs'
    change f₀ (y,s) = coeff y tm s
    simp only [f₀,zAt,tmAt,positiveTimeOrOne,ite_eq_left hs',dite_eq_left hPos,coeff]
    rfl
  have hVal (y : B) (tm : Completion.PositiveTime) (ht : 1 < tm.val) :
      f₀ (y,tm.val) = read (point y tm) (T (point y tm) 0) :=
    (hGerm y tm ht).self_of_nhds.trans (hCenter y tm ht)
  have hRead0 (q : P) : read q 0 = 0 := by
    let R : ASDAdjoint.Fiber E q →L[ℝ] C :=
      idColor.toLinearIsometry.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear E e q)
    have hR (x : ASDAdjoint.Fiber E q) : R x = read q x :=
      congrArg idColor (original_actual_adjoint_end_coefficient_linear_full_value E e q x)
    rw [← hR, map_zero]
  have hZero₀ (y : B) (t : ℝ) (ht : t ∉ Set.Icc a b) : f₀ (y,t) = 0 := by
    by_cases h : 1 < t
    · let tm : Completion.PositiveTime := ⟨t, lt_trans zero_lt_one h⟩
      change f₀ (y,tm.val) = 0
      rw [hVal y tm h,hOff y tm h ht,hRead0]
    · simp only [f₀,ite_eq_right h]
  run_tac liftM (recordBoundary "SAME_ORIGINAL_OFF_AXIS_COLOR_AND_SLAB_EXTERIOR_ZERO")
  let Ip := (𝓡 3).prod 𝓘(ℝ,ℝ)
  have hSmooth₀ : ContMDiff Ip 𝓘(ℝ,C) ∞ f₀ := by
    intro p
    by_cases h : 1 < p.2
    · have hpPos : 0 < p.2 := lt_trans zero_lt_one h
      have hTimeGerm : (Subtype.val ∘ tmAt : B × ℝ → ℝ) =ᶠ[𝓝 p] Prod.snd := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpPos)] with x hx
        have hx' : 0 < x.2 := hx
        change (positiveTimeOrOne x.2).val = x.2
        rw [positiveTimeOrOne,dite_eq_left hx']
      have htm : ContMDiffAt Ip 𝓘(ℝ,ℝ) ∞ tmAt p :=
        (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen tmAt p).mp
          (contMDiffAt_snd.congr_of_eventuallyEq hTimeGerm)
      have hBase : ContMDiffAt Ip (𝓡 3) ∞ (fun x : B × ℝ => x.1.val) p :=
        (contMDiff_subtype_val (I := 𝓡 3)
          (U := KnotHolonomy.Family.KnotComplement.complementOpen Kb)).contMDiffAt.comp p contMDiffAt_fst
      have hz : ContMDiffAt Ip Completion.ambientEndModel ∞ zAt p := hBase.prodMk htm
      have hW := original_actual_adjoint_endSection_smooth E S.adjoint e σ hσ (zAt p) (hp p.1 (tmAt p))
      have hL : ContMDiffAt 𝓘(ℝ,(SU2Model →L[ℝ] SU2Model)) 𝓘(ℝ,C) ∞ L (W (zAt p)) :=
        (L.contDiff : ContDiff ℝ ∞ L).contDiffAt.contMDiffAt
      have hLW : ContMDiffAt Ip 𝓘(ℝ,C) ∞ (fun x => L (W (zAt x))) p :=
        hL.comp p (hW.comp p hz)
      apply hLW.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with x hx
      have hx' : 1 < x.2 := hx
      exact ite_eq_left hx' 
    · have hpa : p.2 < a := (le_of_not_gt h).trans_lt ha
      apply (contMDiffAt_const (c := (0 : C))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hpa)] with x hx
      exact hZero₀ x.1 x.2 (fun hs => (not_le_of_gt hx) hs.1)
  run_tac liftM (recordBoundary "SAME_PHYSICAL_COLOR_SMOOTH_ACROSS_T_EQUALS_ONE")
  let f₁ := timeDeriv f₀
  let f₂ := timeDeriv f₁
  have hSmooth₁ : ContMDiff Ip 𝓘(ℝ,C) ∞ f₁ := smooth_timeDeriv (𝓡 3) f₀ hSmooth₀
  have hSmooth₂ : ContMDiff Ip 𝓘(ℝ,C) ∞ f₂ := smooth_timeDeriv (𝓡 3) f₁ hSmooth₁
  have hDeriv₀ (y : B) (t : ℝ) : HasDerivAt (fun s => f₀ (y,s)) (f₁ (y,t)) t :=
    ((smooth_time_slice (𝓡 3) f₀ hSmooth₀ y).differentiable (by simp) t).hasDerivAt
  have hDeriv₁ (y : B) (t : ℝ) : HasDerivAt (fun s => f₁ (y,s)) (f₂ (y,t)) t :=
    ((smooth_time_slice (𝓡 3) f₁ hSmooth₁ y).differentiable (by simp) t).hasDerivAt
  have hZero₁ : ∀ y t, t ∉ Set.Icc a b → f₁ (y,t) = 0 := timeDeriv_zero_off_slab hZero₀
  have hZero₂ : ∀ y t, t ∉ Set.Icc a b → f₂ (y,t) = 0 := timeDeriv_zero_off_slab hZero₁
  have hVal₁ (y : B) (tm : Completion.PositiveTime) (ht : 1 < tm.val) :
      f₁ (y,tm.val) = deriv (coeff y tm) tm.val := (hGerm y tm ht).deriv_eq
  have hVal₂ (y : B) (tm : Completion.PositiveTime) (ht : 1 < tm.val) :
      f₂ (y,tm.val) = deriv (deriv (coeff y tm)) tm.val := (hGerm y tm ht).deriv.deriv_eq
  run_tac liftM (recordBoundary "EXACT_FIRST_TWO_DERIVATIVES_AND_COMMON_EXTERIOR_ZERO")
  let f : Fin 3 → B × ℝ → C := ![f₀,f₁,f₂]
  have hSm (j : Fin 3) : StronglyMeasurable (f j) := by
    fin_cases j
    · exact hSmooth₀.continuous.stronglyMeasurable
    · exact hSmooth₁.continuous.stronglyMeasurable
    · exact hSmooth₂.continuous.stronglyMeasurable
  have hFzero (j : Fin 3) (y : B) (t : ℝ) (ht : t ∉ Set.Icc a b) : f j (y,t) = 0 := by
    fin_cases j
    · exact hZero₀ y t ht
    · exact hZero₁ y t ht
    · exact hZero₂ y t ht
  refine ⟨f,hSm,?_,?_,?_,hFzero,?_⟩
  · intro j y t
    fin_cases j
    · exact hDeriv₀ y t
    · exact hDeriv₁ y t
  · intro y
    exact hSmooth₂.continuous.comp (continuous_const.prodMk continuous_id)
  · intro j y t
    by_cases ht : t ∈ Set.Icc a b
    · have ht' : 1 < t := ha.trans_le ht.1
      let tm : Completion.PositiveTime := ⟨t,lt_trans zero_lt_one ht'⟩
      obtain ⟨h₀,h₁,h₂⟩ := hBound y tm ht
      fin_cases j
      · change ‖f₀ (y,tm.val)‖ ≤ M
        rw [hVal y tm ht']
        exact h₀
      · change ‖f₁ (y,tm.val)‖ ≤ M
        rw [hVal₁ y tm ht']
        exact h₁
      · change ‖f₂ (y,tm.val)‖ ≤ M
        rw [hVal₂ y tm ht']
        exact h₂
    · rw [hFzero j y t ht,norm_zero]
      exact hM
  · intro y tm ht
    exact ⟨hVal y tm ht,hVal₁ y tm ht,hVal₂ y tm ht⟩

run_cmd recordBoundary "SAME_THREE_ORIGINAL_TIME_PROFILES_WITH_SHARED_BOUND"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndCoreHasItsActualMeasurableTimeProfiles
