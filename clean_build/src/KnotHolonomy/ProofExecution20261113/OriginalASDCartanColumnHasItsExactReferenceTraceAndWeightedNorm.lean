import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1017:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_72cb3dee4c17_B1017_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped Bundle
set_option backward.isDefEq.respectTransparency false

private theorem step_first_smooth : ContDiff ℝ ∞ (deriv Real.smoothTransition) := by
  apply ContDiff.deriv'
  simpa using (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition)

private theorem step_second_smooth : ContDiff ℝ ∞ (deriv (deriv Real.smoothTransition)) := by
  apply ContDiff.deriv'
  simpa using step_first_smooth

private theorem step_derivatives :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ t, |deriv Real.smoothTransition t| ≤ B) ∧
      (∀ t, |deriv (deriv Real.smoothTransition) t| ≤ C) ∧
      (∀ t ∉ Icc (0 : ℝ) 1, deriv (deriv Real.smoothTransition) t = 0) := by
  have hgerm (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) :
      ∃ a : ℝ, (fun x : ℝ => Real.smoothTransition x) =ᶠ[𝓝 t] fun _ => a := by
    by_cases h : t < 0
    · exact ⟨0, (gt_mem_nhds h).mono fun _ hx => Real.smoothTransition.zero_of_nonpos hx.le⟩
    · have k : 1 < t := lt_of_not_ge (fun k => ht ⟨le_of_not_gt h,k⟩)
      exact ⟨1, (lt_mem_nhds k).mono fun _ hx => Real.smoothTransition.one_of_one_le hx.le⟩
  have hz₁ (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition t = 0 := by
    obtain ⟨a,ha⟩ := hgerm t ht
    exact ha.deriv_eq.trans (deriv_const _ _)
  have hz₂ (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) : deriv (deriv Real.smoothTransition) t = 0 := by
    have hN : ∀ᶠ x in 𝓝 t, x ∉ Icc (0 : ℝ) 1 := isClosed_Icc.isOpen_compl.mem_nhds ht
    have h : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := hN.mono hz₁
    exact h.deriv_eq.trans (deriv_const _ _)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (f := fun t => |deriv Real.smoothTransition t|)
    step_first_smooth.continuous.abs.continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (f := fun t => |deriv (deriv Real.smoothTransition) t|)
    step_second_smooth.continuous.abs.continuousOn
  refine ⟨max B 0,max C 0,le_max_right _ _,le_max_right _ _,?_,?_,hz₂⟩
  · intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hB ⟨t,ht,rfl⟩).trans (le_max_left _ _)
    · rw [hz₁ t ht, abs_zero]
      exact le_max_right _ _
  · intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hC ⟨t,ht,rfl⟩).trans (le_max_left _ _)
    · rw [hz₂ t ht, abs_zero]
      exact le_max_right _ _

private theorem euclidean_coordinates_norm_le {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (B : ℝ) (_hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) :
    ‖v‖ ≤ Real.sqrt ((Fintype.card ι : ℝ) * B^2) := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : ι, B^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs (v i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = _ := by simp

private theorem euclidean_coordinates_measurable {M ι : Type*} [MeasurableSpace M] [Fintype ι]
    (f : M → ι → ℝ) (hf : ∀ i, Measurable fun x => f x i) :
    Measurable (fun x => (WithLp.toLp 2 (f x) : EuclideanSpace ℝ ι)) :=
  (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp (Measurable.of_eval hf)

private theorem preferred_coordinates_on_open
    {P H F : Type*} {V : P → Type*}
    [TopologicalSpace P] [TopologicalSpace H] [ChartedSpace H P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [SecondCountableTopology (F →L[ℝ] F)]
    [∀ p, AddCommGroup (V p)] [∀ p, TopologicalSpace (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (R : Set P) (hR : IsOpen R) (s : ∀ p, V p)
    (hs : ContinuousOn (fun p => (⟨p,s p⟩ : TotalSpace F V)) R)
    (hframe : ∀ a : P,
      @Measurable P (F →L[ℝ] F) ‹MeasurableSpace P› (borel (F →L[ℝ] F))
        (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V a).symmL ℝ q))) :
    @Measurable P F ‹MeasurableSpace P› (borel F)
      (R.indicator fun q => (trivializationAt F V q).continuousLinearMapAt ℝ q (s q)) := by
  classical
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace (F →L[ℝ] F) := borel (F →L[ℝ] F)
  let : BorelSpace (F →L[ℝ] F) := ⟨rfl⟩
  let patches := CountableChartCover.patches (H := H) (F := F) (V := V)
  let U : ℕ → Set P
    | 0 => Rᶜ
    | n + 1 => R ∩ patches n
  let f := R.indicator fun q => (trivializationAt F V q).continuousLinearMapAt ℝ q (s q)
  have hcover (q : P) : ∃ n, q ∈ U n := by
    by_cases hq : q ∈ R
    · obtain ⟨n,hn⟩ := CountableChartCover.patches_cover (H := H) (F := F) (V := V) q
      exact ⟨n+1,hq,hn⟩
    · exact ⟨0,hq⟩
  have hU (n : ℕ) : MeasurableSet (U n) := by
    cases n with
    | zero => exact hR.measurableSet.compl
    | succ n => exact hR.measurableSet.inter (CountableChartCover.patches_measurable n)
  have hlocal (n : ℕ) : CountableBorelPatch.LocalMeasurable (U n) f := by
    cases n with
    | zero =>
      have he : (fun q : U 0 => f q.val) = fun _ => 0 := by
        funext q
        exact Set.indicator_of_notMem q.property _
      change Measurable (fun q : U 0 => f q.val)
      rw [he]
      exact measurable_const
    | succ n =>
      let Q := U (n+1)
      change Measurable (fun q : Q => f q.val)
      cases hc : CountableChartCover.centers (H := H) (F := F) (V := V) n with
      | none =>
        intro B hB
        have he : (fun q : Q => f q.val) ⁻¹' B = ∅ := by
          ext q
          have hp : q.val ∈ patches n := q.property.2
          simp [patches, CountableChartCover.patches, hc] at hp
        rw [he]
        exact MeasurableSet.empty
      | some a =>
        let E := trivializationAt F V a
        have hR' (q : Q) : q.val ∈ R := q.property.1
        have hE (q : Q) : q.val ∈ E.baseSet := by
          have hp : q.val ∈ patches n := q.property.2
          have ha : q.val ∈ (chartAt H a).source ∩ E.baseSet := by
            simpa only [patches,CountableChartCover.patches,hc,CountableChartCover.neighborhood,E] using hp
          exact ha.2
        have htotal : Continuous (fun q : Q => (⟨q.val,s q.val⟩ : TotalSpace F V)) :=
          hs.comp_continuous continuous_subtype_val hR'
        have hfixed : Continuous (fun q : Q => E.continuousLinearMapAt ℝ q.val (s q.val)) := by
          have he : (fun q : Q => E.continuousLinearMapAt ℝ q.val (s q.val)) =
              (fun q : Q => (E (⟨q.val,s q.val⟩ : TotalSpace F V)).2) := by
            funext q
            exact E.continuousLinearMapAt_apply_of_mem ℝ (hE q) (s q.val)
          rw [he]
          exact (E.continuousOn.comp_continuous htotal (fun q => E.mem_source.mpr (hE q))).snd
        have hop : Measurable (fun q : Q =>
            ((trivializationAt F V q.val).continuousLinearMapAt ℝ q.val).comp
              (E.symmL ℝ q.val)) := (hframe a).comp measurable_subtype_coe
        have hm := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F)).continuous.measurable.comp
          (hop.prodMk hfixed.measurable)
        convert hm using 1
        funext q
        change f q.val = ((trivializationAt F V q.val).continuousLinearMapAt ℝ q.val)
          (E.symmL ℝ q.val (E.continuousLinearMapAt ℝ q.val (s q.val)))
        rw [E.symmL_continuousLinearMapAt (hE q)]
        exact Set.indicator_of_mem (hR' q) _
  exact CountableBorelPatch.patch_measurable U hcover hU (fun _ => f) hlocal

run_cmd recordBoundary "PREFERRED_COORDINATES_AND_PROFILE_DECLS_DONE"

private theorem cutoff_differential_zero {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (χ : M → ℝ) {q : M} (hq : q ∉ tsupport χ) : mvfderiv (𝓡 4) χ q = 0 := by
  have h : χ =ᶠ[𝓝 q] (0 : M → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hq
  rw [original_mvfderiv_eq_of_scalar_germ h]
  exact mvfderiv_const (0 : ℝ) (x := q)

private theorem parallel_cutoff_delta_trace
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (R : Set (ASDGeometry.Complement G)) (hR : IsOpen R)
      (χ : ASDGeometry.Complement G → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ),
      tsupport χ ⊆ R →
      ∀ (ζ c : ASDAdjoint.CovariantTensor E 0),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) R →
      (∀ q ∈ R, ∀ i : Fin 4,
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val ζ 1 q
          ![CovariantSobolev.tangentFrame q i] = 0) →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c →
      (∀ q v, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 1 q ![v] =
        mvfderiv (𝓡 4) χ q v • ζ q 0) →
      (∀ q ∈ R, scalarNativeDeltaCore E J g A D c q 0 = originalRealScalarLaplacian g χ hχ q • ζ q 0) ∧
      (∀ q ∉ R, scalarNativeDeltaCore E J g A D c q 0 = 0) := by
  classical
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro g A D R hR χ hχ hSupp ζ c hζ hPar hc hFirst
  have hNativeFirst (T : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G)
      (v : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q ![v] =
        D.val (fun p => T p 0) q v := by
    have h : (![v] : Fin 1 → TangentSpace (𝓡 4) q) = fun _ => v := by
      funext i
      fin_cases i
      rfl
    rw [h]
    exact original_adjoint_scalar_first_native_jet_value E J g D.val T q v
  have hParZero (q : ASDGeometry.Complement G) (hq : q ∈ R) : D.val (fun p => ζ p 0) q = 0 := by
    let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      (CovariantSobolev.tangentCoordinates q).symm.toLinearEquiv
    apply ContinuousLinearMap.coe_injective
    apply basis.ext
    intro i
    change D.val (fun p => ζ p 0) q (CovariantSobolev.tangentFrame q i) = 0
    exact (hNativeFirst ζ q _).symm.trans (hPar q hq i)
  have dχRead (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
      D.val (fun p => c p 0) q v = mvfderiv (𝓡 4) χ q v • ζ q 0 :=
    (hNativeFirst c q v).symm.trans (hFirst q v)
  have hSecond (q : ASDGeometry.Complement G) (v w : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 q ![v,w] =
        if q ∈ R then originalRealScalarJet g χ hχ 2 q ![v,w] • ζ q 0 else 0 := by
    obtain ⟨X,hX,hXq⟩ := original_global_smooth_vector_field_with_value q v
    obtain ⟨Y,hY,hYq⟩ := original_global_smooth_vector_field_with_value q w
    rw [← hXq,← hYq,original_adjoint_scalar_second_jet_native_value E J g A D c hc X Y hX hY]
    let ψ := fun p => mvfderiv (𝓡 4) χ p (Y p)
    have hψ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ :=
      original_native_scalar_directional_derivative_smooth χ hχ Y hY
    have hInner := original_native_scalar_covariant_directional_section_smooth E J g A D c hc Y hY
    rw [dχRead q (CovariantSobolev.leviCivitaFormula g Y X q)]
    by_cases hq : q ∈ R
    · rw [ite_eq_left hq,original_real_second_scalar_jet_eq_native_hessian g χ hχ X Y hX hY]
      have hζq := (hζ q hq).contMDiffAt (hR.mem_nhds hq)
      have hψζ := (hψ q).smul_section hζq
      have hEq : ∀ᶠ p in 𝓝 q, D.val (fun x => c x 0) p (Y p) = ψ p • ζ p 0 :=
        Eventually.of_forall fun p => dχRead p (Y p)
      have hd := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hInner q |>.mdifferentiableAt (by simp)) (hψζ.mdifferentiableAt (by simp)) univ_mem hEq
      rw [hd]
      have hL := D.val.isCovariantDerivativeOnUniv.leibniz (σ := fun p => ζ p 0) (g := ψ)
        (hζq.mdifferentiableAt (by simp)) ((hψ q).mdifferentiableAt (by simp))
      rw [hL,hParZero q hq]
      change (ψ q • (0 : TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q)) (X q) +
        mvfderiv (𝓡 4) ψ q (X q) • ζ q 0 - _ = _
      have hZV : (ψ q • (0 : TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q)) (X q) = 0 := by
        change ψ q • (0 : ASDAdjoint.Fiber E q) = 0
        exact smul_zero (ψ q)
      rw [hZV,zero_add]
      simp only [originalNativeScalarHessian,sub_smul,ψ]
    · rw [ite_eq_right hq,cutoff_differential_zero χ (fun h => hq (hSupp h)),zero_apply,zero_smul,sub_zero]
      have hOutside : ∀ᶠ p in 𝓝 q, p ∉ tsupport χ :=
        isClosed_closure.isOpen_compl.mem_nhds (fun h => hq (hSupp h))
      have hEq : ∀ᶠ p in 𝓝 q, D.val (fun x => c x 0) p (Y p) = (0 : ASDAdjoint.Section E) p := by
        filter_upwards [hOutside] with p hp
        rw [dχRead,cutoff_differential_zero χ hp,zero_apply,zero_smul]
        rfl
      have hZero : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel))
          (fun p => (⟨p,(0 : ASDAdjoint.Section E) p⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
        mdifferentiableAt_zeroSection ℝ (ASDAdjoint.Fiber E)
      have hd := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hInner q |>.mdifferentiableAt (by simp)) hZero univ_mem hEq
      rw [hd,D.val.isCovariantDerivativeOnUniv.zero,zero_apply]
  have hTrace (q : ASDGeometry.Complement G) : scalarNativeDeltaCore E J g A D c q 0 =
      -(∑ i : Fin 4, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 q
        ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = _
    exact congrArg Neg.neg (original_scalar_second_jet_trace E J g A D c hc q).symm
  refine ⟨?_,?_⟩
  · intro q hq
    rw [hTrace]
    simp_rw [hSecond,ite_eq_left hq]
    rw [← Finset.sum_smul,← neg_smul]
    rfl
  · intro q hq
    rw [hTrace]
    simp_rw [hSecond,ite_eq_right hq]
    simp

run_cmd recordBoundary "SAME_NATIVE_CUTOFF_TRACE_DECL_DONE"

theorem same_original_cartan_time_cutoff_has_its_actual_reference_laplacian_and_bounds :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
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
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let G := S.completion;
  let cyl := UnitS3 × Completion.PositiveTime;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let off := fun e z => endMap e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
      (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∃ χ : P → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧ tsupport χ ⊆ region false ∧
      (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
        χ (ASDGeometry.endPoint G false z hz) = Real.smoothTransition (z.2.val-2)) ∧
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
        let b := ASDDomains.coefficientBasis;
        let μ := S.measure;
        let cR := fun q : P => χ q • ζ q;
        let Δref := scalarNativeDeltaCore S.bundle S.adjoint g S.reference.val.val S.nativeAdjoint;
        CovariantSobolev.SmoothTensor ad cR ∧
        MemLp (CovariantSobolev.weightedJet ad g S.nativeAdjoint.val b (fun _ => 1) cR 0) ∞ μ ∧
        MemLp (CovariantSobolev.weightedJet ad g S.nativeAdjoint.val b (fun _ => 1) cR 1) ∞ μ ∧
        (∀ q ∉ region false, Δref cR q 0 = 0) ∧
        (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
          let q := ASDGeometry.endPoint G false z hz;
          Δref cR q 0 = (-deriv (deriv Real.smoothTransition) (z.2.val-2)) • ζ q 0) ∧
        MemLp (CovariantWeakSobolev.weightedTensor ad g b (fun q => (S.weight q)⁻¹)
          (Δref cR)) 2 μ := by
  classical
  intro K disk ν omega S hGeom hWt P
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let : SecondCountableTopology (Completion.Ambient disk) := S.completion.ambientSecondCountable
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames G cyl endMap g ad off
    region r hOpen hDisj hRegion hTime
  obtain ⟨Λ,_,hAmbient,hCut,_,_,_,hCartan⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region r hOpen hDisj hRegion hTime
  let R := region false
  have hR : IsOpen R := hOpen false
  let χ : P → ℝ := fun q => Λ false 2 q.val
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ := (hCut false 2 (by norm_num)).1
  have hSupp : tsupport χ ⊆ R := (hCut false 2 (by norm_num)).2.1
  have hBounds (q : P) : 0 ≤ χ q ∧ χ q ≤ 1 := (hCut false 2 (by norm_num)).2.2.1 q
  have hχVal (z : cyl) (hz : off false z) (_ht : 1 < z.2.val) :
      χ (ASDGeometry.endPoint G false z hz) = Real.smoothTransition (z.2.val-2) :=
    (hAmbient false 2 (by norm_num)).2.1 z
  refine ⟨χ,hχ,hSupp,hχVal,?_⟩
  intro ζ hζ hPar hUnit b μ cR Δref
  obtain ⟨hc,_,_,hFirst⟩ := hCartan ζ hζ hPar
  obtain ⟨hTrace,hOutside⟩ := parallel_cutoff_delta_trace S.bundle S.adjoint g S.reference.val.val
    S.nativeAdjoint R hR χ hχ hSupp ζ cR hζ hPar hc hFirst
  let η (t : ℝ) := Real.smoothTransition (t-2)
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hηDD (t : ℝ) : deriv (deriv η) t = deriv (deriv Real.smoothTransition) (t-2) := by
    have hEq : deriv η = fun t => deriv Real.smoothTransition (t-2) := by
      funext x
      exact deriv_comp_sub_const Real.smoothTransition 2 x
    rw [hEq,deriv_comp_sub_const]
  have hExact (z : cyl) (hz : off false z) (ht : 1 < z.2.val) :
      Δref cR (ASDGeometry.endPoint G false z hz) 0 =
        (-deriv (deriv Real.smoothTransition) (z.2.val-2)) • ζ (ASDGeometry.endPoint G false z hz) 0 := by
    rw [hTrace _ ((hRegion false _).mpr ⟨z,hz,ht,rfl⟩)]
    have hl := (OriginalASDEndTimeProfileHasItsExactProductHessian.actual_end_time_profile_has_its_native_product_hessian_and_negative_trace
      S hGeom false R hR (hRegion false) χ hχ η hη hχVal z hz ht).2
    rw [hl,hηDD]
  let m := Module.finrank ℝ ad
  let I₀ := (Fin 0 → Fin 4) × Fin m
  let I₁ := (Fin 1 → Fin 4) × Fin m
  let coeff := fun q : P => originalModelCFCCoefficientEquiv m b
    ((R.indicator fun x => (trivializationAt ad AdjV x).continuousLinearMapAt ℝ x (ζ x 0)) q)
  let first := fun q i => mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame g q i)
  let : MeasurableSpace ad := borel ad
  let : BorelSpace ad := ⟨rfl⟩
  have hCoeffM : Measurable coeff :=
    (originalModelCFCCoefficientEquiv m b).continuous.measurable.comp
      (preferred_coordinates_on_open (H := Model 4) R hR (fun q => ζ q 0)
        hζ.continuousOn (fun a => (hFrames a).1))
  have hFirstM : Measurable first :=
    original_actual_preferred_scalar_differential_coefficients_measurable g
      (fun a => (hFrames a).2.2.2) χ hχ
  have hCoordMeas (i : Fin m) : Measurable (fun q => coeff q i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ))).measurable.comp hCoeffM
  have hCoeff (q : P) (hq : q ∈ R) :
      CFCMetricReadout.originalFiberIsometry ad q b (ζ q 0) = coeff q := by
    rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC S.bundle S.adjoint m b q]
    change _ = originalModelCFCCoefficientEquiv m b
      ((R.indicator fun x => (trivializationAt ad AdjV x).continuousLinearMapAt ℝ x (ζ x 0)) q)
    rw [Set.indicator_of_mem hq]
    rw [CovariantSobolev.fiberCoordinates, Trivialization.coe_continuousLinearEquivAt_eq]
  have hCoord (q : P) (hq : q ∈ R) (s : ℝ) (i : Fin m) :
      CovariantSobolev.metricFiberCoefficient ad b q (s • ζ q 0) i = s * coeff q i := by
    have h := (CFCMetricReadout.originalFiberIsometry ad q b).map_smul s (ζ q 0)
    rw [hCoeff q hq] at h
    exact congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h
  have hCoordNorm (q : P) (i : Fin m) : |coeff q i| ≤ 1 := by
    refine (PiLp.norm_apply_le (coeff q) i).trans ?_
    by_cases hq : q ∈ R
    · rw [← hCoeff q hq,(CFCMetricReadout.originalFiberIsometry ad q b).norm_map,hUnit q hq]
    · change ‖originalModelCFCCoefficientEquiv m b
        ((R.indicator fun x => (trivializationAt ad AdjV x).continuousLinearMapAt ℝ x (ζ x 0)) q)‖ ≤ 1
      rw [Set.indicator_of_notMem hq,map_zero,norm_zero]
      norm_num
  have hCutZero (q : P) (hq : q ∉ R) : χ q = 0 :=
    notMem_support.mp (fun hs => hq (hSupp (subset_tsupport _ hs)))
  have hFirstZero (q : P) (hq : q ∉ R) (i : Fin 4) : first q i = 0 := by
    change mvfderiv (𝓡 4) χ q _ = _
    rw [cutoff_differential_zero χ (fun hs => hq (hSupp hs)),zero_apply]
  let V₀ : P → EuclideanSpace ℝ I₀ := fun q => WithLp.toLp 2 fun i => χ q * coeff q i.2
  let V₁ : P → EuclideanSpace ℝ I₁ := fun q => WithLp.toLp 2 fun i => first q (i.1 0) * coeff q i.2
  have hV₀ : CovariantSobolev.weightedJet ad g S.nativeAdjoint.val b (fun _ => 1) cR 0 = V₀ := by
    rw [original_zero_weighted_jet_eq_weighted_tensor S.bundle S.adjoint g S.reference.val.val S.nativeAdjoint cR]
    funext q
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient ad b q
      (cR q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 = χ q * coeff q i.2
    have hEq : cR q (fun j => CovariantSobolev.metricFrame g q (i.1 j)) = χ q • ζ q 0 :=
      congrArg (cR q) (Subsingleton.elim _ _)
    rw [one_mul,hEq]
    by_cases hq : q ∈ R
    · exact hCoord q hq (χ q) i.2
    · rw [hCutZero q hq]
      simp [CovariantSobolev.metricFiberCoefficient]
  have hV₁ : CovariantSobolev.weightedJet ad g S.nativeAdjoint.val b (fun _ => 1) cR 1 = V₁ := by
    funext q
    apply PiLp.ext
    intro i
    change (Fin 1 → Fin 4) × Fin m at i
    change 1 * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g S.nativeAdjoint.val cR 1 q
        (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 = first q (i.1 0) * coeff q i.2
    have he : (fun j : Fin 1 => CovariantSobolev.metricFrame g q (i.1 j)) =
        ![CovariantSobolev.metricFrame g q (i.1 0)] := by
      funext j
      fin_cases j
      rfl
    have hJet : CovariantSobolev.jetAt ad g S.nativeAdjoint.val cR 1 q
        (fun j => CovariantSobolev.metricFrame g q (i.1 j)) = first q (i.1 0) • ζ q 0 :=
      (congrArg (CovariantSobolev.jetAt ad g S.nativeAdjoint.val cR 1 q) he).trans
        (hFirst q (CovariantSobolev.metricFrame g q (i.1 0)))
    rw [one_mul]
    refine (congrArg (fun v => CovariantSobolev.metricFiberCoefficient ad b q v i.2) hJet).trans ?_
    by_cases hq : q ∈ R
    · exact hCoord q hq _ i.2
    · rw [hFirstZero q hq]
      simp [CovariantSobolev.metricFiberCoefficient]
  obtain ⟨B,C,hB,hC,hStep1,hStep2,hStepSupp⟩ := step_derivatives
  have hFirstBound (q : P) (i : Fin 4) : |first q i| ≤ B := by
    by_cases hq : q ∈ R
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
      let y := ASDGeometry.endPoint G false z hz
      let v := CovariantSobolev.metricFrame g y i
      have hv : g.tensor y v v ≤ 1 := (original_preferred_metric_frame_has_native_unit_length g y i).le
      obtain ⟨w,hw,hwBound⟩ := original_actual_end_native_unit_vector_has_unit_time_lift
        G ν S.metricData hGeom.metric false z ht hz v hv
      have hd := (hCut false 2 (by norm_num)).2.2.2.2.2 z hz ht w
      change mvfderiv (𝓡 4) χ y (ASDGeometry.endVector G false z hz w) = _ at hd
      rw [hw] at hd
      change |mvfderiv (𝓡 4) χ y v| ≤ B
      rw [hd,abs_mul]
      exact (mul_le_mul (hStep1 _) hwBound (abs_nonneg _) hB).trans_eq (mul_one B)
    · rw [hFirstZero q hq i,abs_zero]
      exact hB
  refine ⟨hc,?_,?_,hOutside,hExact,?_⟩
  · rw [hV₀]
    have hm : Measurable V₀ := euclidean_coordinates_measurable _ fun i =>
      hχ.continuous.measurable.mul (hCoordMeas i.2)
    apply memLp_top_of_bound hm.aestronglyMeasurable (Real.sqrt ((Fintype.card I₀ : ℝ) * 1^2))
    apply Eventually.of_forall
    intro q
    apply euclidean_coordinates_norm_le (V₀ q) 1 zero_le_one
    intro i
    change |χ q * coeff q i.2| ≤ 1
    rw [abs_mul,abs_of_nonneg (hBounds q).1]
    exact (mul_le_mul (hBounds q).2 (hCoordNorm q i.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [hV₁]
    have hm : Measurable V₁ := euclidean_coordinates_measurable _ fun i =>
      ((measurable_pi_apply _).comp hFirstM).mul (hCoordMeas i.2)
    apply memLp_top_of_bound hm.aestronglyMeasurable (Real.sqrt ((Fintype.card I₁ : ℝ) * B^2))
    apply Eventually.of_forall
    intro q
    apply euclidean_coordinates_norm_le (V₁ q) B hB
    intro i
    change |first q (i.1 0) * coeff q i.2| ≤ B
    rw [abs_mul]
    exact (mul_le_mul (hFirstBound q _) (hCoordNorm q _) (abs_nonneg _) hB).trans_eq (mul_one B)
  · obtain ⟨Evol,_,hRead,_,hMassEq,M,hM,hMassBound⟩ :=
      OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
        S hGeom region r hOpen hRegion hTime
    have hTimeCont : Continuous (fun q : R => r false q.val) := by
      have he : (fun q : R => r false q.val) = fun q : R => ((Evol false).symm q).2.val := by
        funext q
        simpa only [Homeomorph.apply_symm_apply] using hRead false ((Evol false).symm q)
      rw [he]
      exact (continuous_subtype_val.comp continuous_snd).comp (Evol false).symm.continuous
    let shell : Set P := {q | q ∈ R ∧ r false q ∈ Icc 2 3}
    have hShellMeas : MeasurableSet shell := by
      have he : (Subtype.val : R → P) '' {q : R | r false q.val ∈ Icc 2 3} = shell := by
        ext q
        constructor
        · rintro ⟨p,hp,rfl⟩
          exact ⟨p.property,hp⟩
        · intro h
          exact ⟨⟨q,h.1⟩,h.2,rfl⟩
      rw [← he]
      exact hR.measurableSet.subtype_image (hTimeCont.measurable measurableSet_Icc)
    have hShellMass : μ shell < ⊤ := by
      have h23 := hMassEq false 2 3 (by norm_num) (by norm_num)
      have h34 := hMassEq false 3 4 (by norm_num) (by norm_num)
      rw [Real.volume_Icc,show (3 : ℝ)-2 = 1 by norm_num, ENNReal.ofReal_one,mul_one] at h23
      rw [Real.volume_Icc,show (4 : ℝ)-3 = 1 by norm_num, ENNReal.ofReal_one,mul_one] at h34
      have hBound34 : μ {q | q ∈ R ∧ r false q ∈ Icc 3 4} ≤ M := by
        simpa [R] using hMassBound false 0
      change μ {q | q ∈ region false ∧ r false q ∈ Icc 2 3} < ⊤
      rw [h23,← h34]
      exact hBound34.trans_lt hM
    have hWtSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hWt.1.1
    have hδ : 0 < S.delta false := hWt.1.2.2.1 false rfl
    let dd := fun t : ℝ => -deriv (deriv Real.smoothTransition) (t-2)
    let a := fun q : P => (S.weight q)⁻¹ * R.indicator (dd ∘ r false) q
    have hdd : Continuous dd :=
      (step_second_smooth.continuous.comp (continuous_id.sub continuous_const)).neg
    have hStepMeas : Measurable (R.indicator (dd ∘ r false)) := by
      apply measurable_of_restrict_of_restrict_compl hR.measurableSet
      · have hEq : R.domRestrict (R.indicator (dd ∘ r false)) = fun q : R => dd (r false q.val) := by
          funext q
          exact Set.indicator_of_mem q.property _
        rw [hEq]
        exact hdd.measurable.comp hTimeCont.measurable
      · have hEq : (fun q : ↥(Rᶜ) => R.indicator (dd ∘ r false) q.val) = fun _ => 0 := by
          funext q
          exact Set.indicator_of_notMem q.property _
        change Measurable (fun q : ↥(Rᶜ) => R.indicator (dd ∘ r false) q.val)
        rw [hEq]
        exact measurable_const
    have haMeas : Measurable a := hWtSmooth.continuous.measurable.inv.mul hStepMeas
    let V₂ : P → EuclideanSpace ℝ I₀ := fun q => WithLp.toLp 2 fun i => a q * coeff q i.2
    have hV₂ : CovariantWeakSobolev.weightedTensor ad g b (fun q => (S.weight q)⁻¹)
        (Δref cR) = V₂ := by
      funext q
      apply PiLp.ext
      intro i
      change (S.weight q)⁻¹ * CovariantSobolev.metricFiberCoefficient ad b q
        (Δref cR q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 = a q * coeff q i.2
      have he : Δref cR q (fun j => CovariantSobolev.metricFrame g q (i.1 j)) = Δref cR q 0 :=
        congrArg (Δref cR q) (Subsingleton.elim _ _)
      rw [he]
      change _ = ((S.weight q)⁻¹ * R.indicator (dd ∘ r false) q) * coeff q i.2
      by_cases hq : q ∈ R
      · rw [Set.indicator_of_mem hq]
        obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
        rw [hExact z hz ht, hCoord _ hq]
        change _ = ((S.weight _)⁻¹ * dd (r false (ASDGeometry.endPoint G false z hz))) * _
        rw [hTime false z hz ht]
        exact (mul_assoc _ _ _).symm
      · rw [hOutside q hq,Set.indicator_of_notMem hq]
        simp [CovariantSobolev.metricFiberCoefficient]
    rw [hV₂]
    have hV₂Meas : Measurable V₂ := euclidean_coordinates_measurable _ fun i =>
      haMeas.mul (hCoordMeas i.2)
    have hOffShell (q : P) (hq : q ∉ shell) : V₂ q = 0 := by
      have ha : a q = 0 := by
        by_cases hqR : q ∈ R
        · have hi : r false q - 2 ∉ Icc (0 : ℝ) 1 := by
            intro h
            exact hq ⟨hqR, by constructor <;> linarith [h.1,h.2]⟩
          simp [a, dd, Set.indicator_of_mem hqR, hStepSupp _ hi]
        · simp [a, Set.indicator_of_notMem hqR]
      apply PiLp.ext
      intro i
      change a q * coeff q i.2 = 0
      rw [ha,zero_mul]
    clear hV₂
    have hBound (q : P) (hq : q ∈ shell) : |a q| ≤ Real.exp (3 * S.delta false) * C := by
      have hqR : q ∈ R := hq.1
      have htU : r false q ≤ 3 := hq.2.2
      obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hqR
      have hω := hWt.1.2.2.2 false z ht hz
      rw [ite_eq_left rfl] at hω
      rw [hTime false z hz ht] at htU
      change |(S.weight (ASDGeometry.endPoint G false z hz))⁻¹ *
        R.indicator (dd ∘ r false) (ASDGeometry.endPoint G false z hz)| ≤ _
      rw [Set.indicator_of_mem hqR, hω, ← Real.exp_neg, neg_mul, neg_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul _ _ (abs_nonneg _) (Real.exp_nonneg _)
      · apply Real.exp_le_exp.mpr
        rw [mul_comm 3]
        exact mul_le_mul_of_nonneg_left htU hδ.le
      · change |-deriv (deriv Real.smoothTransition) (r false (ASDGeometry.endPoint G false z hz) - 2)| ≤ C
        rw [abs_neg]
        exact hStep2 _
    let L := Real.exp (3 * S.delta false) * C
    have hL : 0 ≤ L := mul_nonneg (Real.exp_nonneg _) hC
    let : IsFiniteMeasure (μ.restrict shell) := ⟨by simpa only [Measure.restrict_apply_univ] using hShellMass⟩
    have hRestr : MemLp V₂ 2 (μ.restrict shell) := by
      apply MemLp.of_bound hV₂Meas.aestronglyMeasurable (Real.sqrt ((Fintype.card I₀ : ℝ) * L^2))
      filter_upwards [ae_restrict_mem hShellMeas] with q hq
      apply euclidean_coordinates_norm_le (V₂ q) L hL
      intro i
      change |a q * coeff q i.2| ≤ L
      rw [abs_mul]
      exact (mul_le_mul (hBound q hq) (hCoordNorm q i.2) (abs_nonneg _) hL).trans_eq (mul_one L)
    have hInd : shell.indicator V₂ = V₂ := by
      funext q
      by_cases hq : q ∈ shell
      · exact Set.indicator_of_mem hq _
      · exact (Set.indicator_of_notMem hq _).trans (hOffShell q hq).symm
    rw [← hInd,memLp_indicator_iff_restrict hShellMeas]
    exact hRestr

run_cmd recordBoundary "ACTUAL_CARTAN_TRACE_AND_WEIGHTED_BOUNDS_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm
