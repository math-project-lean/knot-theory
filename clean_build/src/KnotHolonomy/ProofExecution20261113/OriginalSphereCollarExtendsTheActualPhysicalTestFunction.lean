import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereCollarExtendsTheActualPhysicalTestFunction

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B966:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f8020ec2bbed_B966_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B966" then
    IO.FS.withFile "B966_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open S4StereographicMetric (E4 basis)

private theorem inverse_extension {U V : Set E4} (hV : IsOpen V)
    (F J : E4 → E4) (φ v : E4 → ℝ)
    (hF : ContinuousOn F U) (hJ : ContDiffOn ℝ ∞ J V)
    (hMap : MapsTo F U V) (hLeft : ∀ z ∈ U, J (F z) = z)
    (hRight : ∀ x ∈ V, F (J x) = x)
    (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) (hSupp : tsupport φ ⊆ U)
    (hIn : EqOn v (φ ∘ J) V) (hOut : ∀ x ∉ V, v x = 0) :
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v = F '' tsupport φ ∧
      EqOn (v ∘ F) φ U := by
  have hRead : EqOn (v ∘ F) φ U := by
    intro z hz
    exact (hIn (hMap hz)).trans (congrArg φ (hLeft z hz))
  have hImage : F '' tsupport φ ⊆ V := by
    rintro x ⟨z, hz, rfl⟩
    exact hMap (hSupp hz)
  have hImageCompact : IsCompact (F '' tsupport φ) :=
    hK.image_of_continuousOn (hF.mono hSupp)
  have hSupportEq : Function.support v = F '' Function.support φ := by
    ext x
    constructor
    · intro hx
      have hxV : x ∈ V := Classical.byContradiction (fun h => hx (hOut x h))
      exact ⟨J x, fun h => hx ((hIn hxV).trans h), hRight x hxV⟩
    · rintro ⟨z, hz, rfl⟩
      intro h
      exact hz ((hRead (hSupp (subset_closure hz))).symm.trans h)
  have hTopSupport : tsupport v = F '' tsupport φ := by
    change closure (Function.support v) = _
    rw [hSupportEq]
    apply le_antisymm
    · exact closure_minimal (Set.image_mono subset_closure) hImageCompact.isClosed
    · exact (hF.mono hSupp).image_closure
  have hCompact : HasCompactSupport v := by
    change IsCompact (tsupport v)
    rw [hTopSupport]
    exact hImageCompact
  have hOn : ContDiffOn ℝ ∞ v V := (hφ.comp_contDiffOn hJ).congr (fun _ hx => hIn hx)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), hCompact, hTopSupport, hRead⟩
  by_cases hx : x ∈ V
  · exact hOn.contDiffAt (hV.mem_nhds hx)
  · have hx' : x ∈ (F '' tsupport φ)ᶜ := fun h => hx (hImage h)
    have hNear : v =ᶠ[𝓝 x] (fun _ => 0) := by
      have hN : ∀ᶠ y in 𝓝 x, y ∉ F '' tsupport φ := hImageCompact.isClosed.isOpen_compl.mem_nhds hx'
      filter_upwards [hN] with y hy
      exact image_eq_zero_of_notMem_tsupport (by simpa only [hTopSupport] using hy)
    exact contDiffAt_const.congr_of_eventuallyEq hNear

run_cmd recordBoundary "ACTUAL_COMPACT_ZERO_EXTENSION_AND_EXACT_AMBIENT_SUPPORT"
private def directional (u : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ u x (basis i)

private theorem directional_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (directional u i) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hu.fderiv_right (by simp))

private theorem directional_compactSupport {u : E4 → ℝ} (hu : HasCompactSupport u)
    (i : Fin 4) : HasCompactSupport (directional u i) :=
  HasCompactSupport.fderiv_apply ℝ hu (basis i)

private theorem chart_divergence_rank_one (f : E4 → ℝ) (i : Fin 4) (x : E4)
    (hf : DifferentiableAt ℝ f x) :
    (∑ k : Fin 4,
      inner ℝ (fderiv ℝ (fun y : E4 => f y • basis i) x (basis k)) (basis k)) =
      directional f i x := by
  have hOrthonormal : Orthonormal ℝ basis := EuclideanSpace.orthonormal_single
  have hBasis (k : Fin 4) :
      inner ℝ (basis i) (basis k) = (if k = i then 1 else 0) := by
    simpa only [eq_comm] using (orthonormal_iff_ite.mp hOrthonormal) i k
  simp [fderiv_smul_const hf, real_inner_smul_left, hBasis, mul_ite, directional]



private theorem first_directional_green (g φ : E4 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) (hφCompact : HasCompactSupport φ)
    (i : Fin 4) :
    (∫ x : E4, g x * directional φ i x) = -(∫ x : E4, φ x * directional g i x) := by
  let f : E4 → ℝ := fun x => g x * φ x
  let W : E4 → E4 := fun x => f x • basis i
  have hf : ContDiff ℝ ∞ f := hg.mul hφ
  have hfCompact : HasCompactSupport f := hφCompact.mul_left
  have hW : ContDiff ℝ 1 W := (hf.smul_const (basis i)).of_le (by simp)
  have hWCompact : HasCompactSupport W := hfCompact.smul_right
  have hDiv :=
    S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
      W hW hWCompact
  have hLeft : Integrable (fun x : E4 => g x * directional φ i x) volume :=
    (hg.continuous.mul (directional_smooth hφ i).continuous).integrable_of_hasCompactSupport
      (directional_compactSupport hφCompact i).mul_left
  have hRight : Integrable (fun x : E4 => φ x * directional g i x) volume :=
    (hφ.continuous.mul (directional_smooth hg i).continuous).integrable_of_hasCompactSupport
      hφCompact.mul_right
  have hZero : (∫ x : E4, g x * directional φ i x + φ x * directional g i x) = 0 := by
    calc
      _ = (∫ x : E4, directional f i x) := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        have hg' : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
        have hφ' : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
        simp [directional, f, fderiv_fun_mul hg' hφ', smul_eq_mul]
      _ = (∫ x : E4, ∑ k : Fin 4, inner ℝ (fderiv ℝ W x (basis k)) (basis k)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          (chart_divergence_rank_one f i x (hf.differentiable (by simp) x)).symm
      _ = 0 := hDiv
  rw [integral_add hLeft hRight] at hZero
  linarith


private theorem directional_green_on_ball (v ψ : E4 → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hsB : tsupport ψ ⊆ Metric.ball (0 : E4) 1) (i : Fin 4) :
    (∫ x, directional v i x * ψ x ∂((volume : Measure E4).restrict (Metric.ball 0 1))) =
      -(∫ x, v x * directional ψ i x ∂((volume : Measure E4).restrict (Metric.ball 0 1))) := by
  have hψ' : tsupport (directional ψ i) ⊆ Metric.ball (0 : E4) 1 :=
    (tsupport_fderiv_apply_subset ℝ (basis i)).trans hsB
  have hOne : (∫ x in Metric.ball (0 : E4) 1, directional v i x * ψ x) =
      ∫ x : E4, directional v i x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hsB hy)), mul_zero]
  have hTwo : (∫ x in Metric.ball (0 : E4) 1, v x * directional ψ i x) =
      ∫ x : E4, v x * directional ψ i x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hψ' hy)), mul_zero]
  rw [hOne, hTwo, first_directional_green v ψ hv hψ hs]
  simp only [neg_neg, mul_comm]

run_cmd recordBoundary "ACTUAL_PHYSICAL_BALL_INTEGRATION_BY_PARTS"

set_option linter.unusedTactic false in
theorem the_actual_normal_inverse_chart_extends_its_compact_physical_test :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let B := Metric.ball (0 : E4) 1;
  let V := fun O : E4 ≃ₗᵢ[ℝ] E4 => {x : E4 | 0 < inner ℝ x (O (b n))};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let J := fun (O : E4 ≃ₗᵢ[ℝ] E4) (x : E4) =>
    tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b n;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let L := Lp ℝ 2 μ;
  let T := PiLp 2 (fun _ : Fin 5 => L);
  let d := fun (u : E4 → ℝ) (i : Fin 4) (z : E4) => fderiv ℝ u z (b i);
  let W := fun (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, g i x * ψ x ∂μ) = -(∫ x : E4, u x * d ψ i x ∂μ);
  ∀ r : ℝ, 0 < r → Metric.closedBall (0 : E4) r ⊆ U →
    let Q := Metric.ball (0 : E4) r;
    let P := Q ∩ {z : E4 | 0 < t z};
    ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (φ : E4 → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      let v := fun x : E4 => if x ∈ V O then φ (J O x) else 0;
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v = F O '' tsupport φ ∧
      (∀ x ∈ B, x ∉ F O '' P → v x = 0 ∧ ∀ i : Fin 4, d v i x = 0) ∧
      EqOn (v ∘ F O) φ U ∧ (∀ i : Fin 4, EqOn (d (v ∘ F O) i) (d φ i) U) ∧
      (∀ f : E4 → ℝ,
        (∫ x : E4, f x * v x ∂μ) =
          ∫ z in P, Real.sqrt (Matrix.det (G O z)) * f (F O z) * φ z ∂m) ∧
      ∃ a : T, ((a 0 : L) : E4 → ℝ) =ᵐ[μ] v ∧
        (∀ i : Fin 4, ((a i.succ : L) : E4 → ℝ) =ᵐ[μ] d v i) ∧
        W ((a 0 : L) : E4 → ℝ) (fun i => ((a i.succ : L) : E4 → ℝ)) := by
  intro E4 b n t tang U B V θ F J D G m μ L T d W r _hr hClosed Q P O φ hφ hφK hφSupp v
  have hParent :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume
  have hU : IsOpen U := hParent.1
  obtain ⟨hV, hF, hJ, hFMap, _hJMap, hLeft, hRight, hRad, _, _, _, _, hSubst⟩ := hParent.2.2.1 O
  have hQU : Q ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hφU : tsupport φ ⊆ U := hφSupp.trans hQU
  have hPU : P ⊆ U := fun _ hz => hQU hz.1
  have hIn : EqOn v (φ ∘ J O) (V O) := fun x hx => by simp [v, hx]
  have hOut : ∀ x ∉ V O, v x = 0 := fun x hx => by simp [v, hx]
  obtain ⟨hv, hvK, hvSupp, hPull⟩ :=
    inverse_extension hV (F O) (J O) φ v hF.continuousOn hJ hFMap hLeft hRight hφ hφK hφU hIn hOut
  have hInterior : (F O '' P) ⊆ B := by
    rintro x ⟨z,hz,rfl⟩
    exact (hRad z (hPU hz)).2.2.1.mpr hz.2
  have hVanishing (x : E4) (hx : x ∈ B) (hOutImage : x ∉ F O '' P) :
      v x = 0 ∧ ∀ i : Fin 4, d v i x = 0 := by
    have hOff : x ∉ tsupport v := by
      rw [hvSupp]
      rintro ⟨z,hz,rfl⟩
      have hPos : 0 < t z := (hRad z (hφU hz)).2.2.1.mp hx
      exact hOutImage ⟨z,⟨hφSupp hz,hPos⟩,rfl⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hOff, fun i => by
      change fderiv ℝ v x (b i) = 0
      rw [fderiv_of_notMem_tsupport ℝ hOff]
      rfl⟩
  have hPullDeriv (i : Fin 4) : EqOn (d (v ∘ F O) i) (d φ i) U := by
    intro z hz
    have hNear : (v ∘ F O) =ᶠ[𝓝 z] φ := by
      have hN : ∀ᶠ y in 𝓝 z, y ∈ U := hU.mem_nhds hz
      filter_upwards [hN] with y hy
      exact hPull hy
    exact congrArg (fun A : E4 →L[ℝ] ℝ => A (b i)) hNear.fderiv_eq
  run_tac liftM (recordBoundary "SAME_B954_INVERSE_RADIUS_AND_INTERIOR_TEST_JET")
  have hRhs (f : E4 → ℝ) : (∫ x, f x * v x ∂μ) =
      ∫ z in P, Real.sqrt (Matrix.det (G O z)) * f (F O z) * φ z ∂m := by
    have ht : Continuous t := continuous_id.inner continuous_const
    have hPMeas : MeasurableSet P :=
      Metric.isOpen_ball.measurableSet.inter (isOpen_lt continuous_const ht).measurableSet
    have hAe : ∀ᵐ x ∂μ, x ∉ F O '' P → f x * v x = 0 := by
      have hBall : ∀ᵐ x ∂μ, x ∈ B := ae_restrict_mem Metric.isOpen_ball.measurableSet
      filter_upwards [hBall] with x hx hNot
      rw [(hVanishing x hx hNot).1, mul_zero]
    have hRest : (∫ x in F O '' P, f x * v x ∂μ) = ∫ x, f x * v x ∂μ :=
      setIntegral_eq_integral_of_ae_compl_eq_zero hAe
    have hMeasure : μ.restrict (F O '' P) = m.restrict (F O '' P) :=
      Measure.restrict_restrict_of_subset hInterior
    rw [hMeasure] at hRest
    calc
      _ = ∫ x in F O '' P, f x * v x ∂m := hRest.symm
      _ = ∫ z in P, Real.sqrt (Matrix.det (G O z)) * (f (F O z) * v (F O z)) ∂m :=
        hSubst P hPMeas hPU (fun x => f x * v x)
      _ = _ := by
        apply setIntegral_congr_fun hPMeas
        intro z hz
        change Real.sqrt (Matrix.det (G O z)) * (f (F O z) * v (F O z)) =
          Real.sqrt (Matrix.det (G O z)) * f (F O z) * φ z
        rw [show v (F O z) = φ z from hPull (hPU hz), mul_assoc]
  refine ⟨hv, hvK, hvSupp, hVanishing, hPull, hPullDeriv, hRhs, ?_⟩
  have hValue : MemLp v 2 μ := hv.continuous.memLp_of_hasCompactSupport hvK
  have hGrad (i : Fin 4) : MemLp (d v i) 2 μ :=
    (directional_smooth hv i).continuous.memLp_of_hasCompactSupport (directional_compactSupport hvK i)
  let a : T := WithLp.toLp 2 (Fin.cases (hValue.toLp v) (fun i => (hGrad i).toLp (d v i)))
  have ha0 : ((a 0 : L) : E4 → ℝ) =ᵐ[μ] v := hValue.coeFn_toLp
  have haD (i : Fin 4) : ((a i.succ : L) : E4 → ℝ) =ᵐ[μ] d v i := (hGrad i).coeFn_toLp
  refine ⟨a, ha0, haD, ?_⟩
  intro ψ hψ hψK hψB i
  calc
    _ = ∫ x, d v i x * ψ x ∂μ := integral_congr_ae ((haD i).mul EventuallyEq.rfl)
    _ = -(∫ x, v x * d ψ i x ∂μ) := directional_green_on_ball v ψ hv hψ hψK hψB i
    _ = _ := congrArg Neg.neg (integral_congr_ae (ha0.mul EventuallyEq.rfl)).symm

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalSphereCollarExtendsTheActualPhysicalTestFunction
