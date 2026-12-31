import KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphReadsItsActualSmoothCore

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactCutoffActsContinuouslyOnTheActualExtendedGraph

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1081:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a16adc8cee85_B1081_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

-- Exact bounded product on the native first-jet coefficients.
elab "boundedNativeCoeff1076% " key:str : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

private theorem pointwise_bounded_linear_Lp_action
    {P F H : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure P) (L : P → F →ₗ[ℝ] H) (C : ℝ)
    (hBound : ∀ p z, ‖L p z‖ ≤ C * ‖z‖)
    (hMem : ∀ f : Lp F 2 μ, MemLp (fun p => L p (f p)) 2 μ) :
    ∃ A : Lp F 2 μ →L[ℝ] Lp H 2 μ,
      ∀ f : Lp F 2 μ, (fun p => A f p) =ᵐ[μ] fun p => L p (f p) := by
  let lift : Lp F 2 μ → Lp H 2 μ := fun f => (hMem f).toLp (fun p => L p (f p))
  have hLift (f : Lp F 2 μ) :
      (fun p => lift f p) =ᵐ[μ] fun p => L p (f p) := (hMem f).coeFn_toLp
  let A : Lp F 2 μ →ₗ[ℝ] Lp H 2 μ :=
    { toFun := lift
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hLift (f+g), hLift f, hLift g, Lp.coeFn_add f g,
          Lp.coeFn_add (lift f) (lift g)] with p hfg hf hg hIn hOut
        change lift (f+g) p = (lift f + lift g) p
        rw [hfg, hOut]
        change L p ((f+g) p) = lift f p + lift g p
        rw [show (f+g) p = f p + g p from hIn, map_add, hf, hg]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [hLift (a • f), hLift f, Lp.coeFn_smul a f,
          Lp.coeFn_smul a (lift f)] with p haf hf hIn hOut
        change lift (a • f) p = (a • lift f) p
        rw [haf, hOut]
        change L p ((a • f) p) = a • lift f p
        rw [show (a • f) p = a • f p from hIn, map_smul, hf] }
  have hNorm (f : Lp F 2 μ) : ‖A f‖ ≤ C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hLift f] with p hp
    change ‖lift f p‖ ≤ C * ‖f p‖
    rw [hp]
    exact hBound p (f p)
  exact ⟨A.mkContinuous C hNorm,hLift⟩

private theorem bounded_scalar_Lp_action
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure P) (a : P → ℝ) (ha : Measurable a)
    (hRange : ∀ p, 0 ≤ a p ∧ a p ≤ 1) :
    ∃ A : Lp F 2 μ →L[ℝ] Lp F 2 μ,
      ∀ f : Lp F 2 μ, (fun p => A f p) =ᵐ[μ] fun p => a p • f p := by
  let L : P → F →ₗ[ℝ] F := fun p => a p • LinearMap.id
  apply pointwise_bounded_linear_Lp_action μ L 1
  · intro p z
    change ‖a p • z‖ ≤ 1 * ‖z‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hRange p).1]
    exact mul_le_mul_of_nonneg_right (hRange p).2 (norm_nonneg _)
  · intro f
    exact (boundedNativeCoeff1076% "normed_scalar_multiplier_memLp") a ha hRange
      (fun p => f p) (Lp.memLp f)

private theorem same_finite_gradient_coefficient_bound
    (r : ℕ) (d : Fin 4 → ℝ) (B : ℝ) (hB : 0 ≤ B) (hd : ∀ i, |d i| ≤ B)
    (f : EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin r)) :
    ‖(WithLp.toLp 2 (fun idx : (Fin 1 → Fin 4) × Fin r =>
      d (idx.1 0) * f (0,idx.2)) : EuclideanSpace ℝ _)‖ ≤
      (Real.sqrt (Fintype.card ((Fin 1 → Fin 4) × Fin r) : ℝ) * B) * ‖f‖ := by
  let I := (Fin 1 → Fin 4) × Fin r
  let C := Real.sqrt (Fintype.card I : ℝ) * B
  let e : EuclideanSpace ℝ I := WithLp.toLp 2 (fun idx => d (idx.1 0) * f (0,idx.2))
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hB
  show ‖e‖ ≤ C * ‖f‖
  have hEntry (idx : I) : ‖e idx‖ ≤ B * ‖f‖ := by
    change ‖d (idx.1 0) * f (0,idx.2)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (d (idx.1 0))]
    exact mul_le_mul (hd (idx.1 0)) (PiLp.norm_apply_le f _) (norm_nonneg _) hB
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _idx : I, (B * ‖f‖)^2 := Finset.sum_le_sum fun idx _ =>
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mpr (hEntry idx)
    _ = (C * ‖f‖)^2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [C, mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem compact_test_memLp_of_restriction
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    (μ : Measure P) (s : Set P) (hs : MeasurableSet s) (f : P → F)
    (hf : MemLp f 2 (μ.restrict s)) (hOff : ∀ p ∉ s, f p = 0) : MemLp f 2 μ := by
  have hInd : MemLp (s.indicator f) 2 μ := (memLp_indicator_iff_restrict hs).mpr hf
  refine (memLp_congr_ae (Eventually.of_forall ?_)).mp hInd
  intro p
  by_cases hp : p ∈ s
  · exact Set.indicator_of_mem hp _
  · rw [Set.indicator_of_notMem hp, hOff p hp]

run_cmd recordBoundary "ACTUAL_BOUNDED_LP_ACTION_AND_FINITE_GRADIENT_NORM"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_compact_cutoff_defines_continuous_zero_and_gradient_test_reads :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let W := ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val S.nativeAdjoint 0 2;
  let Tensor₀ := ASDAdjoint.CovariantTensor E 0;
  let ad := ASDAdjoint.AdjointModel;
  let β := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let ZF := EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin r);
  let GradF := EuclideanSpace ℝ (Fin (4 * r));
  let ZL := Lp ZF 2 μ;
  let Mid := Lp GradF 2 μ;
  let iso := originalScalarGradientCoefficientIsometry r;
  let zero := fun (T : Tensor₀) => CovariantWeakSobolev.weightedTensor ad g β (fun _ => 1) T;
  let ambient := fun q : P => (q.val : Completion.Ambient disk);
  ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (enc : X ≃ₜ W) (readX : X → Tensor₀),
    (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
      0 2 S.weight (enc x) (readX x)) →
    ∀ (cR : Tensor₀),
    let D := WithLp 2 (X × ℝ);
    let readD := fun x : D => readX (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR;
    ∀ (dA : D →L[ℝ] Mid) (χA : Completion.Ambient disk → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA → HasCompactSupport χA →
      let χ := fun p : P => χA (ambient p);
      let μK := μ.restrict (ambient ⁻¹' tsupport χA);
      (∀ p : P, 0 ≤ χ p ∧ χ p ≤ 1) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin 4) (p : P),
        |mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p i)| ≤ C) →
      MemLp (zero cR) 2 μK →
      let cut := fun (T : Tensor₀) (p : P) => iso (WithLp.toLp 2
        (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
          mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) * zero T p (0,i.2)));
      ∃ (Z : D → ZL) (M : D → Mid),
        Continuous Z ∧ Continuous M ∧
        (∀ x : D, (fun p : P => Z x p) =ᵐ[μ] (fun p : P => (χ p)^2 • zero (readD x) p)) ∧
        (∀ x : D, (fun p : P => M x p) =ᵐ[μ] (fun p : P =>
          (χ p)^2 • dA x p + (2 * χ p) • cut (readD x) p)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g μ Tan TanMap fixedTan hTan hW W Tensor₀ ad β r ZF GradF ZL Mid iso zero ambient
    X _ _ enc readX hPhys cR D readD dA χA hχA _hχAC χ μK hRange hD hCartan cut
  let θ : P → ℝ := fun p => (χ p)^2
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ :=
    hχA.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hχM : Measurable χ := hχ.continuous.measurable
  have hθM : Measurable θ := (hχ.pow 2).continuous.measurable
  have hθRange (p : P) : 0 ≤ θ p ∧ θ p ≤ 1 :=
    ⟨sq_nonneg _, by simpa only [one_pow] using
      (sq_le_sq₀ (hRange p).1 zero_le_one).mpr (hRange p).2⟩
  have hWeightM : Measurable S.weight := hW.1.1.continuous.measurable
  have hWeightRange (p : P) : 0 ≤ S.weight p ∧ S.weight p ≤ 1 :=
    ⟨(hW.1.2.1 p).1.le, (hW.1.2.1 p).2⟩
  obtain ⟨Wz,hWz⟩ := bounded_scalar_Lp_action (F := ZF) μ S.weight hWeightM hWeightRange
  obtain ⟨Sz,hSz⟩ := bounded_scalar_Lp_action (F := ZF) μ θ hθM hθRange
  obtain ⟨Sg,hSg⟩ := bounded_scalar_Lp_action (F := GradF) μ θ hθM hθRange
  let dχ : P → Fin 4 → ℝ := fun p i =>
    mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p i)
  have hdχM : Measurable dχ :=
    original_actual_preferred_scalar_differential_coefficients_measurable g hTan χ hχ
  let d : P → Fin 4 → ℝ := fun p i => (2 * χ p) * dχ p i
  have hd : Measurable d := measurable_pi_iff.mpr fun i =>
    (measurable_const.mul hχM).mul ((measurable_pi_apply i).comp hdχM)
  obtain ⟨B,hB,hBD⟩ := hD
  have hdB (p : P) (i : Fin 4) : |d p i| ≤ 2 * B := by
    change |(2 * χ p) * dχ p i| ≤ 2 * B
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (hRange p).1,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (hRange p).2).trans (hBD i p)) (by norm_num)
  let JF := EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r)
  let Fd : P → ZF →ₗ[ℝ] JF := fun p =>
    { toFun := fun f => WithLp.toLp 2 (fun idx : (Fin 1 → Fin 4) × Fin r => d p (idx.1 0) * f (0,idx.2))
      map_add' := by
        intro f h
        apply PiLp.ext
        intro idx
        change d p (idx.1 0) * (f + h) (0,idx.2) =
          d p (idx.1 0) * f (0,idx.2) + d p (idx.1 0) * h (0,idx.2)
        rw [PiLp.add_apply,mul_add]
      map_smul' := by
        intro a f
        apply PiLp.ext
        intro idx
        change d p (idx.1 0) * (a • f) (0,idx.2) = a * (d p (idx.1 0) * f (0,idx.2))
        rw [PiLp.smul_apply,smul_eq_mul]
        ring }
  let Ld : P → ZF →ₗ[ℝ] GradF := fun p => iso.toLinearEquiv.toLinearMap.comp (Fd p)
  have hLdMem {m : Measure P} (f : P → ZF) (hf : MemLp f 2 m) :
      MemLp (fun p => Ld p (f p)) 2 m := by
    have hRaw : MemLp (fun p => Fd p (f p)) 2 m :=
      (boundedNativeCoeff1076% "bounded_native_coefficient_product_memLp")
        r d hd (2*B) (by positivity) hdB f hf
    exact (boundedNativeCoeff1076% "memLp_of_fixed_isometry") iso (fun p => Fd p (f p)) hRaw
  let C := Real.sqrt (Fintype.card ((Fin 1 → Fin 4) × Fin r) : ℝ) * (2 * B)
  have hLdBound (p : P) (f : ZF) : ‖Ld p f‖ ≤ C * ‖f‖ := by
    change ‖iso (Fd p f)‖ ≤ _
    rw [iso.norm_map]
    exact same_finite_gradient_coefficient_bound r (d p) (2*B) (by positivity) (hdB p) f
  obtain ⟨Mg,hMg⟩ := pointwise_bounded_linear_Lp_action μ Ld C hLdBound
    (fun f => hLdMem (fun p => f p) (Lp.memLp f))
  run_tac liftM (recordBoundary "ACTUAL_MEASURED_SCALAR_AND_DIFFERENTIAL_MULTIPLIERS")

  let s : Set P := ambient ⁻¹' tsupport χA
  have hsClosed : IsClosed s :=
    (show IsClosed (tsupport χA) from isClosed_closure).preimage continuous_subtype_val
  have hs : @MeasurableSet P (borel P) s :=
    @IsClosed.measurableSet P s _ (borel P) (by infer_instance) hsClosed
  have hχOff (p : P) (hp : p ∉ s) : χ p = 0 :=
    image_eq_zero_of_notMem_tsupport (f := χA) hp
  let zr : P → ZF := fun p => θ p • zero cR p
  let gr : P → GradF := fun p => Ld p (zero cR p)
  have hzLocal : MemLp zr 2 μK :=
    (boundedNativeCoeff1076% "normed_scalar_multiplier_memLp") θ hθM hθRange (zero cR) hCartan
  have hgLocal : MemLp gr 2 μK := hLdMem (zero cR) hCartan
  have hzMem : MemLp zr 2 μ :=
    compact_test_memLp_of_restriction μ s hs zr hzLocal fun p hp => by
      change (χ p)^2 • zero cR p = 0
      rw [hχOff p hp,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_smul]
  have hgMem : MemLp gr 2 μ :=
    compact_test_memLp_of_restriction μ s hs gr hgLocal fun p hp => by
      change iso (Fd p (zero cR p)) = 0
      rw [← iso.map_zero]
      apply congrArg iso
      apply PiLp.ext
      intro idx
      change ((2 * χ p) * dχ p (idx.1 0)) * zero cR p (0,idx.2) = 0
      rw [hχOff p hp,mul_zero,zero_mul,zero_mul]
  let Zr : ZL := hzMem.toLp zr
  let Gr : Mid := hgMem.toLp gr

  let jetZero : W → ZL :=
    ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val S.nativeAdjoint 0 2
  have hJetZero : Continuous jetZero := by
    change Continuous (fun x : W => x.val (0 : Fin 3))
    exact (PiLp.continuous_apply (p := 2) (β := fun j : Fin 3 =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 j.val) 2 μ) (0 : Fin 3)).comp
      continuous_subtype_val
  let px : D →L[ℝ] X := WithLp.fstL 2 ℝ X ℝ
  let pr : D →L[ℝ] ℝ := WithLp.sndL 2 ℝ X ℝ
  let ZX : D → ZL := fun x => Wz (jetZero (enc (px x)))
  have hZX : Continuous ZX := Wz.continuous.comp (hJetZero.comp (enc.continuous.comp px.continuous))
  have hZXRead (x : D) : (fun p : P => ZX x p) =ᵐ[μ] zero (readX (px x)) :=
    (hWz (jetZero (enc (px x)))).trans (hPhys (px x)).symm
  run_tac liftM (recordBoundary "SAME_PHYSICAL_ZERO_COORDINATE_AND_COMPACT_CARTAN_VALUES")
  have hZeroLinear (T V : Tensor₀) (a : ℝ) (p : P) :
      zero (T + a • V) p = zero T p + a • zero V p := by
    let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g p β
    have hRead (U : Tensor₀) : zero U p = R (U p) := by
      change CovariantWeakSobolev.weightedTensor ad g β (fun _ => 1) U p = _
      dsimp only [R]
      simp only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,one_mul]
    rw [hRead (T + a • V),hRead T,hRead V]
    change R (T p + a • V p) = R (T p) + a • R (V p)
    rw [map_add,map_smul]
  have hLdRead (T : Tensor₀) (p : P) : Ld p (zero T p) = (2 * χ p) • cut T p := by
    change iso (Fd p (zero T p)) = (2 * χ p) • iso (WithLp.toLp 2 _)
    rw [← map_smul]
    apply congrArg iso
    apply PiLp.ext
    intro idx
    change ((2 * χ p) * dχ p (idx.1 0)) * zero T p (0,idx.2) =
      (2 * χ p) * (dχ p (idx.1 0) * zero T p (0,idx.2))
    exact mul_assoc _ _ _
  let Z : D → ZL := fun x => Sz (ZX x) + pr x • Zr
  let M : D → Mid := fun x => Sg (dA x) + (Mg (ZX x) + pr x • Gr)
  have hZ : Continuous Z :=
    (Sz.continuous.comp hZX).add (pr.continuous.smul continuous_const)
  have hM : Continuous M :=
    (Sg.continuous.comp dA.continuous).add
      ((Mg.continuous.comp hZX).add (pr.continuous.smul continuous_const))
  refine ⟨Z,M,hZ,hM,?_,?_⟩
  · intro x
    filter_upwards [Lp.coeFn_add (Sz (ZX x)) (pr x • Zr), hSz (ZX x),
      Lp.coeFn_smul (pr x) Zr, hzMem.coeFn_toLp, hZXRead x] with p hSum hAt hScale hCart hX
    change (Sz (ZX x) + pr x • Zr) p = θ p • zero (readD x) p
    change (Sz (ZX x) + pr x • Zr) p = Sz (ZX x) p + (pr x • Zr) p at hSum
    change (pr x • Zr) p = pr x • Zr p at hScale
    change Zr p = zr p at hCart
    rw [hSum,hAt,hScale,hCart,hX]
    change θ p • zero (readX (px x)) p + pr x • (θ p • zero cR p) =
      θ p • zero (readX (px x) + pr x • cR) p
    rw [hZeroLinear,smul_add,smul_smul,smul_smul,mul_comm (pr x) (θ p)]
  · intro x
    filter_upwards [Lp.coeFn_add (Sg (dA x)) (Mg (ZX x) + pr x • Gr),
      Lp.coeFn_add (Mg (ZX x)) (pr x • Gr), hSg (dA x), hMg (ZX x),
      Lp.coeFn_smul (pr x) Gr, hgMem.coeFn_toLp, hZXRead x]
      with p hSum hSum' hAt hDiff hScale hCart hX
    change (Sg (dA x) + (Mg (ZX x) + pr x • Gr)) p =
      θ p • dA x p + (2 * χ p) • cut (readD x) p
    change (Sg (dA x) + (Mg (ZX x) + pr x • Gr)) p =
      Sg (dA x) p + (Mg (ZX x) + pr x • Gr) p at hSum
    change (Mg (ZX x) + pr x • Gr) p = Mg (ZX x) p + (pr x • Gr) p at hSum'
    change (pr x • Gr) p = pr x • Gr p at hScale
    change Gr p = gr p at hCart
    rw [hSum,hSum',hAt,hDiff,hScale,hCart,hX,← hLdRead]
    change θ p • dA x p + (Ld p (zero (readX (px x)) p) + pr x • Ld p (zero cR p)) =
      θ p • dA x p + Ld p (zero (readX (px x) + pr x • cR) p)
    rw [hZeroLinear,map_add,map_smul]

run_cmd recordBoundary "EXACT_CONTINUOUS_COMPACT_CUTOFF_TEST_READS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactCutoffActsContinuouslyOnTheActualExtendedGraph
