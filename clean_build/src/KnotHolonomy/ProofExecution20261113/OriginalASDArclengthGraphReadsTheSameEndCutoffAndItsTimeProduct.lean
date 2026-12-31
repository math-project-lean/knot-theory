import KnotHolonomy.ProofExecution20261113.OriginalASDActualAngularGraphHasBoundedArclengthH1TimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightedEndUsesItsActualTimeCutoffAndDrift

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArclengthGraphReadsTheSameEndCutoffAndItsTimeProduct

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1269:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_124f98134fa4_B1269_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem exact_cutoff_profiles (bodySlot : Bool) :
    let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
    let far := Real.sin ∘ angle;
    let body := Real.cos ∘ angle;
    let θ := fun t : ℝ => if bodySlot then body t * far t else far t;
    ContDiff ℝ ∞ θ ∧ (∀ t, |θ t| ≤ 1) ∧ ∃ M : ℝ, ∀ t, |deriv θ t| ≤ M := by
  intro angle far body θ
  have hAngle : ContDiff ℝ ∞ angle :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hFar : ContDiff ℝ ∞ far := Real.contDiff_sin.comp hAngle
  have hBody : ContDiff ℝ ∞ body := Real.contDiff_cos.comp hAngle
  have hθ : ContDiff ℝ ∞ θ := by
    cases bodySlot
    · exact hFar
    · exact hBody.mul hFar
  have hAbs (t : ℝ) : |θ t| ≤ 1 := by
    cases bodySlot
    · exact Real.abs_sin_le_one _
    · change |body t * far t| ≤ 1
      rw [abs_mul]
      calc
        _ ≤ |body t| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ ≤ 1 := by
          have hb : |body t| ≤ 1 := Real.abs_cos_le_one (angle t)
          simpa only [mul_one] using hb
  have hLeft (t : ℝ) (ht : t < 2) : θ =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs0 : Real.smoothTransition (s - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hs))
    cases bodySlot <;> simp [θ,body,far,angle,hs0]
  have hRight (t : ℝ) (ht : 3 < t) :
      θ =ᶠ[𝓝 t] (fun _ => if bodySlot then 0 else 1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs1 : Real.smoothTransition (s - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by have hs' : 3 < s := hs; linarith)
    cases bodySlot <;> simp [θ,body,far,angle,hs1]
  have hSupp : Function.support (deriv θ) ⊆ Icc (2 : ℝ) 3 := by
    intro t ht
    by_contra hNot
    apply ht
    by_cases hlt : t < 2
    · rw [(hLeft t hlt).deriv_eq, deriv_const]
    · have hgt : 3 < t := lt_of_not_ge (fun hle => hNot ⟨le_of_not_gt hlt,hle⟩)
      rw [(hRight t hgt).deriv_eq, deriv_const]
  have hDeriv : HasCompactSupport (deriv θ) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hSupp isClosed_Icc)
  obtain ⟨M,hM⟩ := (hθ.continuous_deriv (by simp)).bounded_above_of_compact_support hDeriv
  exact ⟨hθ,hAbs,M,fun t => (Real.norm_eq_abs _).symm ▸ hM t⟩

private theorem bounded_scalar_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} (hf : MemLp f 2 volume) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (M : ℝ) (hM : ∀ t : ℝ, |θ t| ≤ M) :
    MemLp (fun t => θ t • f t) 2 volume ∧
      eLpNorm (fun t => θ t • f t) 2 volume ≤ ENNReal.ofReal M * eLpNorm f 2 volume := by
  have hMeas := hθ.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hPoint : ∀ᵐ t ∂(volume : Measure ℝ), ‖θ t • f t‖ ≤ M * ‖f t‖ :=
    Filter.Eventually.of_forall fun t => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
  have hNorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hMeas hPoint 2
  exact ⟨hNorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf),hNorm⟩

private theorem compact_test_integrable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} (hf : MemLp f 2 volume) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (fun t => φ t • f t) volume := by
  have hφLp : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport hc
  exact memLp_one_iff_integrable.mp (hφLp.smul hf)

run_cmd recordBoundary "ACTUAL_CUTOFF_SMOOTHNESS_AND_SCALAR_L2_BOUNDS"

private theorem temporal_cutoff_product {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u ut : ℝ → X) (hu : MemLp u 2 volume) (hut : MemLp ut 2 volume)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t : ℝ, φ t • ut t) = -(∫ t : ℝ, deriv φ t • u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ t : ℝ, φ t • (θ t • ut t + deriv θ t • u t)) =
      -(∫ t : ℝ, deriv φ t • (θ t • u t)) := by
  let ψ : ℝ → ℝ := fun t => φ t * θ t
  let lhs : ℝ → X := fun t => ψ t • ut t
  let rhs₁ : ℝ → X := fun t => (deriv φ t * θ t) • u t
  let rhs₂ : ℝ → X := fun t => (φ t * deriv θ t) • u t
  have hTest : ContDiff ℝ ∞ ψ := hφ.mul hθ
  have hSupport : HasCompactSupport ψ := hφc.mul_right
  have hC : Integrable lhs volume := compact_test_integrable hut hTest.continuous hSupport
  have h₁ : Integrable rhs₁ volume := compact_test_integrable hu
    ((hφ.continuous_deriv (by simp)).mul hθ.continuous) hφc.deriv.mul_right
  have h₂ : Integrable rhs₂ volume := compact_test_integrable hu
    (hφ.continuous.mul (hθ.continuous_deriv (by simp))) hφc.mul_right
  have hExpanded : (fun t => deriv ψ t • u t) = (fun t => rhs₁ t + rhs₂ t) := by
    funext t
    change deriv (fun s => φ s * θ s) t • u t =
      (deriv φ t * θ t) • u t + (φ t * deriv θ t) • u t
    rw [deriv_fun_mul (hφ.differentiable (by simp) t)
      (hθ.differentiable (by simp) t), add_smul]
  have h : (∫ t, lhs t) = -((∫ t, rhs₁ t) + (∫ t, rhs₂ t)) := by
    have hh := hWeak ψ hTest hSupport
    rw [hExpanded, integral_add h₁ h₂] at hh
    exact hh
  calc
    _ = (∫ t, lhs t) + (∫ t, rhs₂ t) := by
      rw [← integral_add hC h₂]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        simp [lhs, rhs₂, ψ, smul_add, smul_smul]
    _ = -(∫ t, rhs₁ t) := by rw [h]; abel
    _ = _ := by simp only [rhs₁, smul_smul]

private theorem temporal_identity_read {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (R : X →L[ℝ] Y) {u ut : ℝ → X} (hu : MemLp u 2 volume) (hut : MemLp ut 2 volume)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (h : (∫ t : ℝ, φ t • ut t) = -(∫ t : ℝ, deriv φ t • u t)) :
    (∫ t : ℝ, φ t • R (ut t)) = -(∫ t : ℝ, deriv φ t • R (u t)) := by
  have h1 := R.integral_comp_comm (compact_test_integrable hut hφ.continuous hφc)
  have h2 := R.integral_comp_comm
    (compact_test_integrable hu (hφ.continuous_deriv (by simp)) hφc.deriv)
  simp only [map_smul] at h1 h2
  rw [h1, h, map_neg, h2]

run_cmd recordBoundary "ACTUAL_BOCHNER_TIME_PRODUCT_AND_BOUNDED_READ"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
set_option maxHeartbeats 1500000 in
theorem the_same_end_cutoff_arclength_H1_profile_has_its_actual_time_product :
∀ (K : Representative) (n : ℕ) (hn : n ≠ 0)
  (ell : ℕ) (z₀ : Circle) (b : Complement K) (c : Circle) (R S : ℝ),
  0 < R → ∀ hR : R ≤ innerRadius K, R ≤ S →
  ∀ (conn : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K),
    let A := conn.val;
    let hA := conn.property.1;
    let hreg := conn.property.2;
    ∀ (q : ℚ), (n : ℝ) * (q : ℝ) = (ell : ℝ) →
    ∀ (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
      (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)),
      NativeCollarNormalForm K A (q : ℝ) beta S →
      ∀ (chi : 𝓢(Spatial, ℝ)), HasCompactSupport (chi : Spatial → ℝ) →
        tsupport chi ⊆ tubeArclengthSpatialRegion K c R →
        let hν : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn;
        let Hn := FixedCone.H K (n : ℝ);
        let Graph := (maximalHessian K hν z₀ A hA hreg).graph;
        let dt := (volume : Measure ℝ);
        let U := wholeRegularCoverL2Map K hn ell z₀ b hR;
        let B := regularLongitudeMultiplier K R beta hbeta (nativeLongitudeBound K beta hbeta)
          (nativeLongitudeBound_spec K beta hbeta);
        let Rloc := fun v : Hn => complexifyRealL2 (regularArclengthL2 K c R (U v));
        let G := fun v w : Hn => complexifyRealL2 (regularArclengthL2 K c R (U w - B (U v)));
        let L := realSchwartz chi;
        letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1;
        ∃ (C : ℝ) (Z : Graph →L[ℝ] SpatialH1),
          0 < C ∧ ‖Z‖ ≤ C ∧
          (∀ p : Graph, EuclideanDerivatives.value (Z p) = schwartzL2Product L (Rloc p.val.1) ∧
            spatialH1Operator (Z p) = schwartzL2Product L (G p.val.1 p.val.2) +
              cutoffCommutator L (Rloc p.val.1)) ∧
          (∀ (u g : ℝ → Hn), MemLp u 2 dt → MemLp g 2 dt →
            (∀ᵐ t ∂dt, (u t,g t) ∈ Graph) →
            ∃ p : ℝ → Graph,
              MemLp p 2 dt ∧ (∀ᵐ t ∂dt, (p t).val = (u t,g t)) ∧
              MemLp (fun t => Z (p t)) 2 dt ∧
              eLpNorm (fun t => Z (p t)) 2 dt ≤ ENNReal.ofReal C * (eLpNorm u 2 dt + eLpNorm g 2 dt) ∧
              ∀ᵐ t ∂dt,
                EuclideanDerivatives.value (Z (p t)) = schwartzL2Product L (Rloc (u t)) ∧
                spatialH1Operator (Z (p t)) = schwartzL2Product L (G (u t) (g t)) +
                  cutoffCommutator L (Rloc (u t))) ∧
          ∃ Read : Hn →L[ℝ] SpatialL2,
            (∀ a : Hn, Read a = schwartzL2Product L (Rloc a)) ∧
            ∀ (u g ut : ℝ → Hn),
              MemLp u 2 dt → MemLp g 2 dt → MemLp ut 2 dt →
              (∀ᵐ t ∂dt, (u t,g t) ∈ Graph) →
              (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
                (∫ t : ℝ, φ t • ut t ∂dt) = -(∫ t : ℝ, deriv φ t • u t ∂dt)) →
              let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
              let far := Real.sin ∘ angle;
              let body := Real.cos ∘ angle;
              ∀ bodySlot : Bool,
                let θ := fun t : ℝ => if bodySlot then body t * far t else far t;
                let ht := fun t : ℝ => Read (θ t • ut t + deriv θ t • u t);
                ∃ (h : ℝ → SpatialH1),
                  MemLp h 2 dt ∧ MemLp ht 2 dt ∧
                  eLpNorm h 2 dt ≤ ENNReal.ofReal C * (eLpNorm u 2 dt + eLpNorm g 2 dt) ∧
                  (∀ᵐ t ∂dt, EuclideanDerivatives.value (h t) = θ t • Read (u t) ∧
                    spatialH1Operator (h t) =
                      θ t • (schwartzL2Product L (G (u t) (g t)) + cutoffCommutator L (Rloc (u t)))) ∧
                  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
                    (∫ t : ℝ, φ t • ht t ∂dt) =
                      -(∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂dt) := by
  intro K n hn ell z₀ b c R S hR0 hR hRS conn A hA hreg q hcompat beta hbeta hcollar
    chi hc hs hν Hn Graph dt U B Rloc G L
  letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1
  obtain ⟨C,Z,hC,hZ,hValues,hTime⟩ :=
    OriginalASDActualAngularGraphHasBoundedArclengthH1TimeProfiles.the_actual_angular_graph_has_its_joint_measured_arclength_H1_lift
      K n hn ell z₀ b c R S hR0 hR hRS conn q hcompat beta hbeta hcollar chi hc hs
  refine ⟨C,Z,hC,hZ,hValues,hTime,?_⟩
  let Read : Hn →L[ℝ] SpatialL2 := ((schwartzL2Product L).restrictScalars ℝ).comp
    (complexifyRealL2.comp ((regularArclengthPullbackCLM K c R).comp U))
  have hRead (x : Hn) : Read x = schwartzL2Product L (Rloc x) := rfl
  have hValueSmul (r : ℝ) (x : SpatialH1) :
      EuclideanDerivatives.value (r • x) = r • EuclideanDerivatives.value x :=
    (EuclideanDerivatives.value.restrictScalars ℝ).map_smul r x
  have hOperatorSmul (r : ℝ) (x : SpatialH1) :
      spatialH1Operator (r • x) = r • spatialH1Operator x :=
    (spatialH1Operator.restrictScalars ℝ).map_smul r x
  run_tac liftM (recordBoundary "SAME_NATIVE_H1_LIFT_AND_LITERAL_READ")
  refine ⟨Read,hRead,?_⟩
  intro u g ut hu hg hut hGraph hWeak angle far body bodySlot θ ht
  obtain ⟨hθ,hθRange,M,hθDeriv⟩ := exact_cutoff_profiles bodySlot
  let uCut (t : ℝ) : Hn := θ t • u t
  let gCut (t : ℝ) : Hn := θ t • g t
  let derivativeCut (t : ℝ) : Hn := θ t • ut t + deriv θ t • u t
  obtain ⟨huCut,huBound⟩ := bounded_scalar_mul hu hθ.continuous 1 hθRange
  obtain ⟨hgCut,hgBound⟩ := bounded_scalar_mul hg hθ.continuous 1 hθRange
  have huWeak : MemLp derivativeCut 2 dt :=
    ((bounded_scalar_mul hut hθ.continuous 1 hθRange).1).add
      (bounded_scalar_mul hu (hθ.continuous_deriv (by simp)) M hθDeriv).1
  have hCutGraph : ∀ᵐ t ∂dt, (uCut t,gCut t) ∈ Graph := by
    filter_upwards [hGraph] with t hh
    exact Graph.smul_mem (θ t) hh
  obtain ⟨p,_hp,hpPair,hh,hNorm,_hCutRead⟩ := hTime uCut gCut huCut hgCut hCutGraph
  let h : ℝ → SpatialH1 := fun t => Z (p t)
  have hReadCut : MemLp ht 2 dt := Read.comp_memLp' huWeak
  have hNormCut : eLpNorm h 2 dt ≤ ENNReal.ofReal C * (eLpNorm u 2 dt + eLpNorm g 2 dt) := by
    have huBound' : eLpNorm uCut 2 dt ≤ eLpNorm u 2 dt := by
      simp only [ENNReal.ofReal_one,one_mul] at huBound
      exact huBound
    have hgBound' : eLpNorm gCut 2 dt ≤ eLpNorm g 2 dt := by
      simp only [ENNReal.ofReal_one,one_mul] at hgBound
      exact hgBound
    exact hNorm.trans (mul_le_mul_of_nonneg_left (add_le_add huBound' hgBound') zero_le)
  have hExact : ∀ᵐ t ∂dt, EuclideanDerivatives.value (h t) = θ t • Read (u t) ∧
      spatialH1Operator (h t) =
        θ t • (schwartzL2Product L (G (u t) (g t)) + cutoffCommutator L (Rloc (u t))) := by
    filter_upwards [hpPair,hGraph] with t hpt hgt
    let p0 : Graph := ⟨(u t,g t),hgt⟩
    have hp0 : p t = θ t • p0 := Subtype.ext hpt
    have hZt : h t = θ t • Z p0 := by
      change Z (p t) = _
      rw [hp0,map_smul]
    have hOne := (hValues p0).1
    have hTwo := (hValues p0).2
    change EuclideanDerivatives.value (Z p0) = schwartzL2Product L (Rloc (u t)) at hOne
    change spatialH1Operator (Z p0) =
      schwartzL2Product L (G (u t) (g t)) + cutoffCommutator L (Rloc (u t)) at hTwo
    rw [hZt,hValueSmul,hOperatorSmul,hOne,hTwo,← hRead]
    exact ⟨rfl,rfl⟩
  run_tac liftM (recordBoundary "SAME_TWO_ANGULAR_CUT_PROFILES")
  refine ⟨h,hh,hReadCut,hNormCut,hExact,?_⟩
  intro φ hφ hφc
  have hProd : (∫ t : ℝ, φ t • derivativeCut t ∂dt) = -(∫ t : ℝ, deriv φ t • uCut t ∂dt) :=
    temporal_cutoff_product u ut hu hut hWeak θ hθ φ hφ hφc
  have hReadProd := temporal_identity_read Read huCut huWeak φ hφ hφc hProd
  have hIntegral : (∫ t : ℝ, deriv φ t • Read (uCut t) ∂dt) =
      ∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂dt := by
    apply integral_congr_ae
    filter_upwards [hExact] with t he
    change deriv φ t • Read (θ t • u t) = deriv φ t • EuclideanDerivatives.value (h t)
    rw [map_smul, he.1]
  rw [hIntegral] at hReadProd
  exact hReadProd

run_cmd recordBoundary "SAME_CUT_H1_AND_EXACT_WEAK_TIME_DERIVATIVE"

end KnotHolonomy.ProofExecution20261113.OriginalASDArclengthGraphReadsTheSameEndCutoffAndItsTimeProduct
