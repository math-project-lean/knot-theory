import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthTimeProfilesHaveTheirJointMeasuredL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAngularGraphHasBoundedArclengthH1TimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArclengthH1TimeProfilesSupplyTheSameFourProductWeakJets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1268:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ece2f71ca6c2_B1268_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

section Internal

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
open scoped SchwartzMap LineDeriv ComplexConjugate

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev timeVol := (volume : Measure ℝ)
private abbrev spaceVol := (volume : Measure Spatial)
private abbrev SpaceLp := EuclideanDerivatives.L2 Spatial ComplexForm
private abbrev ProductLp := Lp ComplexForm 2 (timeVol.prod spaceVol)

private theorem timeSlice_support {F : Type*} [Zero F] {u : ℝ × Spatial → F}
    (h : HasCompactSupport u) (t : ℝ) :
    tsupport (fun x : Spatial => u (t,x)) ⊆ Prod.snd '' tsupport u := by
  apply closure_minimal _ (h.image continuous_snd).isClosed
  intro x hx
  exact ⟨(t,x), subset_closure hx, rfl⟩

private theorem timeSlice_compact {F : Type*} [Zero F] {u : ℝ × Spatial → F}
    (h : HasCompactSupport u) (t : ℝ) : HasCompactSupport (fun x : Spatial => u (t,x)) :=
  (h.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) (timeSlice_support h t)

private theorem timeSlice_memLp (U : ℝ × Spatial → ComplexForm)
    (hU : Continuous U) (hK : HasCompactSupport U) (t : ℝ) :
    MemLp (fun x : Spatial => U (t,x)) 2 spaceVol :=
  (hU.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport (timeSlice_compact hK t)

private def timeSliceLp (U : ℝ × Spatial → ComplexForm)
    (hU : Continuous U) (hK : HasCompactSupport U) (t : ℝ) : SpaceLp :=
  (timeSlice_memLp U hU hK t).toLp (fun x : Spatial => U (t,x))

private theorem timeSliceLp_apply (U : ℝ × Spatial → ComplexForm)
    (hU : Continuous U) (hK : HasCompactSupport U) (t : ℝ) :
    (fun x : Spatial => timeSliceLp U hU hK t x) =ᵐ[spaceVol] fun x => U (t,x) :=
  (timeSlice_memLp U hU hK t).coeFn_toLp

private def timePartial (U : ℝ × Spatial → ComplexForm) (p : ℝ × Spatial) : ComplexForm :=
  fderiv ℝ U p (1,0)

private theorem contDiff_direction (U : ℝ × Spatial → ComplexForm)
    (hU : ContDiff ℝ ∞ U) (v : ℝ × Spatial) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ U p v) :=
  (hU.fderiv_right (by simp)).clm_apply contDiff_const

private theorem timePartial_hasDerivAt {U : ℝ × Spatial → ComplexForm}
    (hU : ContDiff ℝ ∞ U) (x : Spatial) (t : ℝ) :
    HasDerivAt (fun s => U (s,x)) (timePartial U (t,x)) t :=
  ((hU.differentiable (by simp) (t,x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem spatialPartial_fderiv {U : ℝ × Spatial → ComplexForm}
    (hU : ContDiff ℝ ∞ U) (v : Spatial) (t : ℝ) (x : Spatial) :
    fderiv ℝ (fun y => U (t,y)) x v = fderiv ℝ U (t,x) (0,v) := by
  have h := ((hU.differentiable (by simp) (t,x)).hasFDerivAt).comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  exact congrArg (fun D : Spatial →L[ℝ] ComplexForm => D v) h.fderiv

private theorem compact_joint_memLp (U : ℝ × Spatial → ComplexForm)
    (hU : Continuous U) (hK : HasCompactSupport U) :
    MemLp U 2 (timeVol.prod spaceVol) := by
  exact hU.memLp_of_hasCompactSupport hK

private theorem pairingLp_integrable {A F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {μ : Measure A}
    {f g : A → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun a => inner ℂ (f a) (g a)) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun a => norm_inner_le_norm (f a) (g a))

run_cmd recordBoundary "EXACT_COMPACT_SUPPORT_AND_DIRECTIONAL_SLICE_RULES"

private theorem spatial_weak_inner (u : SpatialH1) (m : Spatial) (ψ : Spatial → ComplexForm)
    (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ) :
    (∫ x, inner ℂ (EuclideanDerivatives.derivative m u x) (ψ x) ∂spaceVol) =
      -(∫ x, inner ℂ (EuclideanDerivatives.value u x) (fderiv ℝ ψ x m) ∂spaceVol) := by
  classical
  let b := stdOrthonormalBasis ℂ ComplexForm
  let v := EuclideanDerivatives.derivative m u
  let w := EuclideanDerivatives.value u
  let ψm (x : Spatial) := fderiv ℝ ψ x m
  have hψLp : MemLp ψ 2 spaceVol := hψ.continuous.memLp_of_hasCompactSupport hK
  have hψm : ContDiff ℝ ∞ ψm := (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hψmLp : MemLp ψm 2 spaceVol :=
    hψm.continuous.memLp_of_hasCompactSupport (hK.fderiv_apply ℝ m)
  have hPart (i : Fin (Module.finrank ℂ ComplexForm)) :
      (∫ x, inner ℂ (ψ x) (b i) * inner ℂ (b i) (v x) ∂spaceVol) =
        -(∫ x, inner ℂ (ψm x) (b i) * inner ℂ (b i) (w x) ∂spaceVol) := by
    let l := innerSL ℂ (b i)
    let c := Complex.conjCLE.toContinuousLinearMap.comp (l.restrictScalars ℝ)
    let θ : 𝓢(Spatial,ℂ) := (hK.comp_left (g := c) (map_zero _)).toSchwartzMap (c.contDiff.comp hψ)
    have hθ (x : Spatial) : θ x = inner ℂ (ψ x) (b i) := by
      change conj (inner ℂ (b i) (ψ x)) = _
      exact inner_conj_symm _ _
    have hDθ (x : Spatial) : ∂_{m} θ x = inner ℂ (ψm x) (b i) := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hC := c.hasFDerivAt.comp x ((hψ.differentiable (by simp) x).hasFDerivAt)
      change fderiv ℝ (⇑c ∘ ψ) x m = _
      rw [hC.fderiv]
      change conj (inner ℂ (b i) (ψm x)) = _
      exact inner_conj_symm _ _
    have hV := congrArg (fun D : 𝓢'(Spatial,ComplexForm) => D θ)
      (EuclideanDerivatives.derivative_is_weakDerivative m u)
    change (v : 𝓢'(Spatial,ComplexForm)) θ =
      (∂_{m} (w : 𝓢'(Spatial,ComplexForm))) θ at hV
    rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at hV
    have hvI : Integrable (fun x => θ x • v x) spaceVol :=
      memLp_one_iff_integrable.mp ((θ.memLp 2 spaceVol).smul (Lp.memLp v))
    have hwI : Integrable (fun x => (∂_{m} θ) x • w x) spaceVol :=
      memLp_one_iff_integrable.mp (((∂_{m} θ).memLp 2 spaceVol).smul (Lp.memLp w))
    have he := congrArg l hV
    rw [map_neg, ← l.integral_comp_comm hvI, ← l.integral_comp_comm hwI] at he
    simpa only [map_smul, hθ, hDθ, l, innerSL_apply_apply, smul_eq_mul] using he
  have hI (a c : Spatial → ComplexForm) (ha : MemLp a 2 spaceVol) (hc : MemLp c 2 spaceVol)
      (i : Fin (Module.finrank ℂ ComplexForm)) :
      Integrable (fun x => inner ℂ (a x) (b i) * inner ℂ (b i) (c x)) spaceVol := by
    let l := innerSL ℂ (b i)
    let r := Complex.conjCLE.toContinuousLinearMap.comp (l.restrictScalars ℝ)
    have hr : (fun x => r (a x)) = fun x => inner ℂ (a x) (b i) := by
      funext x
      change conj (inner ℂ (b i) (a x)) = _
      exact inner_conj_symm _ _
    have h1 : MemLp (fun x => inner ℂ (a x) (b i)) 2 spaceVol := by
      rw [← hr]
      exact ha.continuousLinearMap_comp r
    have h2 : MemLp (fun x => inner ℂ (b i) (c x)) 2 spaceVol := hc.continuousLinearMap_comp l
    exact h1.integrable_mul h2
  have he : (∫ x, inner ℂ (ψ x) (v x) ∂spaceVol) =
      -(∫ x, inner ℂ (ψm x) (w x) ∂spaceVol) := by
    have hSum (f g : Spatial → ComplexForm) :
        (fun x => inner ℂ (f x) (g x)) =
          fun x => ∑ i, inner ℂ (f x) (b i) * inner ℂ (b i) (g x) :=
      funext (fun x => (b.sum_inner_mul_inner (f x) (g x)).symm)
    rw [hSum ψ v, hSum ψm w,
      integral_finsetSum _ (fun i _ => hI ψ v hψLp (Lp.memLp v) i),
      integral_finsetSum _ (fun i _ => hI ψm w hψmLp (Lp.memLp w) i)]
    simp_rw [hPart]
    rw [Finset.sum_neg_distrib]
  simpa only [← integral_conj, map_neg, inner_conj_symm] using congrArg (starRingEnd ℂ) he

run_cmd recordBoundary "ORIGINAL_SPATIAL_COMPLEX_SCHWARTZ_WEAK_PAIRING"
private def timeCoefficient (b : SpaceLp) (U : ℝ × Spatial → ComplexForm) (t : ℝ) : ℂ :=
  ∫ x, inner ℂ (b x) (U (t,x)) ∂spaceVol

private theorem timeCoefficient_apply (b : SpaceLp) (U : ℝ × Spatial → ComplexForm)
    (hU : Continuous U) (hK : HasCompactSupport U) (t : ℝ) :
    inner ℂ b (timeSliceLp U hU hK t) = timeCoefficient b U t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeSliceLp_apply U hU hK t] with x hx
  rw [hx]

private theorem timeCoefficient_compact (b : SpaceLp) {U : ℝ × Spatial → ComplexForm}
    (hK : HasCompactSupport U) : HasCompactSupport (timeCoefficient b U) := by
  apply (hK.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hK.image continuous_fst).isClosed
  intro t ht
  by_contra hn
  apply ht
  unfold timeCoefficient
  have hZero (x : Spatial) : U (t,x) = 0 :=
    notMem_support.mp (fun h => hn ⟨(t,x), subset_closure h, rfl⟩)
  simp only [hZero, inner_zero_right, integral_zero]

private theorem timeCoefficient_hasDerivAt (b : SpaceLp) {U : ℝ × Spatial → ComplexForm}
    (hU : ContDiff ℝ ∞ U) (hK : HasCompactSupport U) (t : ℝ) :
    HasDerivAt (timeCoefficient b U) (timeCoefficient b (timePartial U) t) t := by
  let Q : Set Spatial := Prod.snd '' tsupport U
  have hQ : IsCompact Q := hK.image continuous_snd
  letI : IsFiniteMeasure (spaceVol.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  let V := timePartial U
  have hV : ContDiff ℝ ∞ V := contDiff_direction U hU (1,0)
  have hVc : HasCompactSupport V := hK.fderiv_apply ℝ (1,0)
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuous hV.continuous
  let bound : Spatial → ℝ := Q.indicator (fun x => ‖b x‖ * C)
  have hbLp : MemLp (fun x : Spatial => b x) 2 (spaceVol.restrict Q) :=
    (Lp.memLp b).mono_measure Measure.restrict_le_self
  have hbInt : Integrable (fun x : Spatial => b x) (spaceVol.restrict Q) :=
    hbLp.integrable (by norm_num)
  have hB : Integrable bound spaceVol :=
    (integrable_indicator_iff hQ.isClosed.measurableSet).mpr (hbInt.norm.mul_const C)
  have hMeas (W : ℝ × Spatial → ComplexForm) (hW : Continuous W)
      (hWc : HasCompactSupport W) (s : ℝ) :
      Integrable (fun x => inner ℂ (b x) (W (s,x))) spaceVol :=
    pairingLp_integrable (Lp.memLp b) (timeSlice_memLp W hW hWc s)
  have hLe : ∀ᵐ x ∂spaceVol, ∀ s ∈ (univ : Set ℝ), ‖inner ℂ (b x) (V (s,x))‖ ≤ bound x := by
    filter_upwards with x
    intro s _
    by_cases hx : x ∈ Q
    · rw [show bound x = ‖b x‖ * C from indicator_of_mem hx _]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC (s,x)) (norm_nonneg _))
    · have hz : V (s,x) = 0 := by
        apply notMem_support.mp
        intro hv
        exact hx ⟨(s,x), (tsupport_fderiv_apply_subset ℝ (1,0)) (subset_closure hv), rfl⟩
      rw [hz, inner_zero_right, norm_zero, show bound x = 0 from indicator_of_notMem hx _]
  have hDeriv : ∀ᵐ x ∂spaceVol, ∀ s ∈ (univ : Set ℝ),
      HasDerivAt (fun t => inner ℂ (b x) (U (t,x))) (inner ℂ (b x) (V (s,x))) s := by
    filter_upwards with x
    intro s _
    exact ((innerSL ℂ (b x)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (timePartial_hasDerivAt hU x s)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => inner ℂ (b x) (U (s,x))) (F' := fun s x => inner ℂ (b x) (V (s,x)))
    (x₀ := t) (s := univ) univ_mem
    (Eventually.of_forall (fun s => (hMeas U hU.continuous hK s).aestronglyMeasurable))
    (hMeas U hU.continuous hK t) (hMeas V hV.continuous hVc t).aestronglyMeasurable hLe hB hDeriv).2

private theorem timeCoefficient_contDiff (b : SpaceLp) {U : ℝ × Spatial → ComplexForm}
    (hU : ContDiff ℝ ∞ U) (hK : HasCompactSupport U) : ContDiff ℝ ∞ (timeCoefficient b U) := by
  have hNat (n : ℕ) :
      ∀ (U : ℝ × Spatial → ComplexForm), ContDiff ℝ ∞ U → HasCompactSupport U →
        ContDiff ℝ n (timeCoefficient b U) := by
    induction n with
    | zero =>
      intro W hW hWc
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun t => (timeCoefficient_hasDerivAt b hW hWc t).continuousAt))
    | succ n ih =>
      intro W hW hWc
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (timeCoefficient_hasDerivAt b hW hWc t).differentiableAt, by simp, ?_⟩
      rw [show deriv (timeCoefficient b W) = timeCoefficient b (timePartial W) by
        funext t
        exact (timeCoefficient_hasDerivAt b hW hWc t).deriv]
      exact ih _ (contDiff_direction W hW (1,0)) (hWc.fderiv_apply ℝ (1,0))
  exact contDiff_iff_forall_nat_le.mpr (fun n _ => hNat n U hU hK)

run_cmd recordBoundary "SAME_SPATIAL_TEST_COEFFICIENTS_SMOOTH_AND_EXACT_TIME_DERIVATIVE"
private abbrev TimeLp (V : Type*) [NormedAddCommGroup V] := Lp V 2 timeVol

private def modeEval {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ι ℂ V) (j : ι) : V →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ι => ℂ) 2 j).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap

private theorem modeEval_value {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ι ℂ V) (j : ι) (x : V) : modeEval b j x = b.repr x j := rfl

private theorem mode_memLp {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ι ℂ V) (j : ι) {f : ℝ → V} (hf : MemLp f 2 timeVol) :
    MemLp (fun t => b.repr (f t) j) 2 timeVol :=
  hf.continuousLinearMap_comp (modeEval b j)

private def finiteModes {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ι ℂ V) (n : Finset ι) : V →L[ℂ] V :=
  ∑ j ∈ n, (modeEval b j).smulRight (b j)

private theorem finiteModes_value {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ι ℂ V) (n : Finset ι) (x : V) :
    finiteModes b n x = ∑ j ∈ n, b.repr x j • b j := by
  simp only [finiteModes,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,modeEval_value]

private theorem finiteModes_norm {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ι ℂ V) (n : Finset ι) (x : V) : ‖finiteModes b n x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have h : ‖finiteModes b n x‖ ^ 2 = ∑ j ∈ n, ‖b.repr x j‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),finiteModes_value,b.orthonormal.inner_sum]
    simp only [map_sum,RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]
  rw [h]
  simpa only [b.repr_apply_apply] using
    b.orthonormal.sum_inner_products_le (s := n) x

private theorem finite_modes_pairing_limit {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [Countable ι] (b : HilbertBasis ι ℂ V) (g : TimeLp V) {v : ℝ → V}
    (hv : MemLp v 2 timeVol) :
    Tendsto (fun n : Finset ι => ∑ j ∈ n,
      ∫ t, conj (b.repr (g t) j) * b.repr (v t) j ∂timeVol)
      atTop (nhds (∫ t, inner ℂ (g t) (v t) ∂timeVol)) := by
  let G (n : Finset ι) (t : ℝ) := inner ℂ (g t) (finiteModes b n (v t))
  let bound (t : ℝ) := ‖g t‖ * ‖v t‖
  have hB : Integrable bound timeVol := (Lp.memLp g).norm.integrable_mul hv.norm
  have hM (n : Finset ι) : AEStronglyMeasurable (G n) timeVol :=
    (Lp.aestronglyMeasurable g).inner
      ((hv.continuousLinearMap_comp (finiteModes b n)).aestronglyMeasurable)
  have hBound (n : Finset ι) : ∀ᵐ t ∂timeVol, ‖G n t‖ ≤ bound t := by
    filter_upwards with t
    exact (norm_inner_le_norm (g t) (finiteModes b n (v t))).trans
      (mul_le_mul_of_nonneg_left (finiteModes_norm b n (v t)) (norm_nonneg _))
  have hPt (t : ℝ) : Tendsto (fun n => G n t) atTop (nhds (inner ℂ (g t) (v t))) := by
    have hV : Tendsto (fun n => finiteModes b n (v t)) atTop (nhds (v t)) := by
      simpa only [finiteModes_value, HasSum, SummationFilter.unconditional_filter] using (b.hasSum_repr (v t))
    exact (((innerSL ℂ (g t)).continuous).tendsto (v t)).comp hV
  have hLim := tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hM)
    (Eventually.of_forall hBound) hB (ae_of_all _ hPt)
  have hInt (j : ι) :
      Integrable (fun t => conj (b.repr (g t) j) * b.repr (v t) j) timeVol :=
    (mode_memLp b j (Lp.memLp g)).star.integrable_mul (mode_memLp b j hv)
  have hRead (n : Finset ι) : (∫ t, G n t ∂timeVol) =
      ∑ j ∈ n, ∫ t, conj (b.repr (g t) j) * b.repr (v t) j ∂timeVol := by
    have ht (t : ℝ) : G n t =
        ∑ j ∈ n, conj (b.repr (g t) j) * b.repr (v t) j := by
      simp only [G,finiteModes_value,inner_sum,inner_smul_right,b.repr_apply_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_conj_symm]
      exact mul_comm _ _
    simp_rw [ht]
    exact integral_finsetSum _ (fun j _ => hInt j)
  simpa only [hRead] using hLim

run_cmd recordBoundary "ACTUAL_FINITE_HILBERT_TESTS_CONVERGE_IN_PAIRING"

private theorem deriv_of_linear_read {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {f : ℝ → E}
    (hf : Differentiable ℝ f) :
    deriv (fun t => A (f t)) = fun t => A (deriv f t) := by
  funext t
  exact (A.hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt).deriv

private theorem split_complex_test_integral (g ψ : ℝ → ℂ)
    (hg : MemLp g 2 timeVol) (hψ : MemLp ψ 2 timeVol) :
    (∫ t, conj (g t) * ψ t ∂timeVol) =
      (∫ t, conj (g t) * ((ψ t).re : ℂ) ∂timeVol) +
        (∫ t, conj (g t) * ((ψ t).im : ℂ) ∂timeVol) * Complex.I := by
  have hRe : MemLp (fun t => ((ψ t).re : ℂ)) 2 timeVol :=
    hψ.continuousLinearMap_comp (Complex.ofRealCLM.comp Complex.reCLM)
  have hIm : MemLp (fun t => ((ψ t).im : ℂ)) 2 timeVol :=
    hψ.continuousLinearMap_comp (Complex.ofRealCLM.comp Complex.imCLM)
  have hA : Integrable (fun t => conj (g t) * ((ψ t).re : ℂ)) timeVol :=
    hg.star.integrable_mul hRe
  have hB : Integrable (fun t => conj (g t) * ((ψ t).im : ℂ)) timeVol :=
    hg.star.integrable_mul hIm
  rw [← integral_mul_const,← integral_add hA (hB.mul_const Complex.I)]
  apply integral_congr_ae
  filter_upwards with t
  change conj (g t) * ψ t =
    conj (g t) * ((ψ t).re : ℂ) + (conj (g t) * ((ψ t).im : ℂ)) * Complex.I
  conv_lhs => rw [← Complex.re_add_im (ψ t),mul_add,← mul_assoc]

private theorem conjugated_real_weak_test (g g' : ℝ → ℂ) (φ : ℝ → ℝ)
    (h : (∫ t, g' t * (φ t : ℂ) ∂timeVol) =
      -(∫ t, g t * ((deriv φ t : ℝ) : ℂ) ∂timeVol)) :
    (∫ t, conj (g' t) * (φ t : ℂ) ∂timeVol) =
      -(∫ t, conj (g t) * ((deriv φ t : ℝ) : ℂ) ∂timeVol) := by
  simpa only [map_neg,← integral_conj,map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) h

private theorem complex_time_weak_test (g g' ψ : ℝ → ℂ)
    (hg : MemLp g 2 timeVol) (hg' : MemLp g' 2 timeVol)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hWeak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, g' t * (φ t : ℂ) ∂timeVol) =
        -(∫ t, g t * ((deriv φ t : ℝ) : ℂ) ∂timeVol)) :
    (∫ t, conj (g' t) * ψ t ∂timeVol) =
      -(∫ t, conj (g t) * deriv ψ t ∂timeVol) := by
  let ψR (t : ℝ) := (ψ t).re
  let ψI (t : ℝ) := (ψ t).im
  have hR : ContDiff ℝ ∞ ψR := Complex.reCLM.contDiff.comp hψ
  have hI : ContDiff ℝ ∞ ψI := Complex.imCLM.contDiff.comp hψ
  have hcR : HasCompactSupport ψR := hc.comp_left (g := Complex.reCLM) (map_zero _)
  have hcI : HasCompactSupport ψI := hc.comp_left (g := Complex.imCLM) (map_zero _)
  have h0 := conjugated_real_weak_test g g' ψR (hWeak ψR hR hcR)
  have h1 := conjugated_real_weak_test g g' ψI (hWeak ψI hI hcI)
  have hR' : deriv ψR = fun t => (deriv ψ t).re :=
    deriv_of_linear_read Complex.reCLM (hψ.differentiable (by simp))
  have hI' : deriv ψI = fun t => (deriv ψ t).im :=
    deriv_of_linear_read Complex.imCLM (hψ.differentiable (by simp))
  rw [hR'] at h0
  rw [hI'] at h1
  have hLp : MemLp ψ 2 timeVol := hψ.continuous.memLp_of_hasCompactSupport hc
  have hDeriv : MemLp (deriv ψ) 2 timeVol :=
    (hψ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
  rw [split_complex_test_integral g' ψ hg' hLp,
    split_complex_test_integral g (deriv ψ) hg hDeriv]
  change (∫ t, conj (g' t) * (ψR t : ℂ) ∂timeVol) +
    (∫ t, conj (g' t) * (ψI t : ℂ) ∂timeVol) * Complex.I = _
  rw [h0,h1]
  ring


private theorem hilbertBasis_countable_index {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [TopologicalSpace.SeparableSpace V] (b : HilbertBasis ι ℂ V) : Countable ι := by
  classical
  let ball (i : ι) := Metric.ball (b i) (1/3 : ℝ)
  have hDist (i j : ι) (hij : i ≠ j) : 1 ≤ dist (b i) (b j) := by
    have hO := orthonormal_iff_ite.mp b.orthonormal
    calc
      1 = ‖inner ℂ (b i) (b i - b j)‖ := by
        rw [inner_sub_right, hO i i, hO i j]
        simp [hij]
      _ ≤ ‖b i‖ * ‖b i - b j‖ := norm_inner_le_norm _ _
      _ = dist (b i) (b j) := by rw [b.orthonormal.norm_eq_one, one_mul, dist_eq_norm]
  have hd : Pairwise (Disjoint on ball) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hi : dist (b i) x < 1/3 := by rwa [dist_comm]
    have hj : dist x (b j) < 1/3 := hy
    linarith [dist_triangle (b i) x (b j), hDist i j hij]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

private theorem scalar_mode_weak {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ι ℂ V) (j : ι)
    (g g' : TimeLp V) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hWeak : (∫ t, φ t • g' t ∂timeVol) = -(∫ t, deriv φ t • g t ∂timeVol)) :
    (∫ t, b.repr (g' t) j * (φ t : ℂ) ∂timeVol) =
      -(∫ t, b.repr (g t) j * ((deriv φ t : ℝ) : ℂ) ∂timeVol) := by
  let A := (modeEval b j).restrictScalars ℝ
  have hφLp : MemLp φ 2 timeVol := hφ.continuous.memLp_of_hasCompactSupport hc
  have hφ'Lp : MemLp (deriv φ) 2 timeVol :=
    (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
  have hI : Integrable (fun t => φ t • g' t) timeVol :=
    memLp_one_iff_integrable.mp (hφLp.smul (Lp.memLp g'))
  have hI' : Integrable (fun t => deriv φ t • g t) timeVol :=
    memLp_one_iff_integrable.mp (hφ'Lp.smul (Lp.memLp g))
  have h := congrArg A hWeak
  rw [map_neg, ← A.integral_comp_comm hI, ← A.integral_comp_comm hI'] at h
  have hA (v : V) : A v = b.repr v j := rfl
  have hAr (r : ℝ) (v : V) : A (r • v) = b.repr v j * (r : ℂ) := by
    calc
      A (r • v) = r • A v := map_smul A r v
      _ = _ := by rw [hA, Complex.real_smul, mul_comm]
  simpa only [hAr] using h

private theorem weak_time_pairing_for_slices {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Countable ι] (b : HilbertBasis ι ℂ V)
    (g g' : TimeLp V) (v w : ℝ → V) (hv : MemLp v 2 timeVol) (hw : MemLp w 2 timeVol)
    (hφ : ∀ j, ContDiff ℝ ∞ (fun t => b.repr (v t) j))
    (hc : ∀ j, HasCompactSupport (fun t => b.repr (v t) j))
    (hD : ∀ j, deriv (fun t => b.repr (v t) j) = fun t => b.repr (w t) j)
    (hWeak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, φ t • g' t ∂timeVol) = -(∫ t, deriv φ t • g t ∂timeVol)) :
    (∫ t, inner ℂ (g' t) (v t) ∂timeVol) =
      -(∫ t, inner ℂ (g t) (w t) ∂timeVol) := by
  have hMode (j : ι) : (∫ t, conj (b.repr (g' t) j) * b.repr (v t) j ∂timeVol) =
      -(∫ t, conj (b.repr (g t) j) * b.repr (w t) j ∂timeVol) := by
    have h := complex_time_weak_test (fun t => b.repr (g t) j) (fun t => b.repr (g' t) j)
      (fun t => b.repr (v t) j) (mode_memLp b j (Lp.memLp g)) (mode_memLp b j (Lp.memLp g'))
      (hφ j) (hc j) (fun φ hφ hc => scalar_mode_weak b j g g' φ hφ hc (hWeak φ hφ hc))
    rw [hD j] at h
    exact h
  have hLeft := finite_modes_pairing_limit b g' hv
  have hRight := (finite_modes_pairing_limit b g hw).neg
  have hEq : (fun n : Finset ι => ∑ j ∈ n,
        ∫ t, conj (b.repr (g' t) j) * b.repr (v t) j ∂timeVol) =
      (fun n : Finset ι => -(∑ j ∈ n,
        ∫ t, conj (b.repr (g t) j) * b.repr (w t) j ∂timeVol)) := by
    funext n
    simp_rw [hMode, Finset.sum_neg_distrib]
  rw [hEq] at hLeft
  exact tendsto_nhds_unique hLeft hRight

run_cmd recordBoundary "FINITE_HILBERT_TIME_TESTS_AND_DOMINATED_PAIRING"
private theorem lp_comp_norm {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (D : A →L[ℂ] B) (h : ℝ → A) (hh : MemLp h 2 timeVol)
    (hD : MemLp (D ∘ h) 2 timeVol) :
    ‖hD.toLp (D ∘ h)‖ ≤ ‖D‖ * ‖hh.toLp h‖ := by
  have he : hD.toLp (D ∘ h) = D.compLp (hh.toLp h) := by
    apply Lp.ext
    filter_upwards [hD.coeFn_toLp, D.coeFn_compLp (hh.toLp h), hh.coeFn_toLp] with t h1 h2 h3
    exact h1.trans ((congrArg D h3).symm.trans h2.symm)
  rw [he]
  exact D.norm_compLp_le _

private theorem unit_euclidean_direction (i : Fin 3) :
    ‖(EuclideanSpace.single i (1 : ℝ) : Spatial)‖ = 1 := by
  calc
    ‖(EuclideanSpace.single i (1 : ℝ) : Spatial)‖ = ‖(1 : ℝ)‖ :=
      PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) i 1
    _ = 1 := norm_one

private theorem joint_derivative_profile_norm
    (J : TimeLp SpaceLp ≃ₗᵢ[ℂ] ProductLp)
    (m : Spatial) (hm : ‖m‖ = 1) (h : ℝ → SpatialH1)
    (hh : MemLp h 2 timeVol)
    (hd : MemLp (fun t => EuclideanDerivatives.derivative m (h t)) 2 timeVol) :
    ‖J (hd.toLp (fun t => EuclideanDerivatives.derivative m (h t)))‖ ≤
      (2 * Real.pi) * ‖hh.toLp h‖ := by
  let D : SpatialH1 →L[ℂ] SpaceLp := EuclideanDerivatives.derivative m
  have hD : ‖D‖ ≤ 2 * Real.pi := by
    have ht := EuclideanDerivatives.norm_derivative_le (F := ComplexForm) m
    simpa only [hm, mul_one] using ht
  calc
    _ = ‖hd.toLp (D ∘ h)‖ := J.norm_map _
    _ ≤ ‖D‖ * ‖hh.toLp h‖ := lp_comp_norm D h hh hd
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)

run_cmd recordBoundary "EXACT_ORIGINAL_ANGULAR_PROFILE_NORM_BOUND"

private theorem given_profile_slices
    (J : TimeLp SpaceLp ≃ₗᵢ[ℂ] ProductLp)
    (hJ : ∀ f : TimeLp SpaceLp, ∀ᵐ t ∂timeVol,
      (fun x : Spatial => J f (t,x)) =ᵐ[spaceVol] fun x => f t x)
    (f : ℝ → SpaceLp) (hf : MemLp f 2 timeVol) :
    ∀ᵐ t ∂timeVol, (fun x : Spatial => J (hf.toLp f) (t,x)) =ᵐ[spaceVol] fun x => f t x := by
  filter_upwards [hJ (hf.toLp f), hf.coeFn_toLp] with t hl hr
  filter_upwards [hl] with x hx
  exact hx.trans (congrArg (fun v : SpaceLp => v x) hr)

private theorem joint_test_slices
    (J : TimeLp SpaceLp ≃ₗᵢ[ℂ] ProductLp)
    (hJ : ∀ h : ProductLp, ∀ᵐ t ∂timeVol,
      (fun x : Spatial => J.symm h t x) =ᵐ[spaceVol] fun x => h (t,x))
    (U : ℝ × Spatial → ComplexForm)
    (hU : Continuous U) (hK : HasCompactSupport U) (hLp : MemLp U 2 (timeVol.prod spaceVol)) :
    (fun t => J.symm (hLp.toLp U) t) =ᵐ[timeVol] timeSliceLp U hU hK := by
  have hJoint := Measure.ae_ae_of_ae_prod hLp.coeFn_toLp
  filter_upwards [hJ (hLp.toLp U), hJoint] with t hj hl
  apply Lp.ext
  filter_upwards [hj, hl, timeSliceLp_apply U hU hK t] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

private theorem sliceLp_inner_actual (g : SpaceLp) (U : ℝ × Spatial → ComplexForm)
    (hU : Continuous U) (hK : HasCompactSupport U) (t : ℝ) :
    inner ℂ g (timeSliceLp U hU hK t) =
      ∫ x : Spatial, inner ℂ (g x) (U (t,x)) ∂spaceVol :=
  timeCoefficient_apply g U hU hK t

private theorem same_product_weak_tests
    (J : TimeLp SpaceLp ≃ₗᵢ[ℂ] ProductLp)
    (hI : ∀ h : ProductLp, ∀ᵐ t ∂timeVol,
      (fun x : Spatial => J.symm h t x) =ᵐ[spaceVol] fun x => h (t,x))
    (hInner : ∀ f g : TimeLp SpaceLp,
      Integrable (fun z : ℝ × Spatial => inner ℂ (J f z) (J g z)) (timeVol.prod spaceVol) ∧
      Integrable (fun t : ℝ => inner ℂ (f t) (g t)) timeVol ∧
      (∫ z : ℝ × Spatial, inner ℂ (J f z) (J g z) ∂(timeVol.prod spaceVol)) =
        ∫ t : ℝ, inner ℂ (f t) (g t) ∂timeVol)
    (d : Fin 3 → Spatial) (h : ℝ → SpatialH1) (ht : ℝ → SpaceLp)
    (hTime : MemLp ht 2 timeVol)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t : ℝ, φ t • ht t ∂timeVol) =
        -(∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂timeVol)) :
    let val := fun t => EuclideanDerivatives.value (h t);
    let spatialJet := fun i t => EuclideanDerivatives.derivative (d i) (h t);
    ∀ (hv : MemLp val 2 timeVol) (hd : ∀ i, MemLp (spatialJet i) 2 timeVol),
      let u := J (hv.toLp val);
      let ut := J (hTime.toLp ht);
      let ux := fun i => J ((hd i).toLp (spatialJet i));
      let Z := WithLp 2 (ℝ × Spatial);
      let pack : ℝ × Spatial → Z := WithLp.toLp 2;
      let dtDir := pack ((1 : ℝ), (0 : Spatial));
      let dxDir := fun i : Fin 3 => pack ((0 : ℝ), d i);
      ∀ ψ : Z → ComplexForm, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        let Φ := ψ ∘ pack;
        let Dt := fun p : ℝ × Spatial => fderiv ℝ ψ (pack p) dtDir;
        let Dx := fun (i : Fin 3) (p : ℝ × Spatial) => fderiv ℝ ψ (pack p) (dxDir i);
        MemLp Φ 2 (timeVol.prod spaceVol) ∧ MemLp Dt 2 (timeVol.prod spaceVol) ∧
        (∀ i, MemLp (Dx i) 2 (timeVol.prod spaceVol)) ∧
        ((∫ p : ℝ × Spatial, inner ℂ (ut p) (Φ p) ∂(timeVol.prod spaceVol)) =
          -(∫ p : ℝ × Spatial, inner ℂ (u p) (Dt p) ∂(timeVol.prod spaceVol))) ∧
        ∀ i : Fin 3,
          (∫ p : ℝ × Spatial, inner ℂ (ux i p) (Φ p) ∂(timeVol.prod spaceVol)) =
            -(∫ p : ℝ × Spatial, inner ℂ (u p) (Dx i p) ∂(timeVol.prod spaceVol)) := by
  intro val spatialJet hv hd u ut ux Z pack dtDir dxDir
  let dt := timeVol
  let dx := spaceVol
  let M := dt.prod dx
  let X := SpaceLp
  let Time := TimeLp X
  run_tac liftM (recordBoundary "TYPED_JOINT_TEST_INPUTS")
  intro ψ hψ hK Φ Dt Dx
  let equiv := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Spatial).symm
  have hΦ : ContDiff ℝ ∞ Φ := hψ.comp equiv.contDiff
  have hΦK : HasCompactSupport Φ := hK.comp_homeomorph equiv.toHomeomorph
  run_tac liftM (recordBoundary "EXACT_WITHLP_TEST_PULLBACK")
  have hDir (p v : ℝ × Spatial) : fderiv ℝ Φ p v = fderiv ℝ ψ (pack p) (pack v) := by
    have hφ := ((hψ.differentiable (by simp) (pack p)).hasFDerivAt).comp p
      equiv.toContinuousLinearMap.hasFDerivAt
    exact congrArg (fun A : (ℝ × Spatial) →L[ℝ] ComplexForm => A v) hφ.fderiv
  let Φt := timePartial Φ
  let Φx (i : Fin 3) : ℝ × Spatial → ComplexForm := fun p => fderiv ℝ Φ p (0,d i)
  have hΦt : ContDiff ℝ ∞ Φt := contDiff_direction Φ hΦ (1,0)
  have hΦx (i : Fin 3) : ContDiff ℝ ∞ (Φx i) := contDiff_direction Φ hΦ (0,d i)
  have hΦtK : HasCompactSupport Φt := hΦK.fderiv_apply ℝ (1,0)
  have hΦxK (i : Fin 3) : HasCompactSupport (Φx i) := hΦK.fderiv_apply ℝ (0,d i)
  have hDt : Dt = Φt := funext (fun p => (hDir p (1,0)).symm)
  have hDx (i : Fin 3) : Dx i = Φx i := funext (fun p => (hDir p (0,d i)).symm)
  have hΦLp : MemLp Φ 2 M := compact_joint_memLp Φ hΦ.continuous hΦK
  have hΦtLp : MemLp Φt 2 M := compact_joint_memLp Φt hΦt.continuous hΦtK
  have hΦxLp (i : Fin 3) : MemLp (Φx i) 2 M := compact_joint_memLp _ (hΦx i).continuous (hΦxK i)
  run_tac liftM (recordBoundary "EXACT_TEST_SUPPORT_AND_SPACETIME_L2")
  have hTestMem (U : ℝ × Spatial → ComplexForm) (hU : Continuous U)
      (hK : HasCompactSupport U) (hL : MemLp U 2 M) :
      MemLp (timeSliceLp U hU hK) 2 dt := by
    exact (memLp_congr_ae (joint_test_slices J hI U hU hK hL)).mp (Lp.memLp _)
  have hPair (f : Time) (U : ℝ × Spatial → ComplexForm) (hU : Continuous U)
      (hK : HasCompactSupport U) (hL : MemLp U 2 M) :
      (∫ p, inner ℂ (J f p) (U p) ∂M) =
        ∫ t, inner ℂ (f t) (timeSliceLp U hU hK t) ∂dt := by
    let a := J.symm (hL.toLp U)
    have hA : J a = hL.toLp U := J.apply_symm_apply _
    have hP := (hInner f a).2.2
    rw [hA] at hP
    calc
      _ = ∫ p, inner ℂ (J f p) (hL.toLp U p) ∂M := by
        apply integral_congr_ae
        filter_upwards [hL.coeFn_toLp] with p hp
        rw [hp]
      _ = ∫ t, inner ℂ (f t) (a t) ∂dt := hP
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [joint_test_slices J hI U hU hK hL] with t ht
        exact congrArg (fun x => inner ℂ (f t) x) ht
  run_tac liftM (recordBoundary "EXACT_SAME_PRODUCT_TEST_PAIRINGS")
  refine ⟨hΦLp, hDt.symm ▸ hΦtLp, fun i => (hDx i).symm ▸ hΦxLp i, ?_, ?_⟩
  · run_tac liftM (recordBoundary "EXACT_PRODUCT_COMPACT_TESTS_AND_ALL_DIRECTIONS")
    rw [hDt, hPair (hTime.toLp ht) Φ hΦ.continuous hΦK hΦLp,
      hPair (hv.toLp val) Φt hΦt.continuous hΦtK hΦtLp]
    letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
    letI : IsSeparable dx := isSeparable_of_sigmaFinite dx
    letI : SecondCountableTopology X := Lp.SecondCountableTopology (E := ComplexForm) (μ := dx) (p := 2)
    obtain ⟨Idx,basis,_⟩ := exists_hilbertBasis ℂ X
    letI : Countable Idx := hilbertBasis_countable_index basis
    let χ := timeSliceLp Φ hΦ.continuous hΦK
    let χt := timeSliceLp Φt hΦt.continuous hΦtK
    have hCoeff (j : Idx) : (fun t => basis.repr (χ t) j) = timeCoefficient (basis j) Φ := by
      funext t
      exact (basis.repr_apply_apply _ _).trans (timeCoefficient_apply (basis j) Φ _ _ t)
    have hCoeffT (j : Idx) : (fun t => basis.repr (χt t) j) = timeCoefficient (basis j) Φt := by
      funext t
      exact (basis.repr_apply_apply _ _).trans (timeCoefficient_apply (basis j) Φt _ _ t)
    refine weak_time_pairing_for_slices basis (hv.toLp val) (hTime.toLp ht) χ χt
      (hTestMem Φ hΦ.continuous hΦK hΦLp) (hTestMem Φt hΦt.continuous hΦtK hΦtLp) ?_ ?_ ?_ ?_
    · intro j
      rw [hCoeff j]
      exact timeCoefficient_contDiff (basis j) hΦ hΦK
    · intro j
      rw [hCoeff j]
      exact timeCoefficient_compact (basis j) hΦK
    · intro j
      rw [hCoeff j, hCoeffT j]
      funext t
      exact (timeCoefficient_hasDerivAt (basis j) hΦ hΦK t).deriv
    · run_tac liftM (recordBoundary "EXACT_HILBERT_TIME_CUTOFF_MODE_TESTS")
      intro a ha hAc
      calc
        _ = ∫ t, a t • ht t ∂dt := by
          apply integral_congr_ae
          filter_upwards [hTime.coeFn_toLp] with t h
          rw [h]
        _ = -(∫ t, deriv a t • val t ∂dt) := hWeak a ha hAc
        _ = _ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hv.coeFn_toLp] with t h
          rw [h]
  · run_tac liftM (recordBoundary "EXACT_SPATIAL_PRODUCT_TESTS")
    intro i
    rw [hDx i, hPair ((hd i).toLp (spatialJet i)) Φ hΦ.continuous hΦK hΦLp,
      hPair (hv.toLp val) (Φx i) (hΦx i).continuous (hΦxK i) (hΦxLp i)]
    have hpt (t : ℝ) : inner ℂ (spatialJet i t) (timeSliceLp Φ hΦ.continuous hΦK t) =
        -inner ℂ (val t) (timeSliceLp (Φx i) (hΦx i).continuous (hΦxK i) t) := by
      rw [sliceLp_inner_actual, sliceLp_inner_actual]
      have he := spatial_weak_inner (h t) (d i) (fun x => Φ (t,x))
        (hΦ.comp (contDiff_const.prodMk contDiff_id)) (timeSlice_compact hΦK t)
      have he' : (∫ x, inner ℂ (spatialJet i t x) (Φ (t,x)) ∂spaceVol) =
          -(∫ x, inner ℂ (val t x) (fderiv ℝ (fun y => Φ (t,y)) x (d i)) ∂spaceVol) := he
      refine he'.trans (congrArg Neg.neg ?_)
      apply integral_congr_ae
      filter_upwards with x
      exact congrArg (fun q => inner ℂ (val t x) q) (spatialPartial_fderiv hΦ (d i) t x)
    calc
      _ = ∫ t, inner ℂ (spatialJet i t) (timeSliceLp Φ hΦ.continuous hΦK t) ∂dt := by
        apply integral_congr_ae
        filter_upwards [(hd i).coeFn_toLp] with t h
        rw [h]
      _ = -(∫ t, inner ℂ (val t) (timeSliceLp (Φx i) (hΦx i).continuous (hΦxK i) t) ∂dt) := by
        simp_rw [hpt, integral_neg]
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hv.coeFn_toLp] with t h
        rw [h]

run_cmd recordBoundary "CHECKED_ALL_SAME_JOINT_TESTS"

end Internal

run_cmd recordBoundary "EXACT_B1264_SLICE_TRANSPORT_AND_PROFILE_BOUND"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_arclength_h1_time_values_have_all_four_product_weak_jets :
  let dt := (volume : Measure ℝ);
let dx := (volume : Measure Spatial);
let M := dt.prod dx;
let X := EuclideanDerivatives.L2 Spatial ComplexForm;
let Time := Lp X 2 dt;
let Joint := Lp ComplexForm 2 M;
∃ J : Time ≃ₗᵢ[ℂ] Joint,
  (∀ f : Time, ∀ᵐ t ∂dt, (fun x : Spatial => J f (t,x)) =ᵐ[dx] fun x => f t x) ∧
  (∀ h : Joint, ∀ᵐ t ∂dt, (fun x : Spatial => J.symm h t x) =ᵐ[dx] fun x => h (t,x)) ∧
  (∀ (h : Joint) (f : Time), (∀ᵐ t ∂dt,
    (fun x : Spatial => h (t,x)) =ᵐ[dx] fun x => f t x) → h = J f) ∧
  (∀ f g : Time,
    Integrable (fun z : ℝ × Spatial => inner ℂ (J f z) (J g z)) M ∧
    Integrable (fun t : ℝ => inner ℂ (f t) (g t)) dt ∧
    (∫ z : ℝ × Spatial, inner ℂ (J f z) (J g z) ∂M) =
      ∫ t : ℝ, inner ℂ (f t) (g t) ∂dt) ∧
  let Z := WithLp 2 (ℝ × Spatial);
  let pack : ℝ × Spatial → Z := WithLp.toLp 2;
  let d := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ);
  let dtDir := pack ((1 : ℝ), (0 : Spatial));
  let dxDir := fun i : Fin 3 => pack ((0 : ℝ), d i);
  ∀ (h : ℝ → SpatialH1) (ht : ℝ → X),
    ∀ hh : MemLp h 2 dt, ∀ hTime : MemLp ht 2 dt,
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t : ℝ, φ t • ht t ∂dt) =
        -(∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂dt)) →
    let val := fun t => EuclideanDerivatives.value (h t);
    let spatialJet := fun (i : Fin 3) t => EuclideanDerivatives.derivative (d i) (h t);
    ∃ (hv : MemLp val 2 dt) (hd : ∀ i, MemLp (spatialJet i) 2 dt),
      let u := J (hv.toLp val);
      let ut := J (hTime.toLp ht);
      let ux := fun i => J ((hd i).toLp (spatialJet i));
      (∀ᵐ t ∂dt, (fun x : Spatial => u (t,x)) =ᵐ[dx] fun x => val t x) ∧
      (∀ᵐ t ∂dt, (fun x : Spatial => ut (t,x)) =ᵐ[dx] fun x => ht t x) ∧
      (∀ i, ∀ᵐ t ∂dt, (fun x : Spatial => ux i (t,x)) =ᵐ[dx] fun x => spatialJet i t x) ∧
      (∀ i, ‖ux i‖ ≤ (2 * Real.pi) * ‖hh.toLp h‖) ∧
      ∀ ψ : Z → ComplexForm, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        let Φ := ψ ∘ pack;
        let Dt := fun p : ℝ × Spatial => fderiv ℝ ψ (pack p) dtDir;
        let Dx := fun (i : Fin 3) (p : ℝ × Spatial) => fderiv ℝ ψ (pack p) (dxDir i);
        MemLp Φ 2 M ∧ MemLp Dt 2 M ∧ (∀ i, MemLp (Dx i) 2 M) ∧
        ((∫ p : ℝ × Spatial, inner ℂ (ut p) (Φ p) ∂M) =
          -(∫ p : ℝ × Spatial, inner ℂ (u p) (Dt p) ∂M)) ∧
        ∀ i : Fin 3,
          (∫ p : ℝ × Spatial, inner ℂ (ux i p) (Φ p) ∂M) =
            -(∫ p : ℝ × Spatial, inner ℂ (u p) (Dx i p) ∂M) := by
  intro dt dx M X Time Joint
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨J,hF,hI,hUnique,hInner⟩ :=
    OriginalASDArclengthTimeProfilesHaveTheirJointMeasuredL2Values.the_actual_arclength_time_L2_is_joint_L2_with_exact_slices
  refine ⟨J,hF,hI,hUnique,hInner,?_⟩
  intro Z pack d dtDir dxDir h ht hh hTime hWeak val spatialJet
  run_tac liftM (recordBoundary "SAME_ORIGINAL_COMPLEX_FUBINI_ISOMETRY")
  have hv : MemLp val 2 dt := hh.continuousLinearMap_comp EuclideanDerivatives.value
  have hd (i : Fin 3) : MemLp (spatialJet i) 2 dt :=
    hh.continuousLinearMap_comp (EuclideanDerivatives.derivative (d i))
  refine ⟨hv,hd,?_⟩
  intro u ut ux
  run_tac liftM (recordBoundary "SAME_VALUE_AND_THREE_L2_PROFILES")
  have hNorm (i : Fin 3) : ‖ux i‖ ≤ (2 * Real.pi) * ‖hh.toLp h‖ :=
    joint_derivative_profile_norm J (d i) (unit_euclidean_direction i) h hh (hd i)
  run_tac liftM (recordBoundary "SAME_EXACT_PROFILE_NORM")
  refine ⟨given_profile_slices J hF val hv, given_profile_slices J hF ht hTime,
    fun i => given_profile_slices J hF (spatialJet i) (hd i), hNorm, ?_⟩
  exact same_product_weak_tests J hI hInner d h ht hTime hWeak hv hd

run_cmd recordBoundary "SAME_THREE_SPATIAL_AND_ONE_TEMPORAL_WEAK_PRODUCT_JETS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDArclengthH1TimeProfilesSupplyTheSameFourProductWeakJets
