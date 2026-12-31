import KnotHolonomy.ProofExecution20261113.OriginalOneCompactCoreMakesEveryLowerActualSlotUniformlySmallOffIt
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalJetNormIsContinuousAndEverySelectedSlotVanishes

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 30000000

open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open private originalMetricVolume_hasFinitePositiveNeighborhoods from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

namespace KnotHolonomy.ProofExecution20261113.OriginalOneUniformLimitFixesThePhysicalValueAtEveryRegularPoint

universe u

/- The estimates use continuity of scalar distances only.  No choice of
a continuous moving basis for the bundle enters the passage to a limit. -/
private theorem everywhere_distance_bound
    {P V : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [NormedAddCommGroup V]
    (μ : Measure P) [Measure.IsOpenPosMeasure μ]
    (u f g : P → V) (a b : ℝ)
    (hf : ∀ᵐ q ∂μ, ‖f q - u q‖ < a)
    (hg : ∀ᵐ q ∂μ, ‖g q - u q‖ < b)
    (hc : Continuous (fun q => ‖f q - g q‖)) :
    ∀ q, dist (f q) (g q) ≤ a + b := by
  have ha : ∀ᵐ q ∂μ, ‖f q - g q‖ ≤ a + b := by
    filter_upwards [hf, hg] with q hq hq'
    calc
      ‖f q - g q‖ = dist (f q) (g q) := (dist_eq_norm _ _).symm
      _ ≤ dist (f q) (u q) + dist (u q) (g q) := dist_triangle _ _ _
      _ = ‖f q - u q‖ + ‖g q - u q‖ := by
        rw [dist_comm (u q) (g q), dist_eq_norm, dist_eq_norm]
      _ ≤ a + b := add_le_add hq.le hq'.le
  have hd : Dense {q | ‖f q - g q‖ ≤ a + b} := Measure.dense_of_ae ha
  have hclosed : IsClosed {q | ‖f q - g q‖ ≤ a + b} :=
    isClosed_le hc continuous_const
  intro q
  rw [dist_eq_norm]
  exact closure_minimal (Subset.rfl) hclosed (hd q)

/- Pass to the limit in the second index with the first one fixed.  This
keeps the original error at every index, including index zero. -/
private theorem point_limit_with_error
    {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (f : ℕ → V) (hf : ∀ i j, dist (f i) (f j) ≤ ε i + ε j) :
    ∃ v : V, Tendsto f atTop (𝓝 v) ∧ ∀ i, ‖f i - v‖ ≤ ε i := by
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    have hev : ∀ᶠ i in atTop, ε i < δ / 2 :=
      hε.eventually (gt_mem_nhds (half_pos hδ))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, ?_⟩
    intro i hi j hj
    calc
      dist (f i) (f j) ≤ ε i + ε j := hf i j
      _ < δ / 2 + δ / 2 := add_lt_add (hN i hi) (hN j hj)
      _ = δ := add_halves δ
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, hv, ?_⟩
  intro i
  have hleft : Tendsto (fun j => dist (f i) (f j)) atTop
      (𝓝 (dist (f i) v)) :=
    tendsto_const_nhds.dist hv
  have hright : Tendsto (fun j => ε i + ε j) atTop (𝓝 (ε i + 0)) :=
    tendsto_const_nhds.add hε
  have hb : dist (f i) v ≤ ε i + 0 :=
    le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall (hf i))
  simpa only [dist_eq_norm, add_zero] using hb

/- There is one exceptional set for the countable family of comparisons
with the given representative.  The pointwise construction of h above
does not depend on which representative was used for these comparisons. -/
private theorem identify_point_limits
    {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
    (μ : Measure P) (u : P → V) (f : ℕ → P → V)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ i, ∀ᵐ q ∂μ, ‖f i q - u q‖ < ε i)
    (h : P → V)
    (hlim : ∀ q, Tendsto (fun i => f i q) atTop (𝓝 (h q))) :
    h =ᵐ[μ] u := by
  have hall : ∀ᵐ q ∂μ, ∀ i, ‖f i q - u q‖ < ε i :=
    ae_all_iff.mpr happrox
  filter_upwards [hall] with q hq
  have hu : Tendsto (fun i => f i q) atTop (𝓝 (u q)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hε.eventually (gt_mem_nhds hδ)] with i hi
    rw [dist_eq_norm]
    exact (hq i).trans hi
  exact tendsto_nhds_unique (hlim q) hu

/- For a fixed test tensor only the real-valued distance functions must
converge uniformly.  Their common modulus is independent of the test. -/
private theorem continuous_distance_to_limit
    {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V]
    (t : P → V) (f : ℕ → P → V) (h : P → V)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ i q, ‖f i q - h q‖ ≤ ε i)
    (hc : ∀ i, Continuous (fun q => ‖t q - f i q‖)) :
    Continuous (fun q => ‖t q - h q‖) := by
  let F : ℕ → P → ℝ := fun i q => dist (t q) (f i q)
  let H : P → ℝ := fun q => dist (t q) (h q)
  have hF : ∀ i, Continuous (F i) := by
    intro i
    simpa only [F, dist_eq_norm] using hc i
  have hU : TendstoUniformly F H atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro δ hδ
    filter_upwards [hε.eventually (gt_mem_nhds hδ)] with i hi
    intro q
    calc
      dist (H q) (F i q) ≤ dist (h q) (f i q) :=
        dist_dist_dist_le_right _ _ _
      _ = ‖f i q - h q‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ ε i := happrox i q
      _ < δ := hi
  have hH : Continuous H :=
    hU.continuous (Eventually.of_forall hF).frequently
  simpa only [H, dist_eq_norm] using hH

private theorem smooth_difference
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ T U : ASDAdjoint.CovariantTensor E 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T - U) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro T U hT hU q index
  apply ((hT q index).sub (hU q index)).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber E) q).linear ℝ hz.2).map_sub _ _

theorem one_uniform_limit_fixes_the_physical_value_at_every_regular_point :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let _M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k;
  let _jet := fun k (b : Core k) => ASDDomains.jetMap E J S.atlas g μ A D 1 k b;
  let _row := fun k (b : Core k) (j : ℕ) => CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (m : ℕ) (_hm : 4 ≤ m) (x : X 1 m),
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
    let ε := fun i : ℕ => 1 / ((i : ℝ) + 1);
    ∃ B : ℕ → Core m, ∃ h : P → NativeCoordinate 1,
      h =ᵐ[μ] ⇑(x.val 0) ∧
      (∀ i q, ‖C (B i).val.val q - h q‖ ≤ ε i) ∧
      (∀ q, Tendsto (fun i => C (B i).val.val q) atTop (𝓝 (h q))) ∧
      ∀ T : ASDAdjoint.CovariantTensor E 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        Continuous (fun q => ‖C T q - h q‖) := by
  classical
  intro K disk ν omega S G P _M
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ X Core _jet _row hGeom hAdj hTan q₀ m hm x C ε
  let Tensor := ASDAdjoint.CovariantTensor E 1
  let Smooth : Tensor → Prop := fun T =>
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T
  let Z : Tensor → P → NativeCoordinate 1 := fun T q =>
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
      ASDDomains.coefficientBasis (fun _ => 1) T 0 q
  have hzero (T : Tensor) (q : P) : Z T q = C T q := by
    have hjet : CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 0 q =
        fun v => T q v := by
      funext v
      change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
      exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
    exact (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
      (fun _ => 1) T 0 q (T q) hjet).trans (one_smul ℝ _)
  have hsub (T U : Tensor) (q : P) :
      C (T - U) q = C T q - C U q := by
    exact map_sub (CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber E) (p := 1) ASDAdjoint.AdjointModel g q
      ASDDomains.coefficientBasis) (T q) (U q)
  have hcont (T U : Tensor) (hT : Smooth T) (hU : Smooth U) :
      Continuous (fun q => ‖C T q - C U q‖) := by
    have hs : Smooth (T - U) := smooth_difference E J T U hT hU
    have hnorm : Continuous (fun q => ‖Z (T - U) q‖) :=
      (OriginalThePhysicalJetNormIsContinuousAndEverySelectedSlotVanishes.the_physical_jet_norm_is_continuous_and_every_selected_slot_vanishes
        S hGeom hAdj hTan q₀ (T - U) hs).1 0
    simpa only [hzero, hsub] using hnorm

  let u : P → NativeCoordinate 1 := ⇑(x.val 0)
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcore : ∀ i : ℕ, ∃ b : Core m, ∀ᵐ q ∂μ,
      ‖C b.val.val q - u q‖ < ε i := by
    intro i
    have hi : 0 < ε i := by
      dsimp [ε]
      positivity
    obtain ⟨v, b, _Q, _, _, hslot⟩ :=
      OriginalOneCompactCoreMakesEveryLowerActualSlotUniformlySmallOffIt.one_compact_core_makes_every_lower_actual_slot_uniformly_small_off_it
        S hGeom hAdj hTan q₀ 0 m hm x (ε i) hi
    let v₀ : P → NativeCoordinate 1 := ⇑(v.val 0)
    have h0 : ∀ᵐ q ∂μ,
        v₀ q = Z b.val.val q ∧ ‖u q - v₀ q‖ < ε i :=
      (hslot 0).1
    refine ⟨b, ?_⟩
    filter_upwards [h0] with q hq
    have he : v₀ q = C b.val.val q :=
      hq.1.trans (hzero b.val.val q)
    rw [← he, ← dist_eq_norm, dist_comm, dist_eq_norm]
    exact hq.2
  choose B hB using hcore
  let f : ℕ → P → NativeCoordinate 1 := fun i => C (B i).val.val
  have hsmooth (i : ℕ) : Smooth (B i).val.val :=
    (B i).val.property.1
  let _ : Measure.IsOpenPosMeasure μ :=
    (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
  have hpair (i j : ℕ) : ∀ q, dist (f i q) (f j q) ≤ ε i + ε j :=
    everywhere_distance_bound μ u (f i) (f j) (ε i) (ε j)
      (hB i) (hB j)
      (hcont (B i).val.val (B j).val.val (hsmooth i) (hsmooth j))
  have hpoint (q : P) : ∃ v : NativeCoordinate 1,
      Tendsto (fun i => f i q) atTop (𝓝 v) ∧ ∀ i, ‖f i q - v‖ ≤ ε i :=
    point_limit_with_error ε hε (fun i => f i q) (fun i j => hpair i j q)
  choose h hh using hpoint
  have hlim (q : P) : Tendsto (fun i => f i q) atTop (𝓝 (h q)) :=
    (hh q).1
  have herr (i : ℕ) (q : P) : ‖f i q - h q‖ ≤ ε i :=
    (hh q).2 i
  have hid : h =ᵐ[μ] u :=
    identify_point_limits μ u f ε hε hB h hlim
  refine ⟨B, h, hid, herr, hlim, ?_⟩
  intro T hT
  exact continuous_distance_to_limit (C T) f h ε hε herr
    (fun i => hcont T (B i).val.val hT (hsmooth i))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let _M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k;
  let _jet := fun k (b : Core k) => ASDDomains.jetMap E J S.atlas g μ A D 1 k b;
  let _row := fun k (b : Core k) (j : ℕ) => CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (m : ℕ) (_hm : 4 ≤ m) (x : X 1 m),
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
    let ε := fun i : ℕ => 1 / ((i : ℝ) + 1);
    ∃ B : ℕ → Core m, ∃ h : P → NativeCoordinate 1,
      h =ᵐ[μ] ⇑(x.val 0) ∧
      (∀ i q, ‖C (B i).val.val q - h q‖ ≤ ε i) ∧
      (∀ q, Tendsto (fun i => C (B i).val.val q) atTop (𝓝 (h q))) ∧
      ∀ T : ASDAdjoint.CovariantTensor E 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        Continuous (fun q => ‖C T q - h q‖) := one_uniform_limit_fixes_the_physical_value_at_every_regular_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneUniformLimitFixesThePhysicalValueAtEveryRegularPoint
