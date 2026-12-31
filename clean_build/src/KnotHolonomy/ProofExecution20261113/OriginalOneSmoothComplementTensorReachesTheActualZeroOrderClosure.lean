import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 178000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothComplementTensorReachesTheActualZeroOrderClosure

universe u

private abbrev Columns :=
  EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension)

/-- On a single copy of the physical columns the cutoff error is dominated
by the original columns, even where the cutoff is in transition. -/
private theorem cutoff_error (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (z : Columns) :
    ‖c • z - z‖ₑ ^ (2 : ℝ) ≤ ‖z‖ₑ ^ (2 : ℝ) := by
  have hs : |c - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have h : ‖c • z - z‖ ≤ ‖z‖ := by
    rw [show c • z - z = (c - 1) • z by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hs
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal h

/-- The only global integrability hypothesis used for the limit is the
square integrability of the uncut rank-one readout. -/
private theorem columns_converge {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (F : P → Columns) (U : ℕ → P → Columns)
    (hF : MemLp F 2 μ) (hU : ∀ n, MemLp (U n) 2 μ)
    (χ : ℕ → P → ℝ) (hχ : ∀ n q, χ n q ∈ Icc (0 : ℝ) 1)
    (hOne : ∀ q, ∀ᶠ n in atTop, χ n q = 1)
    (hVal : ∀ n q, U n q = χ n q • F q) :
    Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 (hF.toLp F)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU F hF).2
  let e : ℕ → P → ℝ≥0∞ := fun n q => ‖U n q - F q‖ₑ ^ (2 : ℝ)
  let b : P → ℝ≥0∞ := fun q => ‖F q‖ₑ ^ (2 : ℝ)
  have hmeas (n : ℕ) : AEStronglyMeasurable (U n - F) μ :=
    (hU n).aestronglyMeasurable.sub hF.aestronglyMeasurable
  have he (n : ℕ) : AEMeasurable (e n) μ :=
    (ENNReal.continuous_rpow_const (y := 2)).measurable.comp_aemeasurable
      (continuous_enorm.measurable.comp_aemeasurable (hmeas n).aemeasurable)
  have hBound (n : ℕ) : e n ≤ᵐ[μ] b := by
    refine Eventually.of_forall fun q => ?_
    change ‖U n q - F q‖ₑ ^ (2 : ℝ) ≤ ‖F q‖ₑ ^ (2 : ℝ)
    rw [hVal]
    exact cutoff_error _ (hχ n q) _
  have hSq : eLpNorm F 2 μ ^ (2 : ℝ) = ∫⁻ q, b q ∂μ := by
    unfold b
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      hF.aestronglyMeasurable, ← ENNReal.rpow_mul]
    norm_num
  have hFin : (∫⁻ q, b q ∂μ) ≠ (⊤ : ℝ≥0∞) := by
    rw [← hSq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    exact ENNReal.pow_ne_top hF.eLpNorm_lt_top.ne
  have hLim : ∀ᵐ q ∂μ, Tendsto (fun n => e n q) atTop (𝓝 0) := by
    refine Eventually.of_forall fun q => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [hOne q] with n hn
    simp only [e, hVal, hn, one_smul, sub_self, enorm_zero]
    norm_num
  have hE := tendsto_lintegral_of_dominated_convergence' (μ := μ)
    (f := fun _ => 0) b he hBound hFin hLim
  simp only [lintegral_zero] at hE
  have hEq (n : ℕ) : eLpNorm (U n - F) 2 μ =
      (∫⁻ q, e n q ∂μ) ^ (1/2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hmeas n)]
    simp only [e, Pi.sub_apply]
    norm_num
  have hPow := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hE
  simpa only [Function.comp_def, ← hEq,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using hPow

/-- The remaining step from a single L² limit to the whole jet closure
uses the dependent product topology and the uniqueness of the index. -/
private theorem close_single_slot
    {B : Fin 1 → Type*} [∀ j, NormedAddCommGroup (B j)]
    {C : Type*} (embed : C → PiLp 2 B) (c : ℕ → C) (v : B 0)
    (h : Tendsto (fun n => embed (c n) 0) atTop (𝓝 v)) :
    ∃ z ∈ closure (range embed), z 0 = v := by
  let w : ∀ j, B j := fun j => (Subsingleton.elim (0 : Fin 1) j) ▸ v
  have hw : w 0 = v := rfl
  have hp : Tendsto (fun n => (embed (c n)).ofLp) atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [hw]
    exact h
  have ht : Tendsto (fun n => embed (c n)) atTop (𝓝 (WithLp.toLp 2 w)) :=
    ((PiLp.continuous_toLp 2 B).tendsto w).comp hp
  exact ⟨WithLp.toLp 2 w, isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall fun n => subset_closure ⟨c n, rfl⟩), hw⟩

/-- Each cutoff slot is already an L² class. Its concrete representative
is used before assuming any measurability of the uncut tensor. -/
private theorem recover_columns
    {P : Type*} [MeasurableSpace P] (μ : Measure P) (F : P → Columns)
    (χ : ℕ → P → ℝ) (hχ : ∀ n q, χ n q ∈ Icc (0 : ℝ) 1)
    (hOne : ∀ q, ∀ᶠ n in atTop, χ n q = 1)
    (v : ℕ → Lp Columns 2 μ)
    (hv : ∀ n, (fun q => v n q) =ᵐ[μ] (fun q => χ n q • F q)) :
    AEStronglyMeasurable F μ ∧
    ∀ hF : MemLp F 2 μ, Tendsto v atTop (𝓝 (hF.toLp F)) := by
  let U := fun n q => χ n q • F q
  have hU (n : ℕ) : MemLp (U n) 2 μ :=
    (Lp.memLp (v n)).ae_eq (hv n)
  have ht (q : P) : Tendsto (fun n => U n q) atTop (𝓝 (F q)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hOne q] with n hn
    simp only [U, hn, one_smul]
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hU n).aestronglyMeasurable) (Eventually.of_forall ht), ?_⟩
  intro hF
  have he : v = (fun n => (hU n).toLp (U n)) := by
    funext n
    exact Lp.ext ((hv n).trans (hU n).coeFn_toLp.symm)
  rw [he]
  exact columns_converge μ F U hF hU χ hχ hOne (fun _ _ => rfl)

/-- Choose the exhaustion in the complement. No behavior of a cutoff
on a compactification of the complement is required. -/
private theorem smooth_exhaustion
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P] :
    ∃ χ : ℕ → P → ℝ,
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ n)) ∧
      (∀ n, ∃ L : Set P, IsCompact L ∧ ∀ q ∉ L, χ n q = 0) ∧
      (∀ n q, χ n q ∈ Icc (0 : ℝ) 1) ∧
      (∀ q, ∀ᶠ n in atTop, χ n q = 1) := by
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  let _ : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  let C := CompactExhaustion.choice P
  have h (n : ℕ) :
      ∃ f : C^∞⟮𝓡 4, P; 𝓘(ℝ, ℝ), ℝ⟯,
        (∀ q ∈ C n, f q = 1) ∧ (∀ q ∉ C (n+1), f q = 0) ∧
        (∀ q, f q ∈ Icc 0 1) := by
    obtain ⟨f, hOne, hOff, hBound⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓡 4) (n := (⊤ : ℕ∞))
        (C.isCompact n).isClosed (C.subset_interior_succ n)
    exact ⟨f, fun q hq => hOne.self_of_nhdsSet q hq, hOff, hBound⟩
  choose f hOne hOff hBound using h
  refine ⟨fun n q => f n q, fun n => (f n).contMDiff,
    fun n => ⟨C (n+1), C.isCompact _, hOff n⟩, hBound, ?_⟩
  intro q
  obtain ⟨n, hn⟩ := C.exists_mem q
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hOne m q (C.subset hm hn)

/-- Smoothness on the complement suffices. The cutoff is taken before
the compact native return, and its derivatives never enter the jet. -/
theorem one_smooth_complement_tensor_reaches_the_actual_zero_order_closure :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let F := fun q : P => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
      AEStronglyMeasurable F μ ∧
      (MemLp F 2 μ →
        ∃ x : ASDDomains.Sobolev E J S.atlas g μ A D 1 0,
          (fun q => x.val 0 q) =ᵐ[μ] F) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A D hGeom hFrame hν T hT F
  let _ := G.ambientSecondCountable
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 0
  let embed := ASDDomains.jetMap E J S.atlas g μ A D 1 0
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  obtain ⟨χ, hSmooth, hCompact, hRange, hOne⟩ := smooth_exhaustion (P := P)
  let U : ℕ → ASDAdjoint.CovariantTensor E 1 := fun n q => χ n q • T q
  have hU (n : ℕ) : CovariantSobolev.SmoothTensor ad (U n) := by
    intro q index
    have hSc : ContDiffOn ℝ ∞ (χ n ∘ (extChartAt (𝓡 4) q).symm)
        (extChartAt (𝓡 4) q).target :=
      ((hSmooth n).comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
    apply ((hSc.mono inter_subset_left).smul (hT q index)).congr
    intro y hy
    exact ((trivializationAt ad (ASDAdjoint.Fiber E) q).linear ℝ hy.2).2 _ _
  have hCore (n : ℕ) : ∃ c : Core, c.val.val = U n := by
    obtain ⟨L, hL, hOff⟩ := hCompact n
    apply actual_source_frames_return_every_same_compact_smooth_native_tensor
      S hFrame hGeom hν.ne' 1 0 (U n) (hU n) L hL
    intro q hq
    change χ n q • T q = 0
    rw [hOff q hq]
    exact zero_smul ℝ (T q)
  choose c hc using hCore
  -- At order zero the extension used by jetAt is evaluated at its own
  -- center. The coefficient basis and the reference derivative are fixed.
  let W : ℕ → P → Columns := fun n =>
    CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) (c n).val.val 0
  have hW (n : ℕ) : MemLp (W n) 2 μ :=
    (c n).val.property.2 (0 : Fin 1)
  have hRaw (n : ℕ) (q : P) :
      W n q = CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ad g q b ((c n).val.val q) := by
    have hjet : CovariantSobolev.jetAt ad g D.val (c n).val.val 0 q =
        fun x => (c n).val.val q x := by
      funext x
      simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self]
      rfl
    have hRead := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g D.val b (fun _ => 1) (c n).val.val 0 q ((c n).val.val q) hjet
    rw [one_smul] at hRead
    exact hRead
  have hCut (n : ℕ) (q : P) : W n q = χ n q • F q := by
    rw [hRaw, hc]
    change CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber E) ad g q b (χ n q • T q) = _
    exact map_smul _ _ _
  have hSlot (n : ℕ) :
      (fun q => embed (c n) 0 q) =ᵐ[μ] (fun q => χ n q • F q) := by
    have hRep : (fun q => embed (c n) 0 q) =ᵐ[μ] W n :=
      (hW n).coeFn_toLp
    exact hRep.trans (Eventually.of_forall (hCut n))
  obtain ⟨hmeas, hlimit⟩ := recover_columns μ F χ hRange hOne
    (fun n => embed (c n) 0) hSlot
  refine ⟨hmeas, ?_⟩
  intro hF
  let B : Fin 1 → Type := fun j : Fin 1 => Lp (CovariantSobolev.JetValue
    (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ
  obtain ⟨z, hz, hzero⟩ :=
    close_single_slot (B := B) embed c (hF.toLp F) (hlimit hF)
  refine ⟨⟨z, hz⟩, ?_⟩
  change (fun q => z 0 q) =ᵐ[μ] F
  rw [hzero]
  exact hF.coeFn_toLp

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let F := fun q : P => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
      AEStronglyMeasurable F μ ∧
      (MemLp F 2 μ →
        ∃ x : ASDDomains.Sobolev E J S.atlas g μ A D 1 0,
          (fun q => x.val 0 q) =ᵐ[μ] F) := one_smooth_complement_tensor_reaches_the_actual_zero_order_closure.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothComplementTensorReachesTheActualZeroOrderClosure
