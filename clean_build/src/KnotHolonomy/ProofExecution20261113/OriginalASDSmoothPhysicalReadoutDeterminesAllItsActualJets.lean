import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets

universe u

open scoped InnerProductSpace Classical

private def recordBoundary (stage : String) : IO Unit := do
  let io ← IO.getStderr
  io.putStrLn ("B1002:" ++ stage ++ ":NOT_PASS")
  io.flush

run_cmd recordBoundary "BEGIN"

private theorem same_limit_distance {X Z V W : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [NormedAddCommGroup V] [NormedAddCommGroup W] {μ η : Measure X} {ξ : Measure Z}
    {e : X → Z} (hη : η ≪ μ) (he : AEMeasurable e η) (hmap : Measure.map e η = ξ)
    {vₙ : ℕ → Lp V 2 μ} {wₙ : ℕ → Lp W 2 ξ} {v : Lp V 2 μ} {w : Lp W 2 ξ}
    (hv : Tendsto vₙ atTop (𝓝 v)) (hw : Tendsto wₙ atTop (𝓝 w))
    {vSmooth : X → V} {wSmooth : Z → W}
    (h : ∀ n, ∀ᵐ q ∂η, dist (vₙ n q) (vSmooth q) = dist (wₙ n (e q)) (wSmooth (e q))) :
    ∀ᵐ q ∂η, dist (v q) (vSmooth q) = dist (w (e q)) (wSmooth (e q)) := by
  obtain ⟨i, hi, hvi⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  obtain ⟨j, hj, hwj⟩ := (tendstoInMeasure_of_tendsto_Lp (hw.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  have hLocal : ∀ᵐ q ∂η, Tendsto (fun n => wₙ (i (j n)) (e q)) atTop (𝓝 (w (e q))) := by
    apply ae_of_ae_map he (p := fun z => Tendsto (fun n => wₙ (i (j n)) z) atTop (𝓝 (w z)))
    rwa [hmap]
  have hEvery : ∀ᵐ q ∂η, ∀ n, dist (vₙ n q) (vSmooth q) =
      dist (wₙ n (e q)) (wSmooth (e q)) :=
    ae_all_iff.2 h
  filter_upwards [hη.ae_le hvi, hLocal, hEvery] with q hq hp hAll
  have hv' := (hq.comp hj.tendsto_atTop).dist (tendsto_const_nhds (x := vSmooth q))
  have hw' := hp.dist (tendsto_const_nhds (x := wSmooth (e q)))
  have hFun : (fun n => dist (vₙ (i (j n)) q) (vSmooth q)) =
      (fun n => dist (wₙ (i (j n)) (e q)) (wSmooth (e q))) := funext fun n => hAll (i (j n))
  change Tendsto (fun n => dist (vₙ (i (j n)) q) (vSmooth q)) atTop (𝓝 (dist (v q) (vSmooth q))) at hv'
  rw [hFun] at hv'
  exact tendsto_nhds_unique hv' hw'

private theorem local_pairing_uniqueness {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    (O : Set (Model 4)) (ρ : Model 4 → ℝ) (hO : IsOpen O) (hρ : ContinuousOn ρ O)
    (f g : Model 4 → V) (hf : MemLp f 2 (LocalWeightedMatrixIBP.localWeightedVolume O ρ))
    (hg : ContinuousOn g O)
    (h : ∀ ψ : Model 4 → V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      (∫ z, inner ℝ (f z) (ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume O ρ)) =
      ∫ z, inner ℝ (g z) (ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume O ρ)) :
    f =ᵐ[LocalWeightedMatrixIBP.localWeightedVolume O ρ] g := by
  let ξ := LocalWeightedMatrixIBP.localWeightedVolume O ρ
  have hCompact (K : Set (Model 4)) (hK : IsCompact K) (hKO : K ⊆ O) :
      IntegrableOn f K ξ ∧ IntegrableOn g K ξ := by
    have hFin : ξ K < ⊤ :=
      LocalWeightedLpTests.compact_localWeightedVolume_lt_top O ρ hO hρ K hK hKO
    let : IsFiniteMeasure (ξ.restrict K) := isFiniteMeasure_restrict.mpr hFin.ne
    refine ⟨(hf.restrict K).integrable (by norm_num), ?_⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hg.mono hKO)
    apply (integrable_const C).mono' ((hg.mono hKO).aestronglyMeasurable hK.measurableSet)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hC z hz
  have hLoc : LocallyIntegrableOn (f - g) O ξ := by
    intro z hz
    obtain ⟨K, hK, hzK, hKO⟩ := exists_compact_subset hO hz
    exact ⟨K, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hzK),
      (hCompact K hK hKO).1.sub (hCompact K hK hKO).2⟩
  have hZero : ∀ᵐ z ∂ξ, z ∈ O → (f - g) z = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro φ hφ hφC hφO
    let K := tsupport φ
    have hφK : IsCompact K := hφC
    have hsmul {p : Model 4 → V} (hp : IntegrableOn p K ξ) :
        Integrable (fun z => φ z • p z) ξ := by
      have hind : K.indicator (fun z => φ z • p z) = fun z => φ z • p z := by
        apply indicator_eq_self.2
        apply support_subset_iff'.2
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      rw [← hind, indicator_smul]
      exact ((integrable_indicator_iff hφK.measurableSet).2 hp).smul_of_top_right
        (hφ.continuous.memLp_top_of_hasCompactSupport hφC ξ)
    obtain ⟨hfK, hgK⟩ := hCompact K hφK hφO
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ (hsmul (hfK.sub hgK))
    intro v
    let ψ : Model 4 → V := fun z => φ z • v
    have hψC : HasCompactSupport ψ := hφC.smul_right
    have hψO : tsupport ψ ⊆ O := (tsupport_smul_subset_left φ (fun _ => v)).trans hφO
    have hPair := h ψ (hφ.smul_const v) hψC hψO
    have hF := (hsmul hfK).const_inner (𝕜 := ℝ) v
    have hG := (hsmul hgK).const_inner (𝕜 := ℝ) v
    have hSwap (p : Model 4 → V) : (∫ z, inner ℝ v (φ z • p z) ∂ξ) =
        ∫ z, inner ℝ (p z) (ψ z) ∂ξ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change inner ℝ v (φ z • p z) = inner ℝ (p z) (φ z • v)
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm v (p z)]
    calc
      _ = ∫ z, inner ℝ v (φ z • f z) - inner ℝ v (φ z • g z) ∂ξ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          change inner ℝ v (φ z • (f z - g z)) = _
          rw [smul_sub, inner_sub_right]
      _ = (∫ z, inner ℝ v (φ z • f z) ∂ξ) -
          (∫ z, inner ℝ v (φ z • g z) ∂ξ) := integral_sub hF hG
      _ = 0 := by
        rw [hSwap, hSwap]
        exact sub_eq_zero.mpr hPair

  have hAE : ∀ᵐ z ∂ξ, z ∈ O :=
    (withDensity_absolutelyContinuous (volume.restrict O) _).ae_le (ae_restrict_mem hO.measurableSet)
  filter_upwards [hZero, hAE] with z hz hzO
  exact sub_eq_zero.mp (hz hzO)

run_cmd recordBoundary "COMMON_SUBSEQUENCE_AND_LOCAL_TEST_UNIQUENESS"

private theorem chart_comparison
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (p k : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel)
      (a : ASDGeometry.Complement G) (j : Fin (k+1))
      (x : ASDDomains.Sobolev E J atlas g μ A D p k)
      (T : ASDAdjoint.CovariantTensor E (CovariantSobolev.tensorRank p j.val)),
      let e := extChartAt (𝓡 4) a;
      let O := AdjointTensorChartReadout.chartDomain E J a;
      let η := μ.restrict (e.source ∩ e ⁻¹' O);
      let ξ := LocalWeightedMatrixIBP.localWeightedVolume O (AdjointCoordinateDensity.density G g a);
      (fun q => x.val j q) =ᵐ[η]
        (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)) ↔
      (fun z => AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ A D p k hμ
          ASDDomains.coefficientDimension bF a j x z) =ᵐ[ξ]
        AdjointTensorChartReadout.localReadout E J g a bF T := by
  let := G.ambientCharts; let := G.ambientManifold
  let := J.fiberBundle; let := J.vectorBundle; let := J.smoothBundle
  let : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ A D p k hμ bF a j x T e O η ξ
  classical
  let r := ASDDomains.coefficientDimension
  let P := e.source ∩ e ⁻¹' O
  have hO : IsOpen O := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hSub : O ⊆ e.target := fun _ hz => hz.1
  have hP : MeasurableSet P := by
    change MeasurableSet ((extChartAt (𝓡 4) a).source ∩
      (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a))
    rw [AdjointTensorPhysicalChartGreen.chart_domain_preimage E J a]
    exact ((isOpen_extChartAt_source a).inter
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).open_baseSet).measurableSet
  have he : AEMeasurable e η :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_set inter_subset_left
  have hMap : Measure.map e η = ξ :=
    MetricVolumeChartRestriction.metricVolume_map_restrict_open g a μ hμ O hO hSub
  have hInv : AEMeasurable e.symm ξ :=
    (((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hSub).aemeasurable hO.measurableSet).mono_ac
      (withDensity_absolutelyContinuous (volume.restrict O) _)
  have hPAE : ∀ᵐ q ∂η, q ∈ P := ae_restrict_mem hP
  have hOAE : ∀ᵐ z ∂ξ, z ∈ O :=
    (withDensity_absolutelyContinuous (volume.restrict O) _).ae_le (ae_restrict_mem hO.measurableSet)
  have hInvMap : Measure.map e.symm ξ = η := by
    have hev : AEMeasurable e.symm (Measure.map e η) := hMap.symm ▸ hInv
    rw [← hMap, AEMeasurable.map_map_of_aemeasurable hev he]
    have hInvLeft : e.symm ∘ e =ᵐ[η] id := by
      filter_upwards [hPAE] with q hq
      exact e.left_inv hq.1
    rw [Measure.map_congr hInvLeft, Measure.map_id]

  have hx : x.val ∈ closure (range (ASDDomains.jetMap E J atlas g μ A D p k)) := x.property
  obtain ⟨s, hs, hLim⟩ := mem_closure_iff_seq_limit.mp hx
  choose c hc using hs
  have hGlobal : Tendsto (fun m => ASDDomains.jetMap E J atlas g μ A D p k (c m)) atTop (𝓝 x.val) := by
    simpa only [hc] using hLim
  have hC : Tendsto (fun m => ASDDomains.ofCore E J atlas g μ A D p k (c m)) atTop (𝓝 x) :=
    tendsto_subtype_rng.2 hGlobal
  let vₙ := fun m => (ASDDomains.jetMap E J atlas g μ A D p k (c m)) j
  let wMap := AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ A D p k hμ r bF a j
  let wₙ := fun m => wMap (ASDDomains.ofCore E J atlas g μ A D p k (c m))
  let Sₘ := fun m => AdjointHigherCovariantJets.smoothJetTensor E J g A D
    (c m).val.val (c m).val.property.1 j.val
  let Lread := AdjointTensorChartReadout.localReadout E J g a bF (p := CovariantSobolev.tensorRank p j.val)
  let Gread := fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := CovariantSobolev.tensorRank p j.val) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
  let vT := fun q => Gread q (T q)
  let wT := Lread T
  have hv : Tendsto vₙ atTop (𝓝 (x.val j)) :=
    ((PiLp.continuous_apply 2 _ j).tendsto x.val).comp hGlobal
  have hw : Tendsto wₙ atTop (𝓝 (wMap x)) :=
    ((AdjointLocalCoreCompletion.sobolevLocalLp_lipschitz E J atlas g μ A D p k hμ
      r bF a j).continuous.tendsto x).comp hC
  have hOld (m : ℕ) : (fun q => vₙ m q) =ᵐ[μ] (fun q => Gread q (Sₘ m q)) := by
    have h := ((c m).val.property.2 j).coeFn_toLp
    filter_upwards [h] with q hq
    exact hq.trans (original_unweighted_native_smooth_jet_is_original_CFC_readout
      E J g A D p (c m).val.val (c m).val.property.1 j.val q)
  have hLocal (m : ℕ) : (fun z => wₙ m z) =ᵐ[ξ] Lread (Sₘ m) := by
    change (fun z => AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ A D p k hμ r bF a j
      (ASDDomains.ofCore E J atlas g μ A D p k (c m)) z) =ᵐ[ξ] _
    rw [AdjointLocalCoreCompletion.sobolevLocalLp_ofCore, AdjointLocalCoreCompletion.coreLocalLp_full_value]
    exact (AdjointLocalCoreCompletion.coreLocal_memLp E J atlas g μ A D p k hμ r bF a j (c m)).coeFn_toLp
  have hDists (m : ℕ) : ∀ᵐ q ∂η, dist (vₙ m q) (vT q) = dist (wₙ m (e q)) (wT (e q)) := by
    have hLoc : ∀ᵐ q ∂η, wₙ m (e q) = Lread (Sₘ m) (e q) := by
      apply ae_of_ae_map he (p := fun z => wₙ m z = Lread (Sₘ m) z)
      rw [hMap]
      exact hLocal m
    filter_upwards [hPAE, ae_restrict_of_ae (hOld m), hLoc] with q hq hqOld hqLoc
    have hNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF
      ASDDomains.coefficientBasis (Sₘ m - T) (e q) hq.2
    change ‖Lread (Sₘ m - T) (e q)‖ = ‖Gread (e.symm (e q)) ((Sₘ m - T) (e.symm (e q)))‖ at hNorm
    rw [e.left_inv hq.1] at hNorm
    simp only [map_sub, Pi.sub_apply] at hNorm
    rw [hqOld, hqLoc, dist_eq_norm, dist_eq_norm]
    exact hNorm.symm
  have hDistance := same_limit_distance
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self) : η ≪ μ)
    he hMap hv hw hDists
  change (fun q => x.val j q) =ᵐ[η] vT ↔ (fun z => wMap x z) =ᵐ[ξ] wT
  constructor
  · intro h
    have hPull : ∀ᵐ q ∂η, wMap x (e q) = wT (e q) := by
      filter_upwards [h, hDistance] with q hq hd
      exact dist_eq_zero.mp (hd.symm.trans (dist_eq_zero.mpr hq))
    have hBack : ∀ᵐ z ∂ξ, wMap x (e (e.symm z)) = wT (e (e.symm z)) := by
      apply ae_of_ae_map hInv (p := fun q => wMap x (e q) = wT (e q))
      rwa [hInvMap]
    filter_upwards [hBack, hOAE] with z hz hzO
    simpa only [e.right_inv (hSub hzO)] using hz
  · intro h
    have hPull : ∀ᵐ q ∂η, wMap x (e q) = wT (e q) := by
      apply ae_of_ae_map he (p := fun z => wMap x z = wT z)
      rwa [hMap]
    filter_upwards [hDistance, hPull] with q hd hq
    exact dist_eq_zero.mp (hd.trans (dist_eq_zero.mpr hq))

run_cmd recordBoundary "CHART_AND_NATIVE_JET_LIMITS"

private theorem smooth_jet_equality
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (p k : ℕ) (_hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (x : ASDDomains.Sobolev E J atlas g μ A D p k)
      (T : ASDAdjoint.CovariantTensor E p)
      (_hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (fun q => x.val 0 q) =ᵐ[μ]
        (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)) →
      ∀ j : Fin (k+1), (fun q => x.val j q) =ᵐ[μ]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) T j.val := by
  let := G.ambientCharts; let := G.ambientManifold
  let := J.fiberBundle; let := J.vectorBundle; let := J.smoothBundle
  let : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D p k hμ x T hT hZero
  classical
  let r := ASDDomains.coefficientDimension
  let bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel :=
    stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let S := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT
  have hSmooth (m : ℕ) : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (S m) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT m
  have hLocal (a : ASDGeometry.Complement G) (j : Fin (k+1)) :
      (fun z => AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ A D p k hμ
        r bF a j x z) =ᵐ[LocalWeightedMatrixIBP.localWeightedVolume
          (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)]
        AdjointTensorChartReadout.localReadout E J g a bF (S j.val) := by
    let O := AdjointTensorChartReadout.chartDomain E J a
    let ρ := AdjointCoordinateDensity.density G g a
    let ξ := LocalWeightedMatrixIBP.localWeightedVolume O ρ
    let w := fun j : Fin (k+1) =>
      AdjointLocalCoreCompletion.sobolevLocalLp E J atlas g μ A D p k hμ r bF a j x
    let s := fun m : ℕ => AdjointTensorChartReadout.localReadout E J g a bF (S m)
    have hInd : ∀ (m : ℕ) (hm : m < k+1), (fun z => w ⟨m, hm⟩ z) =ᵐ[ξ] s m := by
      intro m
      induction m with
      | zero =>
        intro hm
        apply (chart_comparison E J atlas g μ A D p k hμ bF a ⟨0, hm⟩ x (S 0)).mp
        have hz : S 0 = T := AdjointHigherCovariantJets.smoothJetTensor_zero E J g A D T hT
        rw [hz]
        exact ae_restrict_of_ae hZero
      | succ m ih =>
        intro hm
        have hO : IsOpen O := AdjointTensorLocalOperator.chartDomain_isOpen E J a
        have hρ : ContinuousOn ρ O :=
          ((AdjointCoordinateDensity.density_contDiffOn g a).mono (fun _ hz => hz.1)).continuousOn
        have hSmoothRead : ContinuousOn (s (m+1)) O :=
          (AdjointTensorChartReadout.localReadout_smooth E J g a bF (S (m+1)) (hSmooth (m+1))).continuousOn
        apply local_pairing_uniqueness O ρ hO hρ _ _ (Lp.memLp (w ⟨m+1, hm⟩)) hSmoothRead
        intro ψ hψ hψC hψO
        let ψA := AdjointTensorChartGreen.chartAdjoint E J g A D a bF (CovariantSobolev.tensorRank p m) ψ
        let j₀ : Fin (k+1) := ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hm⟩
        have hActual := AdjointLocalCompletionGreen.sobolevLocalLp_green
          E J atlas g μ A D p k hμ r bF a m hm x ψ hψ hψC hψO
        have hSmoothGreen := AdjointTensorChartGreen.firstTensor_chart_weighted_green
          E J g A D a bF (CovariantSobolev.tensorRank p m) (S m) (hSmooth m) ψ hψ hψC hψO
        have hSucc : S (m+1) = AdjointFirstCovariantTensor.firstTensor E J g D.val (S m) (hSmooth m) :=
          AdjointHigherCovariantJets.smoothJetTensor_succ E J g A D T hT m
        calc
          _ = ∫ z, inner ℝ (w j₀ z) (ψA z) ∂ξ := hActual
          _ = ∫ z, inner ℝ (s m z) (ψA z) ∂ξ := by
            apply integral_congr_ae
            filter_upwards [ih j₀.isLt] with z hz
            exact congrArg (fun v => inner ℝ v (ψA z)) hz
          _ = ∫ z, inner ℝ (s (m+1) z) (ψ z) ∂ξ := by
            change _ = ∫ z, inner ℝ (AdjointTensorChartReadout.localReadout E J g a bF (S (m+1)) z)
              (ψ z) ∂ξ
            rw [hSucc]
            exact hSmoothGreen.symm
    exact hInd j.val j.isLt
  intro j
  let P := CountableChartCover.patches (H := Model 4) (F := ASDAdjoint.AdjointModel) (V := ASDAdjoint.Fiber E)
  let coeff := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
    ASDDomains.coefficientBasis (fun _ => 1) T j.val
  have hValue (q : ASDGeometry.Complement G) : coeff q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (S j.val q) :=
    original_unweighted_native_smooth_jet_is_original_CFC_readout E J g A D p T hT j.val q
  have hCover : (⋃ i, P i) = Set.univ := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact CountableChartCover.patches_cover q
  have hPatch : ∀ i, (fun q => x.val j q) =ᵐ[μ.restrict (P i)] coeff := by
    intro i
    cases hc : CountableChartCover.centers (H := Model 4) (F := ASDAdjoint.AdjointModel) (V := ASDAdjoint.Fiber E) i with
    | none =>
      have hp : P i = ∅ := by simp [P, CountableChartCover.patches, hc]
      simp [hp, Filter.EventuallyEq]
    | some a =>
      have hp : P i = (extChartAt (𝓡 4) a).source ∩
          (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a) := by
        simp only [P, CountableChartCover.patches, hc]
        rw [AdjointTensorPhysicalChartGreen.chart_domain_preimage, extChartAt_source]
        rfl
      rw [hp]
      have h := (chart_comparison E J atlas g μ A D p k hμ bF a j x (S j.val)).mpr (hLocal a j)
      exact h.trans (Eventually.of_forall (fun q => (hValue q).symm))
  have hAll := (ae_restrict_iUnion_iff P (fun q => x.val j q = coeff q)).2 hPatch
  change ∀ᵐ q ∂μ, x.val j q = coeff q
  simpa only [hCover, Measure.restrict_univ] using hAll

run_cmd recordBoundary "ALL_SAME_SMOOTH_CHART_JETS_AND_COUNTABLE_RETURN"

private theorem canonical_zero_readout
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
      (q : ASDGeometry.Complement G),
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
        (fun _ => 1) T q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q) := by
  let := G.ambientCharts; let := G.ambientManifold
  let := J.fiberBundle; let := J.vectorBundle; let := J.smoothBundle
  intro g p T q
  simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]

theorem same_smooth_normalized_physical_value_has_all_its_actual_closure_jets :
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
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  S.GeometryConditions →
  ∀ (p k : ℕ) (φ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (x : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k)
      (T : ASDAdjoint.CovariantTensor E p),
      CovariantSobolev.SmoothTensor ad T →
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k φ x T →
      let U := fun q : P => (φ q)⁻¹ • T q;
      ∀ j : Fin (k+1),
        let coeff := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) U j.val;
        (fun q : P => x.val j q) =ᵐ[μ] coeff ∧ MemLp coeff 2 μ
:= by
  intro K disk ν omega S _G _P
  let G := S.completion
  let P := ASDGeometry.Complement G
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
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
  let : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  intro _E _J _g _A _D _b _ad _μ hS p k φ hφ hPos x T hT hReal
  let U : ASDAdjoint.CovariantTensor E p := fun q => (φ q)⁻¹ • T q
  have hInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) :=
    hφ.inv₀ (fun q => (hPos q).ne')
  have hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U :=
    original_smooth_scalar_mul_tensor E J _ hInv p T hT
  have hRT (q : P) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
        (fun _ => 1) T q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q) :=
    canonical_zero_readout E J g p T q
  have hOld : (fun q => x.val 0 q) =ᵐ[μ]
      (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (U q)) := by
    change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) T q) =ᵐ[μ] (fun q => φ q • x.val 0 q) at hReal
    filter_upwards [hReal] with q hq
    change x.val 0 q = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis ((φ q)⁻¹ • T q)
    change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
      (fun _ => 1) T q = φ q • x.val 0 q at hq
    rw [map_smul, ← hRT q, hq, smul_smul, inv_mul_cancel₀ (hPos q).ne', one_smul]
  intro _U j
  have h := smooth_jet_equality E J S.atlas g μ A D p k hS.volume x U hU hOld j
  exact ⟨h, MemLp.ae_eq h (Lp.memLp (x.val j))⟩

run_cmd recordBoundary "ORIGINAL_PHYSICAL_NORMALIZATION_AND_ALL_MEMLP"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
