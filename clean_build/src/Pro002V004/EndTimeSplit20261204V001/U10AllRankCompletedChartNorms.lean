import KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 1715--2030; declarations and proofs below are unchanged. -/
noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section

open Set Filter Function MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open AdjointLocalCoreCompletion AdjointTensorChartReadout
open OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

open private restrictLp restrictLp_read restrictLpOfLe restrictLpOfLe_read
  lp_ae_norm_limit local_measure_restrict test_integral_restrict two_local_weak_slots_agree from
  KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms
open private dense_subtype_of_core_range from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankCompletedChartNorms

universe u

/-- The completed local covariant read retains the pointwise CFC norm of
each original native slot, at every tensor rank. This is proved using
actual original smooth cores and their L2 limits on the same measured
chart. The supplied chart measure identity is the literal metric-volume
change of variables, not a replacement norm or a new source space. -/
theorem same_original_all_rank_completed_chart_read_preserves_each_native_slot_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (a : P),
      let e := extChartAt (𝓡 4) a
      let W := chartDomain S.bundle S.adjoint a
      let B := e.source ∩ e ⁻¹' W
      let sigma := LocalWeightedMatrixIBP.localWeightedVolume W
        (AdjointCoordinateDensity.density S.completion S.metricData.metric a)
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      ∀ c : P → Model 4, MeasurableSet B →
      MeasurePreserving c (S.measure.restrict B) sigma →
      c =ᵐ[S.measure.restrict B] e →
    ∀ (j : Fin (k+1))
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      (fun q => ‖sobolevLocalLp S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
        ASDDomains.coefficientDimension basis a j x (e q)‖) =ᵐ[S.measure.restrict B]
      fun q => ‖(x : ASDDomains.JetSpace S.measure p k) j q‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P p k a e W B sigma basis c hB hMeasure hChart j x
  let Native := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let core : Core → Native := ASDDomains.ofCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  have hDense : DenseRange core := dense_subtype_of_core_range
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
  obtain ⟨coreValues,hc,hcLimit⟩ := mem_closure_iff_seq_limit.mp (hDense x)
  choose b hbValue using hc
  have hb : Tendsto (fun n => core (b n)) atTop (𝓝 x) := by
    have hSame : (fun n => core (b n)) = coreValues := funext hbValue
    simpa only [hSame] using hcLimit
  let read : Native → Lp (EuclideanSpace ℝ
      (TensorHSReadout.Index 4 ASDDomains.coefficientDimension (CovariantSobolev.tensorRank p j.val)))
      2 sigma := sobolevLocalLp S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
        ASDDomains.coefficientDimension basis a j
  have hRead : Continuous read := (sobolevLocalLp_lipschitz S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
      ASDDomains.coefficientDimension basis a j).continuous
  let slot : Native → Lp (CovariantSobolev.JetValue
      (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 (S.measure.restrict B) :=
    fun y => restrictLp S.measure B (y.val j)
  have hSlot : Continuous slot := (restrictLp S.measure B).continuous.comp
    ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)
  have hLocal (n : ℕ) :
      (fun z => read (core (b n)) z) =ᵐ[sigma]
        localReadout S.bundle S.adjoint S.metricData.metric a basis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint (b n).val.val (b n).val.property.1 j.val) := by
    dsimp only [read,core]
    rw [sobolevLocalLp_ofCore]
    exact (coreLocal_memLp S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k hGeom.volume
        ASDDomains.coefficientDimension basis a j (b n)).coeFn_toLp
  have hNorm (n : ℕ) :
      ∀ᵐ q ∂S.measure.restrict B, ‖read (core (b n)) (c q)‖ = ‖slot (core (b n)) q‖ := by
    have hCore : (fun q => (core (b n)).val j q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (b n).val.val j.val :=
      ((b n).val.property.2 j).coeFn_toLp
    filter_upwards [hMeasure.quasiMeasurePreserving.ae (hLocal n),hChart,
      restrictLp_read B ((core (b n)).val j),ae_restrict_of_ae hCore,ae_restrict_mem hB]
        with q hLocalq hChartq hRestrictq hCoreq hq
    rw [hChartq] at hLocalq
    rw [hChartq,hLocalq,hRestrictq,hCoreq]
    have hLocalNorm := localReadout_norm_oldCFC S.bundle S.adjoint S.metricData.metric
      a basis ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint (b n).val.val (b n).val.property.1 j.val)
      (e q) hq.2
    rw [e.left_inv hq.1] at hLocalNorm
    rw [hLocalNorm]
    exact congrArg norm (congrFun
      (original_smooth_native_jet_readout_is_actual_weighted_jet
        S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
        (p := p) (b n).val.val (b n).val.property.1 j.val) q)
  have hLimits := lp_ae_norm_limit hMeasure
    ((hRead.tendsto x).comp hb) ((hSlot.tendsto x).comp hb) hNorm
  filter_upwards [hLimits,hChart,restrictLp_read B (x.val j)] with q hq hChartq hxq
  change ‖read x (c q)‖ = ‖slot x q‖ at hq
  rw [hChartq] at hq
  exact hq.trans (congrArg norm hxq)

/-- Restrict the original completed covariant chart read to a supplied
smaller open set. The restriction uses the exact metric density on that
set. -/
def sameSmallerNativeChartRead
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (a : P) (V : Set (Model 4)) (hV : IsOpen V)
      (hVW : V ⊆ chartDomain S.bundle S.adjoint a) (j : Fin (k+1)),
      ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k →
      Lp (EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension
        (CovariantSobolev.tensorRank p j.val))) 2
        (LocalWeightedMatrixIBP.localWeightedVolume V
          (AdjointCoordinateDensity.density S.completion S.metricData.metric a)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  intro _P p k a V hV hVW j x
  let density := AdjointCoordinateDensity.density S.completion S.metricData.metric a
  have hLe : LocalWeightedMatrixIBP.localWeightedVolume V density ≤
      LocalWeightedMatrixIBP.localWeightedVolume
        (chartDomain S.bundle S.adjoint a) density := by
    rw [← local_measure_restrict density hV.measurableSet hVW]
    exact Measure.restrict_le_self
  exact restrictLpOfLe hLe (sobolevLocalLp S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
      ASDDomains.coefficientDimension (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) a j x)

/-- The actual completed native Green equations also hold on the same
smaller open chart, with the original local formal adjoint. -/
theorem same_original_all_rank_native_green_equations_restrict_to_the_given_chart
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (a : P) (V : Set (Model 4)) (hV : IsOpen V)
      (hVW : V ⊆ chartDomain S.bundle S.adjoint a)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let sigma := LocalWeightedMatrixIBP.localWeightedVolume V
        (AdjointCoordinateDensity.density S.completion S.metricData.metric a)
      let read := fun j => sameSmallerNativeChartRead S hGeom p k a V hV hVW j x
    ∀ (i : ℕ) (hi : i+1 < k+1)
      (psi : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4
        ASDDomains.coefficientDimension (CovariantSobolev.tensorRank p (i+1)))),
      ContDiff ℝ ∞ psi → HasCompactSupport psi → tsupport psi ⊆ V →
      (∫ z, ⟪read ⟨i+1,hi⟩ z,psi z⟫_ℝ ∂sigma) =
      ∫ z, ⟪read ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩ z,
        AdjointTensorChartGreen.chartAdjoint S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint a basis (CovariantSobolev.tensorRank p i) psi z⟫_ℝ
          ∂sigma := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  intro _P p k a V hV hVW x basis sigma read i hi psi hPsi hCompact hSupport
  let density := AdjointCoordinateDensity.density S.completion S.metricData.metric a
  let whole := LocalWeightedMatrixIBP.localWeightedVolume
    (chartDomain S.bundle S.adjoint a) density
  have hMeasure : whole.restrict V = sigma :=
    local_measure_restrict density hV.measurableSet hVW
  let full := fun j => sobolevLocalLp S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
      ASDDomains.coefficientDimension basis a j x
  have hRead (j : Fin (k+1)) : (fun z => read j z) =ᵐ[sigma] fun z => full j z := by
    exact restrictLpOfLe_read _ _
  let adj := AdjointTensorChartGreen.chartAdjoint S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint a basis (CovariantSobolev.tensorRank p i) psi
  have hAdjSupport : tsupport adj ⊆ V :=
    (AdjointTensorChartGreen.chartAdjoint_smooth_compact_support S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a basis
      (CovariantSobolev.tensorRank p i) psi hPsi hCompact (hSupport.trans hVW)).2.2.trans hSupport
  calc
    (∫ z, ⟪read ⟨i+1,hi⟩ z,psi z⟫_ℝ ∂sigma) =
        ∫ z, ⟪full ⟨i+1,hi⟩ z,psi z⟫_ℝ ∂sigma := by
      apply integral_congr_ae
      filter_upwards [hRead ⟨i+1,hi⟩] with z hz
      rw [hz]
    _ = ∫ z, ⟪full ⟨i+1,hi⟩ z,psi z⟫_ℝ ∂whole := by
      rw [← hMeasure]
      exact test_integral_restrict whole V _ psi hSupport
    _ = ∫ z, ⟪full ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩ z,adj z⟫_ℝ ∂whole :=
      AdjointLocalCompletionGreen.sobolevLocalLp_green S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
          ASDDomains.coefficientDimension basis a i hi x psi hPsi hCompact (hSupport.trans hVW)
    _ = ∫ z, ⟪full ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩ z,adj z⟫_ℝ ∂sigma := by
      rw [← hMeasure]
      exact (test_integral_restrict whole V _ adj hAdjSupport).symm
    _ = ∫ z, ⟪read ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩ z,adj z⟫_ℝ ∂sigma := by
      apply integral_congr_ae
      filter_upwards [hRead ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩] with z hz
      rw [hz]

/-- A local completed Green chain with the same original native zero read
is exactly the restriction of every original native covariant slot. -/
theorem same_original_all_rank_native_zero_and_green_chain_determine_every_local_slot
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p k : ℕ) (a : P) (V : Set (Model 4)) (hV : IsOpen V)
      (hVW : V ⊆ chartDomain S.bundle S.adjoint a)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let sigma := LocalWeightedMatrixIBP.localWeightedVolume V
        (AdjointCoordinateDensity.density S.completion S.metricData.metric a)
      let read := fun j => sameSmallerNativeChartRead S hGeom p k a V hV hVW j x
    ∀ (l : (j : Fin (k+1)) → Lp (EuclideanSpace ℝ (TensorHSReadout.Index 4
        ASDDomains.coefficientDimension (CovariantSobolev.tensorRank p j.val))) 2 sigma),
      l 0 = read 0 →
      (∀ (i : ℕ) (hi : i+1 < k+1)
        (psi : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4
          ASDDomains.coefficientDimension (CovariantSobolev.tensorRank p (i+1)))),
        ContDiff ℝ ∞ psi → HasCompactSupport psi → tsupport psi ⊆ V →
        (∫ z, ⟪l ⟨i+1,hi⟩ z,psi z⟫_ℝ ∂sigma) =
        ∫ z, ⟪l ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩ z,
          AdjointTensorChartGreen.chartAdjoint S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint a basis (CovariantSobolev.tensorRank p i) psi z⟫_ℝ
            ∂sigma) →
      ∀ j : Fin (k+1), l j = read j := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  intro _P p k a V hV hVW x basis sigma read l hZero hGreen j
  have hVTarget : V ⊆ (extChartAt (𝓡 4) a).target := by
    intro z hz
    have h := hVW hz
    rw [chartDomain_full_value] at h
    exact h.1
  have hDensity : ContinuousOn (AdjointCoordinateDensity.density S.completion S.metricData.metric a) V :=
    (AdjointCoordinateDensity.density_contDiffOn S.metricData.metric a).continuousOn.mono hVTarget
  have hAll : ∀ n (hn : n < k+1), l ⟨n,hn⟩ = read ⟨n,hn⟩ := by
    intro n
    induction n with
    | zero => intro hn; exact hZero
    | succ n ih =>
      intro hn
      have hn0 : n < k+1 := Nat.lt_trans (Nat.lt_succ_self n) hn
      apply two_local_weak_slots_agree hV
        (AdjointCoordinateDensity.density S.completion S.metricData.metric a) hDensity
        (AdjointTensorChartGreen.chartAdjoint S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint a basis (CovariantSobolev.tensorRank p n))
        (l ⟨n+1,hn⟩) (read ⟨n+1,hn⟩) (l ⟨n,hn0⟩) (read ⟨n,hn0⟩)
          (ih hn0) (hGreen n hn)
      exact same_original_all_rank_native_green_equations_restrict_to_the_given_chart
        S hGeom p k a V hV hVW x n hn
  exact hAll j.val j.isLt

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankCompletedChartNorms
end -- original noncomputable section

end -- close preserved original ambient noncomputable scope
