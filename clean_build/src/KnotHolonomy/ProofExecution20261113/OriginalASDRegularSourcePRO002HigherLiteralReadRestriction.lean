import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeOrderAndCompactCutoff

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralReadRestriction
universe u v

/-- Literal tensor reads at two native orders agree through the given actual
restriction, because the original restricted core keeps the identical tensor. -/
theorem same_literal_tensor_reads_commute_with_the_given_original_jet_restriction
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (p l k : ℕ) (hlk : l ≤ k),
    let Jet := fun m => ASDDomains.JetSpace S.measure p m
    let Core := fun m => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p m
    let jet := fun m => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p m
    ∀ (Xl : Submodule ℝ (Jet l)) (Xk : Submodule ℝ (Jet k))
      (hXk : (Xk : Set (Jet k)) = ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k)
      (I : Xk →L[ℝ] Xl),
      (∀ x : Xk, (I x).val = actualOriginalJetRestriction S p l k hlk x.val) →
    ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (Rl : Xl →L[ℝ] F) (Rk : Xk →L[ℝ] F)
      (value : ASDAdjoint.CovariantTensor S.bundle p → F),
      (∀ (b : Core l) (x : Xl), x.val = jet l b → Rl x = value b.val.val) →
      (∀ (b : Core k) (x : Xk), x.val = jet k b → Rk x = value b.val.val) →
      Rl.comp I = Rk := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro p l k hlk Jet Core jet Xl Xk hXk I hI F _ _ Rl Rk value hl hk
  apply ContinuousLinearMap.ext
  intro x
  have hx : x.val ∈ closure (Set.range (jet k)) := by
    change x.val ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k
    rw [←hXk]
    exact x.property
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hx
  choose b hb using hz
  let xs (n : ℕ) : Xk := ⟨z n,by
    change z n ∈ (Xk : Set (Jet k))
    rw [hXk]
    exact subset_closure ⟨b n,hb n⟩⟩
  have hxs : Tendsto xs atTop (𝓝 x) := tendsto_subtype_rng.mpr hlim
  have he (n : ℕ) : Rl (I (xs n)) = Rk (xs n) := by
    let bl := actualOriginalCoreRestriction S p l k hlk (b n)
    have hlow : (I (xs n)).val = jet l bl := by
      rw [hI]
      change actualOriginalJetRestriction S p l k hlk (z n) = _
      rw [←hb n]
      rfl
    rw [hl bl (I (xs n)) hlow,hk (b n) (xs n) (hb n).symm]
    rfl
  exact tendsto_nhds_unique (((Rl.comp I).continuous.tendsto x).comp hxs)
    (((Rk.continuous.tendsto x).comp hxs).congr (fun n => (he n).symm))

/-- The same argument for the original paired target core keeps both physical
ranks and the given target restriction. It is the coherence step needed when
reading the actual higher forcing in a lower-order Pa equation. -/
theorem same_literal_target_reads_commute_with_the_given_original_target_restriction
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (l k : ℕ) (hlk : l ≤ k),
    let YT := fun m => ASDLinearization.TargetSpace S.measure m
    let Core := fun p m => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p m
    let jet := fun p m => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p m
    ∀ (Yl : Submodule ℝ (YT l)) (Yk : Submodule ℝ (YT k))
      (hYk : (Yk : Set (YT k)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k)
      (I : Yk →L[ℝ] Yl),
      (∀ y : Yk, (I y).val = actualOriginalTargetJetRestriction S l k hlk y.val) →
    ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (Rl : Yl →L[ℝ] F) (Rk : Yk →L[ℝ] F)
      (value : ASDAdjoint.CovariantTensor S.bundle 0 → ASDAdjoint.CovariantTensor S.bundle 2 → F),
      (∀ (b0 : Core 0 (l-1)) (b2 : Core 2 (l-1)) (y : Yl),
        y.val = WithLp.toLp 2 (jet 0 (l-1) b0,jet 2 (l-1) b2) →
        Rl y = value b0.val.val b2.val.val) →
      (∀ (b0 : Core 0 (k-1)) (b2 : Core 2 (k-1)) (y : Yk),
        y.val = WithLp.toLp 2 (jet 0 (k-1) b0,jet 2 (k-1) b2) →
        Rk y = value b0.val.val b2.val.val) →
      Rl.comp I = Rk := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro l k hlk YT Core jet Yl Yk hYk I hI F _ _ Rl Rk value hl hk
  apply ContinuousLinearMap.ext
  intro y
  let TC := ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint k
  have hy : y.val ∈ closure TC := by
    change y.val ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k
    rw [←hYk]
    exact y.property
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hy
  let ys (n : ℕ) : Yk := ⟨z n,by
    change z n ∈ (Yk : Set (YT k))
    rw [hYk]
    exact subset_closure (hz n)⟩
  have hys : Tendsto ys atTop (𝓝 y) := tendsto_subtype_rng.mpr hlim
  have he (n : ℕ) : Rl (I (ys n)) = Rk (ys n) := by
    obtain ⟨b0,b2,F2,hpair,hF2⟩ := hz n
    let b0l := actualOriginalCoreRestriction S 0 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1) b0
    let b2l := actualOriginalCoreRestriction S 2 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1) b2
    have hlow : (I (ys n)).val = WithLp.toLp 2 (jet 0 (l-1) b0l,jet 2 (l-1) b2l) := by
      rw [hI]
      change actualOriginalTargetJetRestriction S l k hlk (z n) = _
      rw [hpair]
      rfl
    rw [hl b0l b2l (I (ys n)) hlow,hk b0 b2 (ys n) hpair]
    rfl
  exact tendsto_nhds_unique (((Rl.comp I).continuous.tendsto y).comp hys)
    (((Rk.continuous.tendsto y).comp hys).congr (fun n => (he n).symm))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralReadRestriction
