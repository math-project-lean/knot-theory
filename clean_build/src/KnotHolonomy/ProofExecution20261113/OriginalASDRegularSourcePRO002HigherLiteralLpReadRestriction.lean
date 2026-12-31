import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralReadRestriction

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
universe u v w


/-- A literal L2 value, used only where its equality with an existing Lp read
proves its MemLp admission. The fallback is never used in the core proofs. -/
def literalLp {V F : Type*} [MeasurableSpace V] [NormedAddCommGroup F]
    (μ : Measure V) (f : V → F) : Lp F 2 μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0

theorem lp_eq_literalLp_of_the_same_ae_read
    {V F : Type*} [MeasurableSpace V] [NormedAddCommGroup F]
    (μ : Measure V) (x : Lp F 2 μ) (f : V → F)
    (h : (fun q => x q) =ᵐ[μ] f) : x = literalLp μ f := by
  classical
  have hm : MemLp f 2 μ := (memLp_congr_ae h).mp (Lp.memLp x)
  simp only [literalLp,dif_pos hm]
  exact Lp.ext (h.trans hm.coeFn_toLp.symm)

theorem same_literal_Lp_tensor_reads_commute_with_the_given_original_jet_restriction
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
    ∀ {V : Type v} {F : Type w} [MeasurableSpace V]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (μc : Measure V)
      (Rl : Xl →L[ℝ] Lp F 2 μc) (Rk : Xk →L[ℝ] Lp F 2 μc)
      (literal : ASDAdjoint.CovariantTensor S.bundle p → V → F),
      (∀ (b : Core l) (x : Xl), x.val = jet l b →
        (fun q => Rl x q) =ᵐ[μc] literal b.val.val) →
      (∀ (b : Core k) (x : Xk), x.val = jet k b →
        (fun q => Rk x q) =ᵐ[μc] literal b.val.val) →
      Rl.comp I = Rk := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro p l k hlk Jet Core jet Xl Xk hXk I hI V F _ _ _ μc Rl Rk literal hl hk
  exact OriginalASDRegularSourcePRO002HigherLiteralReadRestriction.same_literal_tensor_reads_commute_with_the_given_original_jet_restriction
    S p l k hlk Xl Xk hXk I hI Rl Rk (fun T => literalLp μc (literal T))
    (fun b x hx => lp_eq_literalLp_of_the_same_ae_read μc (Rl x) _ (hl b x hx))
    (fun b x hx => lp_eq_literalLp_of_the_same_ae_read μc (Rk x) _ (hk b x hx))

theorem same_literal_Lp_target_reads_commute_with_the_given_original_target_restriction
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
    ∀ {V : Type v} {F : Type w} [MeasurableSpace V]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (μc : Measure V)
      (Rl : Yl →L[ℝ] Lp F 2 μc) (Rk : Yk →L[ℝ] Lp F 2 μc)
      (literal : ASDAdjoint.CovariantTensor S.bundle 0 → ASDAdjoint.CovariantTensor S.bundle 2 → V → F),
      (∀ (b0 : Core 0 (l-1)) (b2 : Core 2 (l-1)) (y : Yl),
        y.val = WithLp.toLp 2 (jet 0 (l-1) b0,jet 2 (l-1) b2) →
        (fun q => Rl y q) =ᵐ[μc] literal b0.val.val b2.val.val) →
      (∀ (b0 : Core 0 (k-1)) (b2 : Core 2 (k-1)) (y : Yk),
        y.val = WithLp.toLp 2 (jet 0 (k-1) b0,jet 2 (k-1) b2) →
        (fun q => Rk y q) =ᵐ[μc] literal b0.val.val b2.val.val) →
      Rl.comp I = Rk := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro l k hlk YT Core jet Yl Yk hYk I hI V F _ _ _ μc Rl Rk literal hl hk
  exact OriginalASDRegularSourcePRO002HigherLiteralReadRestriction.same_literal_target_reads_commute_with_the_given_original_target_restriction
    S l k hlk Yl Yk hYk I hI Rl Rk (fun T0 T2 => literalLp μc (literal T0 T2))
    (fun b0 b2 y hy => lp_eq_literalLp_of_the_same_ae_read μc (Rl y) _ (hl b0 b2 y hy))
    (fun b0 b2 y hy => lp_eq_literalLp_of_the_same_ae_read μc (Rk y) _ (hk b0 b2 y hy))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
