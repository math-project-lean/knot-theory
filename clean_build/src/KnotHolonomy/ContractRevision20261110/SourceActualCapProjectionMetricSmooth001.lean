import KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001

/-!
The downstairs tensor just constructed has the literal local formula
obtained from the inverse of the ACTUAL punctured projection chart.  It
is therefore smooth on the ordinary cap complement, independently of
the sheet used in its definition.  The same filled tensor supplies the
full-axis native metric; no coarse-axis smoothness is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetricSmooth001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapCoverChartReadback
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth SourceCapFullDiskTransition
open SourceCapPuncturedProjection SourceActualCapEvenlyCovered SourceSmoothTensorPullback
open SourceActualCapProjectionMetric001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

variable (g : ∀ z : CapFilledCarrier x d n,
  E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (hdeck : letI := capFilledChartedSpace x d n hn
    ∀ z : CapFilledCarrier x d n, ∀ u v : TangentSpace (𝓡∂ 4) z,
    g (capFilledPositiveDeck x d n z)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v) = g z u v)

include hdeck in
theorem capDownstairsMetric_local_inverse (e : CapCyclicComplementCover x d n)
    (q : ClosedBall4) (hq : q ∈ (capProjectionLocalDiffeomorph x d n hn e).target) :
    letI := capFilledChartedSpace x d n hn
    capDownstairsMetric x d n hn g q =
      smoothTensorPullback (𝓡∂ 4) (𝓡∂ 4)
        (capProjectionLocalDiffeomorph x d n hn e).symm g q := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let f := capProjectionLocalDiffeomorph x d n hn e
  have hsrc : f.symm q ∈ (capFilledCoverChart x d n e).source := by
    rw [← capProjectionLocalDiffeomorph_source x d n hn e]
    exact f.map_target hq
  obtain ⟨a,ha⟩ := capFilledCoverChart_source_cover x d n e (f.symm q) hsrc
  have hbase : (capCyclicCoverProjection x d n a).val = q := by
    calc
      (capCyclicCoverProjection x d n a).val = capBranchedProjection x d n (f.symm q) :=
        congrArg (capBranchedProjection x d n) ha
      _ = f (f.symm q) := (capProjectionLocalDiffeomorph_value x d n hn e _ hsrc).symm
      _ = q := f.right_inv hq
  have hid : capBranchedProjection x d n ∘ f.symm =ᶠ[𝓝 q] id := by
    filter_upwards [f.open_target.mem_nhds hq] with y hy
    have hs : f.symm y ∈ (capFilledCoverChart x d n e).source := by
      rw [← capProjectionLocalDiffeomorph_source x d n hn e]
      exact f.map_target hy
    exact (capProjectionLocalDiffeomorph_value x d n hn e _ hs).symm.trans (f.right_inv hy)
  have hf : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f.symm q :=
    (f.contMDiffOn_invFun q hq).contMDiffAt (f.open_target.mem_nhds hq)
      |>.mdifferentiableAt (by simp)
  have hπ : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (f.symm q) := by
    rw [← ha]
    exact (capBranchedProjection_smoothAt_cover x d n hn a).mdifferentiableAt (by simp)
  have hd : (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (f.symm q)).comp
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) f.symm q) = ContinuousLinearMap.id ℝ E4 := by
    rw [← mfderiv_comp q hπ hf,hid.mfderiv_eq,mfderiv_id]
    rfl
  have hinv (v : E4) : mfderiv (𝓡∂ 4) (𝓡∂ 4) f.symm q v =
      (capProjectionTangentEquiv x d n hn a).symm v := by
    apply (capProjectionTangentEquiv x d n hn a).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have h := congrArg (fun L : E4 →L[ℝ] E4 => L v) hd
    rw [← ha] at h
    exact h
  ext u v
  calc
    capDownstairsMetric x d n hn g q u v =
        capDownstairsMetric x d n hn g (capCyclicCoverProjection x d n a).val u v := by rw [hbase]
    _ = g (capCoverInclusion x d n a)
        ((capProjectionTangentEquiv x d n hn a).symm u)
        ((capProjectionTangentEquiv x d n hn a).symm v) := by
      rw [capDownstairsMetric_readback x d n hn g hdeck a]
      rfl
    _ = smoothTensorPullback (𝓡∂ 4) (𝓡∂ 4) f.symm g q u v := by
      rw [smoothTensorPullback_apply,hinv u,hinv v,← ha]
      rfl

variable (hSmooth : letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
  (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2))

include hSmooth in
theorem capInverseChartMetric_quadratic_smooth (e : CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) ClosedBall4 =>
        smoothTensorPullback (𝓡∂ 4) (𝓡∂ 4)
          (capProjectionLocalDiffeomorph x d n hn e).symm g z.proj z.2 z.2)
      {z | z.proj ∈ (capProjectionLocalDiffeomorph x d n hn e).target} := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let f := capProjectionLocalDiffeomorph x d n hn e
  have ht := f.contMDiffOn_invFun.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    f.open_target.uniqueMDiffOn
  apply (hSmooth.comp_contMDiffOn ht).congr
  intro z hz
  have hfc := (f.contMDiffOn_invFun z.proj hz).contMDiffAt (f.open_target.mem_nhds hz)
  have hfd := hfc.mdifferentiableAt (by simp)
  simp only [Function.comp_apply]
  rw [tangentMapWithin_eq_tangentMap (f.open_target.uniqueMDiffOn z.proj hz) hfd]
  rfl

include hdeck hSmooth in
theorem capDownstairsMetric_quadratic_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) ClosedBall4 => capDownstairsMetric x d n hn g z.proj z.2 z.2)
      {z | z.proj ∈ capPuncturedBallOpen x d} := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro z hz
  let y : SourceCapComplement x d := ⟨z.proj,hz⟩
  obtain ⟨e,he⟩ := capCyclicCoverProjection_surjective x d n y
  let f := capProjectionLocalDiffeomorph x d n hn e
  have hsrc : capCoverInclusion x d n e ∈ f.source := by
    rw [capProjectionLocalDiffeomorph_source]
    exact SourceCapFilledChartedSpace.capFilledCoverChart_mem_source x d n e
  have hq : z.proj ∈ f.target := by
    have h := f.map_source hsrc
    rw [capProjectionLocalDiffeomorph_value x d n hn e _
      (SourceCapFilledChartedSpace.capFilledCoverChart_mem_source x d n e),
      capBranchedProjection_cover,he] at h
    exact h
  have hproj : ContMDiff (𝓡∂ 4).tangent (𝓡∂ 4) ∞
      (fun z : TangentBundle (𝓡∂ 4) ClosedBall4 => z.proj) := contMDiff_proj _
  have hopen : IsOpen {w : TangentBundle (𝓡∂ 4) ClosedBall4 | w.proj ∈ f.target} :=
    f.open_target.preimage hproj.continuous
  have hlocWithin := capInverseChartMetric_quadratic_smooth x d n hn g hSmooth e z hq
  have hloc := hlocWithin.contMDiffAt (hopen.mem_nhds hq)
  have heq : (fun w : TangentBundle (𝓡∂ 4) ClosedBall4 =>
      capDownstairsMetric x d n hn g w.proj w.2 w.2) =ᶠ[𝓝 z]
      (fun w => smoothTensorPullback (𝓡∂ 4) (𝓡∂ 4) f.symm g w.proj w.2 w.2) := by
    filter_upwards [hopen.mem_nhds hq] with w hw
    rw [capDownstairsMetric_local_inverse x d n hn g hdeck e w.proj hw]
    rfl
  exact (hloc.congr_of_eventuallyEq heq).contMDiffWithinAt

#print axioms capDownstairsMetric_local_inverse
#print axioms capDownstairsMetric_quadratic_smooth
end KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetricSmooth001
