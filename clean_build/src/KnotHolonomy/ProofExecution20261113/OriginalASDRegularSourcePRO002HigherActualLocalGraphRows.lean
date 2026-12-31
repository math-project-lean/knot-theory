import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualLocalGraphRows
universe u v w

/-- The unchanged original CoreGraph carries any fixed literal four-direction
local row to its same realized completed graph. This is the completion step;
the exact coefficient/core-row supplier is an explicit input to this lemma. -/
theorem same_original_realized_graph_retains_its_actual_fixed_local_rows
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
    ∀ (k : ℕ) (φ : P → ℝ) (a : ASDAdjoint.CovariantTensor S.bundle 1),
    let XT := ASDLinearization.SourceSpace S.measure k
    let YT := ASDLinearization.TargetSpace S.measure k
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k φ a
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k)
      (L : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k φ a SX TY L →
    ∀ {V : Type v} {F H : Type w} [MeasurableSpace V]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup H] [NormedSpace ℝ H]
      (μc : Measure V) (J : SX →L[ℝ] Lp F 2 μc)
      (D : Fin 4 → SX →L[ℝ] Lp F 2 μc) (R : TY →L[ℝ] Lp H 2 μc)
      (A : Fin 4 → V → F →L[ℝ] H) (B : V → F →L[ℝ] H),
      (∀ z ∈ CG, ∀ (x : SX) (y : TY), x.val = z.1 → y.val = z.2 →
        ∀ᵐ q ∂μc, R y q = (∑ i : Fin 4, A i q (D i x q)) + B q (J x q)) →
      ∀ x : SX, ∀ᵐ q ∂μc,
        R (L x) q = (∑ i : Fin 4, A i q (D i x q)) + B q (J x q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro k φ a XT YT CG SX TY hSX hTY L hL V F H _ _ _ _ _ μc J D R A B hRows x
  have hGraph : Set.range (fun x : SX => ((x : XT),(L x : YT))) = closure CG := hL.2.2.2.2
  have hAt : ((x : XT),(L x : YT)) ∈ closure CG := by
    rw [← hGraph]
    exact ⟨x,rfl⟩
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hAt
  have hCarriers (n : ℕ) : (z n).1 ∈ SX ∧ (z n).2 ∈ TY := by
    obtain ⟨b,u0,u2,r0,r2,F,hIn,hOut,hY,hP0,hP2,hExt,hDiv,hSD⟩ := hz n
    constructor
    · change (z n).1 ∈ (SX : Set XT)
      rw [hSX,hIn]
      exact subset_closure ⟨b,rfl⟩
    · change (z n).2 ∈ (TY : Set YT)
      rw [hTY]
      exact hY
  let zs (n : ℕ) : SX × TY :=
    (⟨(z n).1,(hCarriers n).1⟩,⟨(z n).2,(hCarriers n).2⟩)
  have hxs : Tendsto (fun n => (zs n).1) atTop (𝓝 x) := tendsto_subtype_rng.mpr ((continuous_fst.tendsto _).comp hlim)
  have hys : Tendsto (fun n => (zs n).2) atTop (𝓝 (L x)) := tendsto_subtype_rng.mpr ((continuous_snd.tendsto _).comp hlim)
  have hClosed := same_four_direction_row_is_closed_in_its_six_L2_reads μc J D R A B
  exact hClosed.mem_of_tendsto (hxs.prodMk_nhds hys)
    (Eventually.of_forall fun n => hRows (z n) (hz n) (zs n).1 (zs n).2 rfl rfl)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualLocalGraphRows
