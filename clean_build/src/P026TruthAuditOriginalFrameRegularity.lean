import P026OrdinaryConnection

/-! Smooth coordinates and inverse coordinates of the SAME constructed
frame in the SAME original adjoint geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)
  (σ : ∀ q, E.AmbientFiber q) (hσ : ASDReference.SmoothAmbientSection E σ)
  (J : ASDAdjoint.Geometry E)

def originalAdjointFrameMatrix (a : ASDGeometry.Complement G)
    (q : originalSectionOpen E σ hσ) : AdjointModel →L[ℝ] AdjointModel := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  exact (trivializationAt AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q.val
    |>.comp (originalSectionAdjointFrame E σ hσ q).toContinuousLinearEquiv.toContinuousLinearMap

theorem originalAdjointFrameMatrix_smooth (a : ASDGeometry.Complement G)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    q.val ∈ (trivializationAt AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel →L[ℝ] AdjointModel) ∞
      (originalAdjointFrameMatrix E σ hσ J a) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hq
  let e := trivializationAt AdjointModel (ASDAdjoint.Fiber E) a
  apply P026TruthAudit.contMDiffAt_clm_apply_iff.mpr
  intro T
  have hv := (e.contMDiffAt_section_iff hq).mp
    (originalFrameSection_contMDiffAt E σ hσ J T q)
  have hvO : ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞
      (fun p : originalSectionOpen E σ hσ =>
        (e ⟨p.val, originalFrameSection E σ hσ T p.val⟩).2) q :=
    hv.comp q contMDiff_subtype_val.contMDiffAt
  apply hvO.congr_of_eventuallyEq
  have hnear : ∀ᶠ p in 𝓝 q, p.val ∈ e.baseSet :=
    continuous_subtype_val.continuousAt (e.open_baseSet.mem_nhds hq)
  filter_upwards [hnear] with p hp
  rw [originalFrameSection_on]
  exact e.continuousLinearMapAt_apply_of_mem ℝ hp _

theorem originalAdjointFrameMatrix_isInvertible (a : ASDGeometry.Complement G)
    (q : originalSectionOpen E σ hσ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    q.val ∈ (trivializationAt AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
    (originalAdjointFrameMatrix E σ hσ J a q).IsInvertible := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro hq
  let e := trivializationAt AdjointModel (ASDAdjoint.Fiber E) a
  refine ⟨(originalSectionAdjointFrame E σ hσ q).toContinuousLinearEquiv.trans
    (e.continuousLinearEquivAt ℝ q.val hq), ?_⟩
  apply ContinuousLinearMap.ext
  intro T
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hq _).symm

theorem originalAdjointFrameMatrix_inverse_smooth (a : ASDGeometry.Complement G)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    q.val ∈ (trivializationAt AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel →L[ℝ] AdjointModel) ∞
      (fun p => (originalAdjointFrameMatrix E σ hσ J a p).inverse) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hq
  exact ContDiffAt.comp_contMDiffAt (f := originalAdjointFrameMatrix E σ hσ J a)
    (originalAdjointFrameMatrix_isInvertible E σ hσ J a q hq).contDiffAt_map_inverse
    (originalAdjointFrameMatrix_smooth E σ hσ J a q hq)

theorem originalAdjointFrameMatrix_inverse_read (a : ASDGeometry.Complement G)
    (q : originalSectionOpen E σ hσ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (hq : q.val ∈ (trivializationAt AdjointModel (ASDAdjoint.Fiber E) a).baseSet)
      (T : ASDAdjoint.Fiber E q.val),
    (originalAdjointFrameMatrix E σ hσ J a q).inverse
      ((trivializationAt AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q.val T) =
      (originalSectionAdjointFrame E σ hσ q).symm T := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro hq T
  have hread : originalAdjointFrameMatrix E σ hσ J a q
      ((originalSectionAdjointFrame E σ hσ q).symm T) =
      (trivializationAt AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q.val T := by
    simp only [originalAdjointFrameMatrix, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply]
  rw [← hread]
  exact (originalAdjointFrameMatrix_isInvertible E σ hσ J a q hq).inverse_apply_self _

theorem originalFrameCoordinates_contMDiffAt (T : ASDAdjoint.Section E)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun p => (⟨p, T p⟩ : TotalSpace AdjointModel (ASDAdjoint.Fiber E))) q.val →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞
      (fun p : originalSectionOpen E σ hσ => (originalSectionAdjointFrame E σ hσ p).symm (T p.val)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT
  let e := trivializationAt AdjointModel (ASDAdjoint.Fiber E) q.val
  have hq : q.val ∈ e.baseSet := mem_baseSet_trivializationAt AdjointModel (ASDAdjoint.Fiber E) q.val
  have hc := (e.contMDiffAt_section_iff hq).mp hT
  have hcO : ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞
      (fun p : originalSectionOpen E σ hσ => (e ⟨p.val, T p.val⟩).2) q :=
    hc.comp q contMDiff_subtype_val.contMDiffAt
  have hprod := (originalAdjointFrameMatrix_inverse_smooth E σ hσ J q.val q hq).clm_apply hcO
  apply hprod.congr_of_eventuallyEq
  have hnear : ∀ᶠ p in 𝓝 q, p.val ∈ e.baseSet :=
    continuous_subtype_val.continuousAt (e.open_baseSet.mem_nhds hq)
  filter_upwards [hnear] with p hp
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp]
  exact (originalAdjointFrameMatrix_inverse_read E σ hσ J q.val p hp (T p.val)).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
