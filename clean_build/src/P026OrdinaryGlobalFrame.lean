import P026OrdinaryActualFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261026 NativeActualSectionUnitaryFrame
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeOrbifoldLiftRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

def actualOriginalPoint (q : Complement G) :
    originalSectionOpen E (actualAmbientSection E) (actualAmbientSection_smooth E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨q, (sectionNonzeroOpen_mem E.bundle (actualAmbientSection E)
    (actualAmbientSection_smooth E) q.val).2 (actualAmbientSection_nonzero E q.val)⟩

def actualOriginalFrame (q : Complement G) :
    AdjointModel ≃ₗᵢ[ℝ] Fiber E q :=
  originalSectionAdjointFrame E (actualAmbientSection E) (actualAmbientSection_smooth E)
    (actualOriginalPoint E q)

theorem actualOriginalFrame_section (q : Complement G) (T : AdjointModel) :
    originalFrameSection E (actualAmbientSection E) (actualAmbientSection_smooth E) T q =
      actualOriginalFrame E q T :=
  originalFrameSection_on E (actualAmbientSection E) (actualAmbientSection_smooth E) T
    (actualOriginalPoint E q)

theorem actualOriginalFrame_smooth (J : ASDAdjoint.Geometry E) (T : AdjointModel) :
    SmoothSection E J
      (originalFrameSection E (actualAmbientSection E) (actualAmbientSection_smooth E) T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q
  exact originalFrameSection_contMDiffAt E (actualAmbientSection E)
    (actualAmbientSection_smooth E) J T (actualOriginalPoint E q)

def actualRetainedFrame {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (z : Model 4) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  classical
  exact if hz : z ∈ OffAxisSource ν C.chart then
    (actualOriginalFrame E (coverPoint ν C.chart ⟨z,hz⟩)).trans (C.fiberIsometry ⟨z,hz⟩)
  else LinearIsometryEquiv.refl ℝ _

theorem actualRetainedFrame_read {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (z : OffAxisSource ν C.chart) (T : AdjointModel) :
    actualRetainedFrame E C z.val T =
      C.fiberIsometry z (actualOriginalFrame E (coverPoint ν C.chart z) T) := by
  simp only [actualRetainedFrame, dite_eq_left z.property, LinearIsometryEquiv.trans_apply]

theorem actualRetainedFrame_smooth {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (J : ASDAdjoint.Geometry E) :
    ContDiffOn ℝ ∞ (fun z => (actualRetainedFrame E C z).toContinuousLinearEquiv.toContinuousLinearMap)
      (OffAxisSource ν C.chart) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply ContMDiffAt.contDiffAt
  apply P026TruthAudit.contMDiffAt_clm_apply_iff.mpr
  intro T
  have h := localLift_contDiffOn E J C
    (originalFrameSection E (actualAmbientSection E) (actualAmbientSection_smooth E) T)
    (actualOriginalFrame_smooth E J T)
  apply ((h z hz).contDiffAt (C.offAxis_open.mem_nhds hz)).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [C.offAxis_open.mem_nhds hz] with w hw
  change actualRetainedFrame E C w T = _
  rw [actualRetainedFrame_read E C ⟨w,hw⟩ T]
  simp only [localLift, dite_eq_left hw, actualOriginalFrame_section]

theorem actualRetainedFrame_inverse_smooth {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega) (J : ASDAdjoint.Geometry E) :
    ContDiffOn ℝ ∞
      (fun z => (actualRetainedFrame E C z).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (OffAxisSource ν C.chart) := by
  intro z hz
  let f := fun w => (actualRetainedFrame E C w).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := ((actualRetainedFrame_smooth E C J) z hz).contDiffAt (C.offAxis_open.mem_nhds hz)
  have hi : (f z).IsInvertible := ⟨(actualRetainedFrame E C z).toContinuousLinearEquiv, rfl⟩
  have hs := hi.contDiffAt_map_inverse.comp z hf
  have heq : (fun w => (f w).inverse) =
      (fun w => (actualRetainedFrame E C w).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext w
    exact ContinuousLinearMap.inverse_equiv _
  change ContDiffAt ℝ ∞ (fun w => (f w).inverse) z at hs
  rw [heq] at hs
  exact hs.contDiffWithinAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
