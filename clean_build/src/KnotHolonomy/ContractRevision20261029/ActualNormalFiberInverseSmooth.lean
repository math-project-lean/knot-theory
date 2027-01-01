import KnotHolonomy.ContractRevision20261029.ActualNormalTensorInverse
import KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport

/-! Smooth inverse of the SAME actual normal fiber readout on a
constructed physical chart neighborhood. The original local smooth-frame
supplier is reused. Its invertibility follows from the original adjoint
isometry, and inverse smoothness is a conclusion. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualNormalFiberInverseSmooth
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeOrbifoldFiberChartContinuity NativeOrbifoldBaseDifferential
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open ActualNormalTensorInverse

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The actual fiber map and its inverse are C∞ on a constructed common
off-axis patch; no unknown tensor participates in these hypotheses. -/
theorem exists_actualNormalFiberInverseSmooth (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (ASDGeometry.Complement S.completion), IsOpen U ∧ q ∈ U ∧
      U ⊆ (trivializationAt AdjointModel (Fiber S.bundle) q).baseSet ∧
      ∃ R : Model 4 → AdjointModel →L[ℝ] AdjointModel,
        ContDiffOn ℝ ∞ R (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) ∧
        (∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
          coverPoint nu (S.atlas.charts s).chart z ∈ U →
          R z.val = actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z) ∧
        ContDiffOn ℝ ∞ (fun z => (R z).inverse)
          (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∩
            (coverBaseExtension S.bundle (S.atlas.charts s) q) ⁻¹' U) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  let O : TopologicalSpace.Opens (Model 4) :=
    ⟨OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
  obtain ⟨U,hU,hqU,hUb,Q,hQ,hQeq⟩ :=
    actualFiberChart_smooth_near S.bundle S.adjoint (S.atlas.charts s) q
  let R (z : Model 4) : AdjointModel →L[ℝ] AdjointModel :=
    if hz : z ∈ (O : Set (Model 4)) then Q ⟨z,hz⟩ else 0
  have hR : ContDiffOn ℝ ∞ R (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) := by
    intro z hz
    let zz : O := ⟨z,hz⟩
    have hsub : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,AdjointModel →L[ℝ] AdjointModel) ∞
        (fun w : O => R w.val) zz := by
      apply (hQ zz).congr_of_eventuallyEq
      exact Eventually.of_forall (fun w => by
        dsimp only [R]
        rw [dif_pos (show w.val ∈ (O : Set (Model 4)) from w.property)])
    exact (contMDiffAt_subtype_iff.mp hsub).contDiffAt.contDiffWithinAt
  have heq (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (hz : coverPoint nu (S.atlas.charts s).chart z ∈ U) :
      R z.val = actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z := by
    change (if h : z.val ∈ (O : Set (Model 4)) then Q ⟨z.val,h⟩ else 0) = _
    rw [dif_pos (show z.val ∈ (O : Set (Model 4)) from z.property)]
    exact (hQeq z hz).symm
  refine ⟨U,hU,hqU,hUb,R,hR,heq,?_⟩
  intro z hz
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hz.1⟩
  have hbase : coverPoint nu (S.atlas.charts s).chart zz ∈ U := by
    have hb := hz.2
    rwa [mem_preimage,coverBaseExtension_apply S.bundle (S.atlas.charts s) q zz] at hb
  have hinv : (R z).IsInvertible := by
    rw [heq zz hbase]
    exact actualNormalFiberChart_invertible S s q zz (hUb hbase)
  have hRz : ContDiffAt ℝ ∞ R z :=
    hR.contDiffAt ((S.atlas.charts s).offAxis_open.mem_nhds hz.1)
  exact (hinv.contDiffAt_map_inverse.comp z hRz).contDiffWithinAt

#print axioms exists_actualNormalFiberInverseSmooth
end KnotHolonomy.ContractRevision20261029.ActualNormalFiberInverseSmooth
end
