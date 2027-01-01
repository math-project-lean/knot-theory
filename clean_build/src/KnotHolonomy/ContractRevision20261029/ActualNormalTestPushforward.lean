import KnotHolonomy.ContractRevision20261029.ActualNormalInverseTestPatch

/-! Compact normal test tensors are transported through the literal
original coordinate and adjoint inverses. The output is a globally
smooth compact fixed-chart model, and its actual normal readout is the
given test. No regularity of a maximal-domain unknown is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTestPushforward
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeOrbifoldFiberChartContinuity NativeOrbifoldBaseDifferential NativeCoverCoordinateDifferential
open NativeContinuousTensorNormalLift NativeFixedChartTensorAssembly
open ActualNormalCoordinateLocalInverse ActualNormalTensorInverse ActualNormalInverseTestPatch

def normalTestPushforward {F : Type*} [Zero F]
    (e : OpenPartialHomeomorph (Model 4) (Model 4)) (B : Model 4 → F) : Model 4 → F :=
  e.target.indicator (fun y => B (e.symm y))

theorem normalTestPushforward_apply {F : Type*} [Zero F]
    (e : OpenPartialHomeomorph (Model 4) (Model 4)) (B : Model 4 → F)
    {z : Model 4} (hz : z ∈ e.source) : normalTestPushforward e B (e z) = B z := by
  rw [normalTestPushforward,indicator_of_mem (e.map_source hz),e.left_inv hz]

theorem normalTestPushforward_tsupport {F : Type*} [Zero F]
    (e : OpenPartialHomeomorph (Model 4) (Model 4)) (B : Model 4 → F)
    (hB : HasCompactSupport B) (hs : tsupport B ⊆ e.source) :
    tsupport (normalTestPushforward e B) ⊆ e '' tsupport B := by
  have hK : IsCompact (e '' tsupport B) :=
    hB.isCompact.image_of_continuousOn (e.continuousOn.mono hs)
  apply closure_minimal _ hK.isClosed
  intro y hy
  by_cases hyt : y ∈ e.target
  · have hBy : B (e.symm y) ≠ 0 := by
      simpa only [mem_support,normalTestPushforward,indicator_of_mem hyt] using hy
    exact ⟨e.symm y,subset_tsupport B hBy,e.right_inv hyt⟩
  · exact False.elim (hy (by simp [normalTestPushforward,indicator_of_notMem hyt]))

theorem normalTestPushforward_compact {F : Type*} [Zero F]
    (e : OpenPartialHomeomorph (Model 4) (Model 4)) (B : Model 4 → F)
    (hB : HasCompactSupport B) (hs : tsupport B ⊆ e.source) :
    HasCompactSupport (normalTestPushforward e B) :=
  (hB.isCompact.image_of_continuousOn (e.continuousOn.mono hs)).of_isClosed_subset
    (isClosed_tsupport _) (normalTestPushforward_tsupport e B hB hs)

theorem normalTestPushforward_contDiff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph (Model 4) (Model 4)) (B : Model 4 → F)
    (he : ContDiffOn ℝ ∞ e.symm e.target) (hB : ContDiffOn ℝ ∞ B e.source)
    (hc : HasCompactSupport B) (hs : tsupport B ⊆ e.source) :
    ContDiff ℝ ∞ (normalTestPushforward e B) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ e.target
  · have hcomp := (hB.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).comp y
      (he.contDiffAt (e.open_target.mem_nhds hy))
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with x hx
    exact indicator_of_mem hx _
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Model 4 => (0 : F)) y).congr_of_eventuallyEq
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hys
    obtain ⟨z,hz,rfl⟩ := normalTestPushforward_tsupport e B hc hs hys
    exact hy (e.map_source (hs hz))

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- Every compact smooth test on one constructed genuine normal patch
has smooth compact coefficients in the original physical chart. The
normal readout equality retains every covariant slot and the exact fiber
map, rather than only scalar norms. -/
theorem exists_actualNormalSmoothTestModel (s : Completion.Surface d)
    (z₀ : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    let q := coverPoint nu (S.atlas.charts s).chart z₀
    ∃ e : OpenPartialHomeomorph (Model 4) (Model 4),
      (e : Model 4 → Model 4) = coverCoordinates S.bundle (S.atlas.charts s) q ∧
      z₀.val ∈ e.source ∧ e.source ⊆ actualCoverCoordinatePatch S s q ∧
      ∀ (p : ℕ) (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ e.source →
        ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel,
          ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ e.target ∧
          tsupport F ⊆ e '' tsupport T ∧
          ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
            z.val ∈ e.source →
            actualNormalTensorModelComposition
              (actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z)
              (F (coverCoordinates S.bundle (S.atlas.charts s) q z.val))
              (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val) = T z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q := coverPoint nu (S.atlas.charts s).chart z₀
  obtain ⟨e,R,he,hz₀,hes,hef,hei,hR,hRi,hLi,hReq⟩ :=
    exists_actualNormalInverseTestPatch S hS s z₀
  refine ⟨e,he,hz₀,hes,?_⟩
  intro p T hT hTc hTs
  let B (z : Model 4) := actualNormalTensorModelComposition (R z).inverse (T z)
    (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z).inverse
  have hBs : Function.support B ⊆ Function.support T := by
    intro z hz
    contrapose! hz
    apply notMem_support.mpr
    apply ContinuousMultilinearMap.ext
    intro v
    change (R z).inverse (T z (fun j =>
      (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z).inverse (v j))) = 0
    rw [show T z = 0 from notMem_support.mp hz]
    simp
  have hBts : tsupport B ⊆ tsupport T := closure_mono hBs
  have hBc : HasCompactSupport B := hTc.mono hBs
  have hBon : ContDiffOn ℝ ∞ B e.source := by
    intro z hz
    exact (actualNormalComposition_contDiffAt _ T _ z
      (hRi.contDiffAt (e.open_source.mem_nhds hz)) hT.contDiffAt
      (hLi.contDiffAt (e.open_source.mem_nhds hz))).contDiffWithinAt
  let F := normalTestPushforward e B
  have hFts : tsupport F ⊆ e.target := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := normalTestPushforward_tsupport e B hBc (hBts.trans hTs) hy
    exact e.map_source (hTs (hBts hz))
  refine ⟨F,normalTestPushforward_contDiff e B hei hBon hBc (hBts.trans hTs),
    normalTestPushforward_compact e B hBc (hBts.trans hTs),hFts,
    (normalTestPushforward_tsupport e B hBc (hBts.trans hTs)).trans (image_mono hBts),?_⟩
  intro z hz
  have hF : F (coverCoordinates S.bundle (S.atlas.charts s) q z.val) =
      actualNormalTensorInverse S s q z (T z.val) := by
    rw [← he]
    change normalTestPushforward e B (e z.val) = _
    rw [normalTestPushforward_apply e B hz]
    change actualNormalTensorModelComposition (R z.val).inverse (T z.val) _ = _
    rw [hReq z hz]
    rfl
  rw [hF]
  apply actualNormalTensorInverse_right_inverse S hS s q z (T z.val)
  have hb := (hes hz).2
  rwa [mem_preimage,coverBaseExtension_apply S.bundle (S.atlas.charts s) q z] at hb

#print axioms normalTestPushforward_contDiff
#print axioms exists_actualNormalSmoothTestModel
end KnotHolonomy.ContractRevision20261029.ActualNormalTestPushforward
end
