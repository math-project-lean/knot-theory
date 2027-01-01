import KnotHolonomy.ContractRevision20261029.ActualNormalFiberInverseSmooth

/-! A constructed common patch for the literal normal coordinate map,
the original adjoint readout and both inverses.  This provides smooth
inverse coefficients for physical test construction without giving the
rough maximal-domain field any unproved regularity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualNormalInverseTestPatch
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeOrbifoldFiberChartContinuity NativeOrbifoldBaseDifferential
open NativeCoverCoordinateDifferential NativeContinuousTensorNormalLift NativeFixedChartTensorAssembly
open ActualNormalCoordinateLocalInverse ActualNormalTensorInverse ActualNormalFiberInverseSmooth

theorem actualNormalComposition_contDiffAt {p : ℕ}
    (R : Model 4 → AdjointModel →L[ℝ] AdjointModel)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (L : Model 4 → Model 4 →L[ℝ] Model 4) (z : Model 4)
    (hR : ContDiffAt ℝ ∞ R z) (hT : ContDiffAt ℝ ∞ T z) (hL : ContDiffAt ℝ ∞ L z) :
    ContDiffAt ℝ ∞ (fun y => actualNormalTensorModelComposition (R y) (T y) (L y)) z := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedSpace
  letI : NormedAddCommGroup
      ((ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hslots : ContDiffAt ℝ ∞ (fun y => (fun _ : Fin p => L y)) z :=
    contDiffAt_pi.mpr (fun _ => hL)
  have hi : ContDiffAt ℝ ∞
      (fun y => (T y).compContinuousLinearMap (fun _ : Fin p => L y)) z := by
    exact ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin p => Model 4) (fun _ : Fin p => Model 4) AdjointModel).contDiff.contDiffAt.comp
        z hslots).clm_apply hT
  exact ((ContinuousLinearMap.compContinuousMultilinearMapL
    ℝ (fun _ : Fin p => Model 4) AdjointModel AdjointModel).contDiff.contDiffAt.comp
      z hR).clm_apply hi

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- The neighborhood and the inverse regularity are constructed from the
same original geometry before any test coefficients are selected. -/
theorem exists_actualNormalInverseTestPatch (s : Completion.Surface d)
    (z₀ : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    let q := coverPoint nu (S.atlas.charts s).chart z₀
    ∃ e : OpenPartialHomeomorph (Model 4) (Model 4),
      ∃ R : Model 4 → AdjointModel →L[ℝ] AdjointModel,
      (e : Model 4 → Model 4) = coverCoordinates S.bundle (S.atlas.charts s) q ∧
      z₀.val ∈ e.source ∧ e.source ⊆ actualCoverCoordinatePatch S s q ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ R e.source ∧ ContDiffOn ℝ ∞ (fun z => (R z).inverse) e.source ∧
      ContDiffOn ℝ ∞
        (fun z => (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z).inverse) e.source ∧
      ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
        z.val ∈ e.source →
        R z.val = actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q := coverPoint nu (S.atlas.charts s).chart z₀
  obtain ⟨e₀,he₀,hz₀,he₀sub,he₀smooth,he₀inv⟩ :=
    exists_actualNormalCoordinateDiffeomorph S hS s z₀
  obtain ⟨U,hU,hqU,hUb,R,hR,hReq,hRinv⟩ :=
    exists_actualNormalFiberInverseSmooth S s q
  let W := OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∩
    (coverBaseExtension S.bundle (S.atlas.charts s) q) ⁻¹' U
  have hW : IsOpen W := by
    have hb : ContinuousOn (coverBaseExtension S.bundle (S.atlas.charts s) q)
        (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) := by
      intro z hz
      exact (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q
        ⟨z,hz⟩).continuousAt.continuousWithinAt
    exact hb.isOpen_inter_preimage (S.atlas.charts s).offAxis_open hU
  have hzW : z₀.val ∈ W := by
    refine ⟨z₀.property,?_⟩
    rw [mem_preimage,coverBaseExtension_apply]
    exact hqU
  let e := e₀.restr W
  have hes : e.source = e₀.source ∩ W := e₀.restr_source' W hW
  have hes₀ : e.source ⊆ e₀.source := by rw [hes]; exact inter_subset_left
  have hesW : e.source ⊆ W := by rw [hes]; exact inter_subset_right
  have hesub : e.source ⊆ actualCoverCoordinatePatch S s q :=
    fun z hz => he₀sub (hes₀ hz)
  have he : (e : Model 4 → Model 4) = coverCoordinates S.bundle (S.atlas.charts s) q := he₀
  have hsmooth : ContDiffOn ℝ ∞ e e.source := he₀smooth.mono hes₀
  have hinv : ContDiffOn ℝ ∞ e.symm e.target := by
    exact he₀inv.mono (fun y hy => hy.1)
  have hLinv : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z).inverse) e.source := by
    have hf : ContDiffOn ℝ ∞ (coverCoordinates S.bundle (S.atlas.charts s) q) e.source := by
      rwa [he] at hsmooth
    have hd : ContDiffOn ℝ ∞
        (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q)) e.source :=
      hf.fderiv_of_isOpen e.open_source (by simp)
    intro z hz
    have hzbase := hesub hz
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzbase.1⟩
    have hchart : coverPoint nu (S.atlas.charts s).chart zz ∈ (extChartAt (𝓡 4) q).source := by
      have hb := hzbase.2.1
      rwa [coverBaseExtension_apply S.bundle (S.atlas.charts s) q zz] at hb
    have hi := actualNormalChartDifferential_invertible S hS s q zz hchart
    exact (hi.contDiffAt_map_inverse.comp z
      (hd.contDiffAt (e.open_source.mem_nhds hz))).contDiffWithinAt
  refine ⟨e,R,he,?_,hesub,hsmooth,hinv,?_,hRinv.mono hesW,hLinv,?_⟩
  · rw [hes]
    exact ⟨hz₀,hzW⟩
  · exact hR.mono (fun z hz => (hesW hz).1)
  · intro z hz
    apply hReq z
    have hb := (hesW hz).2
    rwa [mem_preimage,coverBaseExtension_apply S.bundle (S.atlas.charts s) q z] at hb

#print axioms actualNormalComposition_contDiffAt
#print axioms exists_actualNormalInverseTestPatch
end KnotHolonomy.ContractRevision20261029.ActualNormalInverseTestPatch
end
