import KnotHolonomy.ContractRevision20261020.NativeCoverCoordinateDifferential
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTangentBasis
import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A genuine local inverse of the SAME original normal-cover coordinate
map. Invertibility follows from the original positive metric and actual
coverTangent, not from a new normal form or a chosen replacement chart.
The construction is off the axis, for physical compact test transport. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateLocalInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCoverCoordinateDifferential NativeOrbifoldBaseDifferential
open NativeNormalCoverTangentBasis NativeFixedChartTensorAssembly

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- The actual normal-to-original-chart differential is bijective. -/
theorem actualCoverCoordinates_fderiv_bijective (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      coverPoint nu (S.atlas.charts s).chart z ∈ (extChartAt (𝓡 4) q).source) :
    Bijective (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hinj : Injective (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val) := by
    intro v w hvw
    apply (actualAtlasCoverTangent_bijective S hS s z).injective
    rw [coverTangent_eq_coordinate_sum S.bundle (S.atlas.charts s) q z hz v,
      coverTangent_eq_coordinate_sum S.bundle (S.atlas.charts s) q z hz w,hvw]
  exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

def actualCoverCoordinatePatch (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion) : Set (Model 4) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∩
    (coverBaseExtension S.bundle (S.atlas.charts s) q) ⁻¹'
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q

theorem actualCoverCoordinatePatch_isOpen (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion) : IsOpen (actualCoverCoordinatePatch S s q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hf : ContinuousOn (coverBaseExtension S.bundle (S.atlas.charts s) q)
      (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) := by
    intro z hz
    exact (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q ⟨z,hz⟩).continuousAt.continuousWithinAt
  exact hf.isOpen_inter_preimage (S.atlas.charts s).offAxis_open
    (nativeTensorChartBase_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q)

theorem actualCoverCoordinatePatch_self (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    z.val ∈ actualCoverCoordinatePatch S s (coverPoint nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  refine ⟨z.property,?_⟩
  rw [mem_preimage,coverBaseExtension_apply]
  exact nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber S.bundle) _

include hS in
/-- Both maps are genuinely C∞ on a constructed common original chart
patch; this is a local diffeomorphism of the literal coverCoordinates. -/
theorem exists_actualNormalCoordinateDiffeomorph (s : Completion.Surface d)
    (z₀ : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    let q := coverPoint nu (S.atlas.charts s).chart z₀
    ∃ e : OpenPartialHomeomorph (Model 4) (Model 4),
      (e : Model 4 → Model 4) = coverCoordinates S.bundle (S.atlas.charts s) q ∧
      z₀.val ∈ e.source ∧ e.source ⊆ actualCoverCoordinatePatch S s q ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q := coverPoint nu (S.atlas.charts s).chart z₀
  let f := coverCoordinates S.bundle (S.atlas.charts s) q
  let U := actualCoverCoordinatePatch S s q
  have hU : IsOpen U := actualCoverCoordinatePatch_isOpen S s q
  have hzU : z₀.val ∈ U := actualCoverCoordinatePatch_self S s z₀
  have hz : coverPoint nu (S.atlas.charts s).chart z₀ ∈ (extChartAt (𝓡 4) q).source :=
    mem_extChartAt_source q
  have hf : ContDiffAt ℝ ∞ f z₀.val := coverCoordinates_contDiffAt S.bundle (S.atlas.charts s) q z₀ hz
  have hb := actualCoverCoordinates_fderiv_bijective S hS s q z₀ hz
  let L : Model 4 ≃L[ℝ] Model 4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z₀.val)
    (LinearMap.ker_eq_bot.mpr hb.injective) (LinearMap.range_eq_top.mpr hb.surjective)
  have hd : HasFDerivAt f (L : Model 4 →L[ℝ] Model 4) z₀.val :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  let e₀ := hf.toOpenPartialHomeomorph f hd (by simp)
  let e := e₀.restr U
  have he : (e : Model 4 → Model 4) = f := rfl
  have hes : e.source = e₀.source ∩ U := e₀.restr_source' U hU
  have hsub : e.source ⊆ U := by rw [hes]; exact inter_subset_right
  have hfs (z : Model 4) (hzs : z ∈ e.source) : ContDiffAt ℝ ∞ f z := by
    have hzU := hsub hzs
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzU.1⟩
    have hbase : coverPoint nu (S.atlas.charts s).chart zz ∈ (extChartAt (𝓡 4) q).source := by
      have hb := hzU.2.1
      rwa [coverBaseExtension_apply S.bundle (S.atlas.charts s) q zz] at hb
    exact coverCoordinates_contDiffAt S.bundle (S.atlas.charts s) q zz hbase
  refine ⟨e,he,?_,hsub,?_,?_⟩
  · rw [hes]
    exact ⟨hf.mem_toOpenPartialHomeomorph_source hd (by simp),hzU⟩
  · intro z hzs
    rw [he]
    exact (hfs z hzs).contDiffWithinAt
  · intro y hy
    have hz := e.map_target hy
    have hzU := hsub hz
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨e.symm y,hzU.1⟩
    have hbase : coverPoint nu (S.atlas.charts s).chart zz ∈ (extChartAt (𝓡 4) q).source := by
      have hb := hzU.2.1
      rwa [coverBaseExtension_apply S.bundle (S.atlas.charts s) q zz] at hb
    have hb' := actualCoverCoordinates_fderiv_bijective S hS s q zz hbase
    let L' : Model 4 ≃L[ℝ] Model 4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (e.symm y))
      (LinearMap.ker_eq_bot.mpr hb'.injective) (LinearMap.range_eq_top.mpr hb'.surjective)
    have hd' : HasFDerivAt (e : Model 4 → Model 4) (L' : Model 4 →L[ℝ] Model 4) (e.symm y) := by
      rw [he]
      exact ((hfs (e.symm y) hz).differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy hd' (by rw [he]; exact hfs _ hz)).contDiffWithinAt

#print axioms actualCoverCoordinates_fderiv_bijective
#print axioms exists_actualNormalCoordinateDiffeomorph
end KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateLocalInverse
end
