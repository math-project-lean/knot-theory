import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25CommonBaseConstruction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open GG17 GG13
theorem positiveNativeUniformizing_smoothInverseGerm (n : ℕ) (hn : 0<n)
    (x : Model 4) (hx : normalProjection x ≠ 0) :
    ∃ R : Model 4 → Model 4,
      R (normalUniformizingCoordinates n x)=x ∧
      ContDiffAt ℝ ∞ R (normalUniformizingCoordinates n x) ∧
      (∀ᶠ y in 𝓝 (normalUniformizingCoordinates n x), normalUniformizingCoordinates n (R y)=y) ∧
      ∀ᶠ w in 𝓝 x, R (normalUniformizingCoordinates n w)=w := by
  let z := normalProjection x
  let f := coverMap n
  have hc : ContDiffAt ℝ ∞ f z := coverMap_contDiffAt n hx
  have hD : (fderiv ℝ f z).toLinearMap.det ≠ 0 := by
    rw [originalCover_det_off_axis n z hx]; exact_mod_cast hn.ne'
  let A := (fderiv ℝ f z).toContinuousLinearEquivOfDetNeZero hD
  have hA : (A : E2 →L[ℝ] E2) = fderiv ℝ f z :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have hf : HasFDerivAt f (A : E2 →L[ℝ] E2) z := by
    rw [hA]; exact (hc.differentiableAt (by simp)).hasFDerivAt
  let e := hc.toOpenPartialHomeomorph f hf (by simp)
  have he : z∈e.source := hc.mem_toOpenPartialHomeomorph_source hf (by simp)
  have hi : ContDiffAt ℝ ∞ e.symm (f z) := by
    exact hc.to_localInverse hf (by simp)
  let R := fun y : Model 4 => y-normalInclusion (normalProjection y)+normalInclusion (e.symm (normalProjection y))
  have hp : normalProjection (normalUniformizingCoordinates n x)=f z :=
    normalProjection_normalUniformizingCoordinates n x
  refine ⟨R,?_,?_,?_,?_⟩
  · dsimp only [R]; rw [hp,show e.symm (f z)=z from e.left_inv he]
    change tangentialProjection x+normalInclusion (f z)-normalInclusion (f z)+normalInclusion z=x
    rw [add_sub_cancel_right]; exact original_native_decomposition x
  · exact (contDiffAt_id.sub (normalInclusion.contDiff.comp normalProjection.contDiff).contDiffAt).add
      (normalInclusion.contDiff.contDiffAt.comp _ ((hp ▸ hi).comp _ normalProjection.contDiff.contDiffAt))
  · have h : ∀ᶠ y in 𝓝 (normalUniformizingCoordinates n x), normalProjection y∈e.target :=
      normalProjection.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (hp ▸ e.map_source he))
    filter_upwards [h] with y hy
    simp only [R,normalUniformizingCoordinates,map_add,map_sub,original_normalProjection_inclusion,
      original_tangentialProjection_normalInclusion,sub_zero,add_zero,sub_self,zero_add]
    rw [show coverMap n (e.symm (normalProjection y))=normalProjection y from e.right_inv hy]
    exact original_native_decomposition y

  · have h : ∀ᶠ w in 𝓝 x, normalProjection w∈e.source :=
      normalProjection.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)
    filter_upwards [h] with w hw
    have hpw := normalProjection_normalUniformizingCoordinates n w
    dsimp only [R]; rw [hpw, show e.symm (coverMap n (normalProjection w))=normalProjection w from e.left_inv hw]
    change tangentialProjection w+normalInclusion (coverMap n (normalProjection w))-
      normalInclusion (coverMap n (normalProjection w))+normalInclusion (normalProjection w)=w
    rw [add_sub_cancel_right]; exact original_native_decomposition w
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.positiveNativeUniformizing_smoothInverseGerm
