import CoarseDeriv036
import AxisBlocks036

noncomputable section

open Set Filter Function Manifold
open scoped Topology Manifold ContDiff

set_option autoImplicit false

namespace Knot036.Chart

local notation "I₄" => 𝓘(ℝ, Plane)
local notation "I₂" => 𝓘(ℝ, Axis2)

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace Axis2 M] [ChartedSpace Plane X] [IsManifold I₂ ∞ M] [IsManifold I₄ ∞ X]

theorem restricted_axis (f : M → X) (e : PartialDiffeomorph I₄ I₄ Plane X ∞) (y : M)
    (hf : ContMDiffAt I₂ I₄ ∞ f y) (hi : Function.Injective (mfderiv I₂ I₄ f y))
    (hp : f y ∈ e.target) (hz : ∀ᶠ z in 𝓝 y, planeLast (e.symm (f z)) = 0) :
    let W : M → Axis2 := fun z => planeFirst (e.symm (f z))
    ContMDiffAt I₂ I₂ ∞ W y ∧ Function.Bijective (mfderiv I₂ I₂ W y) ∧
      ∀ v : TangentSpace I₂ y,
        mfderiv I₄ I₄ e.symm (f y) (mfderiv I₂ I₄ f y v) =
          axisBase (mfderiv I₂ I₂ W y v) := by
  let F : M → Plane := (e.symm : X → Plane) ∘ f
  let W : M → Axis2 := (planeFirst : Plane → Axis2) ∘ F
  change ContMDiffAt I₂ I₂ ∞ W y ∧ Function.Bijective (mfderiv I₂ I₂ W y) ∧
    ∀ v : TangentSpace I₂ y,
      mfderiv I₄ I₄ e.symm (f y) (mfderiv I₂ I₄ f y v) = axisBase (mfderiv I₂ I₂ W y v)
  have he : ContMDiffAt I₄ I₄ ∞ (e.symm : X → Plane) (f y) :=
    e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hp)
  have hF : ContMDiffAt I₂ I₄ ∞ F y := he.comp y hf
  have hproj : ContMDiffAt I₄ I₂ ∞ (planeFirst : Plane → Axis2) (F y) :=
    planeFirst.contMDiffAt
  have hW : ContMDiffAt I₂ I₂ ∞ W y := hproj.comp y hF
  have hIncl : ContMDiffAt I₂ I₄ ∞ (inclAxis : Axis2 → Plane) (W y) :=
    inclAxis.contMDiffAt
  have hzero : axisNorm 0 = 0 := map_zero inclNorm
  have hloc : F =ᶠ[𝓝 y] (inclAxis : Axis2 → Plane) ∘ W := by
    filter_upwards [hz] with z hz'
    change F z = axisBase (planeFirst (F z))
    have hnormal : planeLast (F z) = 0 := hz'
    have hsplit := lastFirst_sum (F z)
    rw [hnormal, hzero, add_zero] at hsplit
    exact hsplit.symm
  have hInclDiff (u : TangentSpace I₂ (W y)) :
      mfderiv I₂ I₄ inclAxis (W y) u = axisBase u := by
    have h := DFunLike.congr_fun
      (mfderiv_eq_fderiv (f := (inclAxis : Axis2 → Plane)) (x := W y)) u
    change mfderiv I₂ I₄ inclAxis (W y) u =
      fderiv ℝ (inclAxis : Axis2 → Plane) (W y) u at h
    have hfderiv : fderiv ℝ (inclAxis : Axis2 → Plane) (W y) = inclAxis :=
      inclAxis.hasFDerivAt.fderiv
    rw [hfderiv] at h
    exact h
  have hread (v : TangentSpace I₂ y) :
      mfderiv I₄ I₄ e.symm (f y) (mfderiv I₂ I₄ f y v) =
        axisBase (mfderiv I₂ I₂ W y v) := by
    have hchainF := DFunLike.congr_fun
      (mfderiv_comp y (he.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))) v
    have hchainW := DFunLike.congr_fun
      (mfderiv_comp y (hIncl.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))) v
    have hd := DFunLike.congr_fun (hloc.mfderiv_eq (I := I₂) (I' := I₄)) v
    change mfderiv I₂ I₄ F y v =
      mfderiv I₂ I₄ ((inclAxis : Axis2 → Plane) ∘ W) y v at hd
    exact hchainF.symm.trans (hd.trans (hchainW.trans (hInclDiff _)))
  have hiW : Function.Injective (mfderiv I₂ I₂ W y) := by
    intro u v huv
    apply hi
    apply (coarse_deriv_bijective e (f y) hp).injective
    exact (hread u).trans ((congrArg axisBase huv).trans (hread v).symm)
  let D : Axis2 →ₗ[ℝ] Axis2 := (mfderiv I₂ I₂ W y).toLinearMap
  have hsW : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := D)).mp hiW
  exact ⟨hW, ⟨hiW, hsW⟩, hread⟩

#print axioms restricted_axis

end Knot036.Chart

end
