import AnchorCharts036
import ConeLinear036

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

local notation "I₄" => 𝓘(ℝ, Plane)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]

theorem coarse_transition (n : ℕ) (hn : 0 < n) (π₁ π₂ : Plane → X)
    (e g : PartialDiffeomorph I₄ I₄ Plane X ∞) (φ : Plane → Plane) (P : Axis2 → Axis2)
    (u : Axis2) (h₁ : anchored n π₁ u e) (h₂ : anchored n π₂ (P u) g)
    (hφ : DifferentiableAt ℝ φ (axisBase u)) (hP : DifferentiableAt ℝ P u)
    (he : ∀ᶠ v in 𝓝 (axisBase u), π₂ (φ v) = π₁ v)
    (hp : ∀ᶠ z in 𝓝 u, φ (axisBase z) = axisBase (P z)) :
    let ψ : Plane → Plane := g.symm ∘ e
    ContDiffAt ℝ ∞ ψ (axisBase u) ∧
      (∀ z, coverMap n (planeLast (fderiv ℝ φ (axisBase u) (axisNorm z))) =
        planeLast (fderiv ℝ ψ (axisBase u) (axisNorm (coverMap n z)))) ∧
      (∀ z, fderiv ℝ ψ (axisBase u) (axisBase z) = axisBase (fderiv ℝ P u z)) := by
  let ψ : Plane → Plane := g.symm ∘ e
  have hφ₀ : φ (axisBase u) = axisBase (P u) := hp.self_of_nhds
  have hValue : e (axisBase u) = g (axisBase (P u)) := by
    calc
      _ = π₁ (axisBase u) := (anchor_value h₁).symm
      _ = π₂ (φ (axisBase u)) := he.self_of_nhds.symm
      _ = _ := by rw [hφ₀, anchor_value h₂]
  have hTarget : e (axisBase u) ∈ g.target := by
    rw [hValue]
    exact g.toPartialEquiv.map_source h₂.1
  have hE : ContMDiffAt I₄ I₄ ∞ (e : Plane → X) (axisBase u) :=
    e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds h₁.1)
  have hG : ContMDiffAt I₄ I₄ ∞ (g.symm : X → Plane) (e (axisBase u)) :=
    g.contMDiffOn_invFun.contMDiffAt (g.open_target.mem_nhds hTarget)
  have hψ : ContDiffAt ℝ ∞ ψ (axisBase u) :=
    (hG.comp (axisBase u) hE).contDiffAt
  have hPhiT : Tendsto φ (𝓝 (axisBase u)) (𝓝 (axisBase (P u))) := by
    rw [← hφ₀]
    exact hφ.continuousAt.tendsto
  have hConeT : Tendsto (fun v => coneModel n (φ v)) (𝓝 (axisBase u))
      (𝓝 (axisBase (P u))) := by
    have hAt : ContinuousAt (coneModel n) (axisBase (P u)) := (cone_cont n hn).continuousAt
    have hh := hAt.tendsto.comp hPhiT
    rw [cone_axis] at hh
    exact hh
  have hInSource : ∀ᶠ v in 𝓝 (axisBase u), coneModel n (φ v) ∈ g.source :=
    hConeT.eventually (g.open_source.mem_nhds h₂.1)
  have hLift : ∀ᶠ v in 𝓝 (axisBase u), coneModel n (φ v) = ψ (coneModel n v) := by
    filter_upwards [h₁.2, hPhiT.eventually h₂.2, he, hInSource] with v hv₁ hv₂ hv₃ hv₄
    have hImage : g (coneModel n (φ v)) = e (coneModel n v) :=
      hv₂.symm.trans (hv₃.trans hv₁)
    calc
      _ = g.symm (g (coneModel n (φ v))) := (g.toPartialEquiv.left_inv hv₄).symm
      _ = _ := congrArg (fun q : X => g.symm q) hImage
  exact ⟨hψ, cone_linear n hn φ ψ P u hφ (hψ.differentiableAt (by simp)) hP hLift hp⟩

#print axioms coarse_transition

end Knot036.Chart
end
