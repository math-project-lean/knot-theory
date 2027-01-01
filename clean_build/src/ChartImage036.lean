import P053PartialChartImageMeasure
import ChartSubset036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry
open SC01
open Manifold
open scoped Manifold

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ, Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)
variable [MeasurableSpace M] [BorelSpace M]

private theorem chart_image_back (e : Patch M) (A : Set M) (hA : A ⊆ e.source) :
    e.symm '' (e '' A) = A := by
  ext x
  constructor
  · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
    rw [show e.symm (e p) = p from e.toPartialEquiv.left_inv (hA hp)]
    exact hp
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, e.toPartialEquiv.left_inv (hA hx)⟩

/-- The chart density identity turns the coordinate Jacobian formula
into transport of the original measure on a measurable subset. -/
theorem chart_image (μ : Measure M) (h : positive_coords C ρ) (hv : volume_charts C ρ μ)
    (i j : ι) (S : Set M) (hs : MeasurableSet S) (hi : S ⊆ (C i).source)
    (f : M → M) (hf : Continuous f) (hn : InjOn f S)
    (hy : f '' S ⊆ (C j).source) (hs' : MeasurableSet (f '' S))
    (g : M → ℝ) (hg : Continuous g) :
    let F := fun z => C j (f ((C i).symm z))
    (∀ z ∈ C i '' S, DifferentiableAt ℝ F z) →
    (∀ z ∈ C i '' S, ρ i z = |(fderiv ℝ F z).det| * ρ j (F z)) →
      (∫ x in S, g (f x) ∂μ) = ∫ x in f '' S, g x ∂μ := by
  intro F hd hρ
  let a := C i
  let b := C j
  let U := a '' S
  let V := b '' (f '' S)
  let G (z : Plane) := ρ j z * g (b.symm z)
  have hU : MeasurableSet U :=
    P053.PartialChartImageMeasure.measurable_image a.toOpenPartialHomeomorph S hs hi
  have hV : MeasurableSet V :=
    P053.PartialChartImageMeasure.measurable_image b.toOpenPartialHomeomorph (f '' S) hs' hy
  have hUsub : U ⊆ a.target := by
    rintro z ⟨x, hx, rfl⟩
    exact a.toPartialEquiv.map_source (hi hx)
  have hVsub : V ⊆ b.target := by
    rintro z ⟨x, hx, rfl⟩
    exact b.toPartialEquiv.map_source (hy hx)
  have hUback : a.symm '' U = S := chart_image_back a S hi
  have hVback : b.symm '' V = f '' S := chart_image_back b (f '' S) hy
  have hPoint (x : M) (hx : x ∈ S) : F (a x) = b (f x) := by
    change b (f (a.symm (a x))) = b (f x)
    rw [show a.symm (a x) = x from a.toPartialEquiv.left_inv (hi hx)]
  have hImage : F '' U = V := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, (hPoint x hx).symm⟩
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a x, ⟨x, hx, rfl⟩, hPoint x hx⟩
  have hInj : InjOn F U := by
    rintro z ⟨x, hx, rfl⟩ y ⟨p, hp, rfl⟩ heq
    have heq' : b (f x) = b (f p) :=
      (hPoint x hx).symm.trans (heq.trans (hPoint p hp))
    have hfx : f x = f p := b.toPartialEquiv.injOn
      (hy ⟨x, hx, rfl⟩) (hy ⟨p, hp, rfl⟩) heq'
    exact congrArg (fun q : M => a q) (hn hx hp hfx)
  have hInv (z : Plane) (hz : z ∈ U) : b.symm (F z) = f (a.symm z) := by
    rcases hz with ⟨x, hx, rfl⟩
    change b.symm (b (f (a.symm (a x)))) = f (a.symm (a x))
    rw [show a.symm (a x) = x from a.toPartialEquiv.left_inv (hi hx)]
    exact b.toPartialEquiv.left_inv (hy ⟨x, hx, rfl⟩)
  have hC₁ := chart_subset C ρ μ hv i (h.2.1 i) (h.2.2.1 i)
    U hU hUsub (g ∘ f) (hg.comp hf)
  rw [hUback] at hC₁
  have hC₂ := chart_subset C ρ μ hv j (h.2.1 j) (h.2.2.1 j) V hV hVsub g hg
  rw [hVback] at hC₂
  have hDeriv (z : Plane) (hz : z ∈ U) : HasFDerivWithinAt F (fderiv ℝ F z) U z :=
    (hd z hz).hasFDerivAt.hasFDerivWithinAt
  have hJac : (∫ z in F '' U, G z) = ∫ z in U, |(fderiv ℝ F z).det| • G (F z) :=
    integral_image_eq_integral_abs_det_fderiv_smul volume hU hDeriv hInj G
  calc
    _ = ∫ z in U, ρ i z * g (f (a.symm z)) := hC₁
    _ = ∫ z in U, |(fderiv ℝ F z).det| • G (F z) := by
      apply setIntegral_congr_fun hU
      intro z hz
      change ρ i z * g (f (a.symm z)) =
        |(fderiv ℝ F z).det| * (ρ j (F z) * g (b.symm (F z)))
      rw [hρ z hz, hInv z hz, mul_assoc]
    _ = ∫ z in V, G z := by rw [← hImage]; exact hJac.symm
    _ = _ := hC₂.symm

#print axioms chart_image

end Knot036.Tail
