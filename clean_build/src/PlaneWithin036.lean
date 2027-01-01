import SurfaceSplit036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open ASDCharacteristicNumbers
open Manifold
open scoped Manifold

variable {K : Representative} {d : ImmersedDisk K}


def source_iso (d : ImmersedDisk K) (p : PuncturedSource d) : Axis2 ≃L[ℝ] Axis2 :=
  (LinearEquiv.ofBijective ((properSourceInclusionDifferential d p).toLinearMap : Axis2 →ₗ[ℝ] Axis2)
    ⟨properSourceInclusionDifferential_injective d p, properSourceInclusionDifferential_surjective d p⟩).toContinuousLinearEquiv

theorem source_iso_value (p : PuncturedSource d) :
    (source_iso d p).toContinuousLinearMap =
      (properSourceInclusionDifferential d p : Axis2 →L[ℝ] Axis2) := rfl

theorem plane_within (F : PuncturedSource d → Axis2) (f : Axis2 → Axis2)
    (hf : ∀ p : PuncturedSource d, f p.val = F p)
    (p : PuncturedSource d) (D : Axis2 →L[ℝ] Axis2)
    (hD : HasMFDerivAt (𝓡∂ 2) (𝓡 2) F p D) :
    HasFDerivWithinAt f (D.comp (source_iso d p).symm.toContinuousLinearMap)
      (PuncturedSource d) p.val := by
  classical
  let V := PuncturedSource d
  let e := extChartAt (𝓡∂ 2) p
  let T := Set.range ⇑(𝓡∂ 2)
  let g : Axis2 → Axis2 := fun x => if h : x ∈ V then e ⟨x,h⟩ else e p
  have hgp (q : PuncturedSource d) : g q.val = e q := by simp only [g,V,dif_pos q.property]
  have ht : ContinuousWithinAt g V p.val := by
    apply (continuousWithinAt_iff_continuousAt_restrict g p.property).mpr
    have he : V.domRestrict g = ⇑e := funext hgp
    rw [he]
    exact continuousAt_extChartAt p
  have hgT : MapsTo g V T := by
    intro x hx
    rw [hgp ⟨x,hx⟩]
    exact ⟨(chartAt (EuclideanHalfSpace 2) p) ⟨x,hx⟩,rfl⟩
  have htg := ht.tendsto_nhdsWithin hgT
  let b : Axis2 → PuncturedSource d := fun x => if hx : x ∈ V then ⟨x,hx⟩ else p
  have hb (q : PuncturedSource d) : b q.val = q := by simp only [b,V,dif_pos q.property]
  have hbc : ContinuousWithinAt b V p.val := by
    apply (continuousWithinAt_iff_continuousAt_restrict b p.property).mpr
    rw [show V.domRestrict b = id from funext hb]
    exact continuousAt_id
  have hed : ∀ᶠ z in 𝓝[V] p.val, b z ∈ e.source := by
    apply hbc
    rw [hb p]
    exact extChartAt_source_mem_nhds p
  have hev : ∀ᶠ x in 𝓝[V] p.val, (e.symm (g x)).val = x := by
    filter_upwards [self_mem_nhdsWithin,hed] with x hV hx
    have hq : (⟨x,hV⟩ : PuncturedSource d) ∈ e.source := by
      rw [← hb ⟨x,hV⟩]
      exact hx
    rw [hgp ⟨x,hV⟩,e.left_inv hq]
  have hA : HasFDerivWithinAt (fun u => (e.symm u).val)
      (source_iso d p).toContinuousLinearMap T (g p.val) := by
    rw [hgp p]
    have hI := ((puncturedSource_inclusion_smooth d p).mdifferentiableAt (by simp)).hasMFDerivAt
    exact hI.2
  have hg := HasFDerivWithinAt.of_local_left_inverse htg hA p.property hev
  have hB : HasFDerivWithinAt (fun u => F (e.symm u)) D T (g p.val) := by
    rw [hgp p]
    exact hD.2
  have heq : f =ᶠ[𝓝[V] p.val] ((fun u => F (e.symm u)) ∘ g) := by
    filter_upwards [hev] with x hx
    exact (congrArg f hx.symm).trans (hf (e.symm (g x)))
  exact (hB.comp p.val hg hgT).congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin p.property)

#print axioms source_iso
#print axioms source_iso_value
#print axioms plane_within
end Knot036.Chart
end
