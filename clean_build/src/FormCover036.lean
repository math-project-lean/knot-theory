import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01AlternatingPullbackSmooth
import FormFace036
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


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]

def mainPatch (p : M) : Patch M where
  toPartialEquiv := (chartAt Plane p).toPartialEquiv
  open_source := (chartAt Plane p).open_source
  open_target := (chartAt Plane p).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

theorem standard_coord (p : M) (a : NRaw M k) :
    coord (mainPatch p) a = nativeCoordinate (eu) k a p := (face_chartAt a p).symm

theorem coord_moving (c : Patch M) (f : Plane → M) (a : NRaw M k)
    (U : Set Plane) (hu : IsOpen U) (hf : ContMDiffOn (eu) (eu) ∞ f U)
    (h : ContDiffOn ℝ ∞ (coord c a) c.target) :
    ContDiffOn ℝ ∞ (face f a) (U ∩ f ⁻¹' c.source) := by
  let V := U ∩ f ⁻¹' c.source
  have hv : IsOpen V := hf.continuousOn.isOpen_inter_preimage hu c.open_source
  let g : Plane → Plane := c ∘ f
  have hg : ContDiffOn ℝ ∞ g V :=
    (c.contMDiffOn.comp (hf.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hm : MapsTo g V c.target := fun _ hz => c.toPartialEquiv.map_source hz.2
  apply (contDiffOn_alternatingPullback (h.comp hg hm)
    (hg.fderiv_of_isOpen hv (by simp))).congr
  exact fun z hz => coord_pull c f a z (hf.contMDiffAt (hu.mem_nhds hz.1)) hz.2

theorem form_moving {ι : Type*} (C : ι → Patch M) (hc : ∀ p, ∃ i, p ∈ (C i).source)
    (a : NRaw M k) (h : ∀ i, ContDiffOn ℝ ∞ (coord (C i) a) (C i).target)
    (f : Plane → M) (U : Set Plane) (hu : IsOpen U) (hf : ContMDiffOn (eu) (eu) ∞ f U) :
    ContDiffOn ℝ ∞ (face f a) U := by
  intro z hz
  obtain ⟨i,hi⟩ := hc (f z)
  have hv := hf.continuousOn.isOpen_inter_preimage hu (C i).open_source
  exact ((coord_moving (C i) f a U hu hf (h i)).contDiffAt
    (hv.mem_nhds ⟨hz,hi⟩)).contDiffWithinAt

theorem form_of_cover {ι : Type*} (C : ι → Patch M) (hc : ∀ p, ∃ i, p ∈ (C i).source)
    (a : NRaw M k) (h : ∀ i, ContDiffOn ℝ ∞ (coord (C i) a) (C i).target) :
    a ∈ NativeSmooth (M := M) (eu) k := by
  intro p
  rw [← standard_coord]
  exact (form_moving C hc a h (mainPatch p).symm (mainPatch p).target
    (mainPatch p).open_target (mainPatch p).symm.contMDiffOn).mono (fun z hz => hz.2)

theorem smooth_main (a : NForm M k) (p : M) :
    ContDiffOn ℝ ∞ (coord (mainPatch p) a.val) (mainPatch p).target := by
  rw [standard_coord]
  exact (a.property p).mono (fun z hz => ⟨Set.mem_univ z,hz⟩)

theorem face_smooth (a : NForm M k) (f : Plane → M) (U : Set Plane) (hu : IsOpen U)
    (hf : ContMDiffOn (eu) (eu) ∞ f U) : ContDiffOn ℝ ∞ (face f a.val) U :=
  form_moving mainPatch (fun p => ⟨p,mem_chart_source Plane p⟩) a.val (smooth_main a) f U hu hf

theorem coord_smooth (a : NForm M k) (c : Patch M) :
    ContDiffOn ℝ ∞ (coord c a.val) c.target :=
  face_smooth a c.symm c.target c.open_target c.symm.contMDiffOn

#print axioms mainPatch
#print axioms standard_coord
#print axioms coord_moving
#print axioms form_moving
#print axioms form_of_cover
#print axioms smooth_main
#print axioms face_smooth
#print axioms coord_smooth
end Knot036.Tail
end
