import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import Mathlib.MeasureTheory.Function.Jacobian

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
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306

theorem pull_ae {d : ℕ} (U V : Set (NativeE d)) (hu : IsOpen U) (hv : IsOpen V)
    (f g : NativeE d → NativeE d) (hm : MapsTo f U V) (hl : LeftInvOn g f U)
    (W : Set (NativeE d)) (hw : IsOpen W) (hfw : MapsTo f U W)
    (hg : ContDiffOn ℝ ∞ g W) (P : NativeE d → Prop)
    (hp : ∀ᵐ y ∂(volume.restrict V), P y) :
    ∀ᵐ z ∂(volume.restrict U), P (f z) := by
  classical
  let N : Set (NativeE d) := {y | ¬ P y ∧ y ∈ V ∧ y ∈ W}
  have hAvoid : ∀ᵐ y ∂(volume : Measure (NativeE d)), y ∉ N := by
    filter_upwards [(ae_restrict_iff' hv.measurableSet).1 hp] with y hy
    intro hyN
    change (¬ P y) ∧ y ∈ V ∧ y ∈ W at hyN
    exact hyN.1 (hy hyN.2.1)
  have hNull : (volume : Measure (NativeE d)) N = 0 := by
    simpa only [not_not, Set.setOf_mem_eq] using (ae_iff.mp hAvoid)
  have hDiff : DifferentiableOn ℝ g N := by
    intro y hy
    change (¬ P y) ∧ y ∈ V ∧ y ∈ W at hy
    exact ((hg.contDiffAt (hw.mem_nhds hy.2.2)).differentiableAt (by simp)).differentiableWithinAt
  have hImage : (volume : Measure (NativeE d)) (g '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hDiff hNull
  have hOutside : ∀ᵐ z ∂(volume : Measure (NativeE d)), z ∉ g '' N := by
    apply ae_iff.mpr
    simpa only [not_not, Set.setOf_mem_eq] using hImage
  apply (ae_restrict_iff' hu.measurableSet).2
  filter_upwards [hOutside] with z hz
  intro hzU
  by_contra hzP
  have hzN : f z ∈ N := ⟨hzP, hm hzU, hfw hzU⟩
  exact hz ⟨f z, hzN, hl hzU⟩

#print axioms pull_ae

end Knot036.Tail
end