import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Local extension of velocities from smooth embeddings

Actual immersion charts provide a local smooth retraction to the source. The topological
embedding property shrinks the ambient neighborhood so every branch of the embedded source
inside it belongs to this one source chart. Composing a prescribed smooth velocity with this
retraction yields a genuine local ambient extension.
-/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

variable {A E V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ A H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A prescribed smooth velocity on an actual smooth embedding into a normed space has
an ambient smooth extension near every image point. The agreement holds for every source
point whose image lies in that neighborhood, not just for one chosen parameter branch. -/
theorem exists_local_velocity_extension
    (f : TauCeti.SmoothEmbedding I 𝓘(ℝ, E) ∞ M E)
    (u : M → V) (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) (a : M) :
    ∃ U : Set E, IsOpen U ∧ f a ∈ U ∧ ∃ Z : E → V,
      ContDiffOn ℝ ∞ Z U ∧ ∀ x, f x ∈ U → Z (f x) = u x := by
  let h := f.isImmersion.isImmersionAt a
  let d := h.domChart.extend I
  let c := h.codChart
  let r : E → A := fun y ↦ (h.equiv.symm (c y)).1
  have ha : a ∈ d.source := by
    simpa only [d, OpenPartialHomeomorph.extend_source] using h.mem_domChart_source
  have hnormal (x : M) (hx : x ∈ h.domChart.source) :
      c (f x) = h.equiv (d x, 0) := by
    have hx' : x ∈ d.source := by simpa only [d, OpenPartialHomeomorph.extend_source] using hx
    have hw := h.writtenInCharts (d.map_source hx')
    change (h.codChart.extend 𝓘(ℝ, E)) (f (d.symm (d x))) = h.equiv (d x, 0) at hw
    rw [d.left_inv hx'] at hw
    exact hw
  have hr_image (x : M) (hx : x ∈ h.domChart.source) : r (f x) = d x := by
    dsimp only [r]
    rw [hnormal x hx, h.equiv.symm_apply_apply]
  have hc : ContDiffOn ℝ ∞ c c.source :=
    (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contDiffOn
  have hr : ContDiffOn ℝ ∞ r c.source :=
    (h.equiv.symm.contDiff.comp_contDiffOn hc).fst
  have hds : ContMDiffOn 𝓘(ℝ, A) I ∞ d.symm d.target := by
    simpa only [d, OpenPartialHomeomorph.extend_target'] using
      contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
  obtain ⟨W, hW, hWpre⟩ := f.isEmbedding.isInducing.isOpen_iff.mp h.domChart.open_source
  have hfaW : f a ∈ W := by
    have ha' := h.mem_domChart_source
    rwa [← hWpre] at ha'
  have hfaC : f a ∈ c.source := h.mem_codChart_source
  have hrtarget : r ⁻¹' d.target ∈ 𝓝 (f a) := by
    apply (hr.continuousOn.continuousAt (c.open_source.mem_nhds hfaC)).preimage_mem_nhds
    apply h.domChart.isOpen_extend_target.mem_nhds
    rw [hr_image a h.mem_domChart_source]
    exact d.map_source ha
  have hN : c.source ∩ (r ⁻¹' d.target ∩ W) ∈ 𝓝 (f a) :=
    inter_mem (c.open_source.mem_nhds hfaC) (inter_mem hrtarget (hW.mem_nhds hfaW))
  obtain ⟨U, hUN, hU, haU⟩ := mem_nhds_iff.mp hN
  let Z : E → V := u ∘ d.symm ∘ r
  refine ⟨U, hU, haU, Z, ?_, ?_⟩
  · have hud : ContDiffOn ℝ ∞ (u ∘ d.symm) d.target :=
      (hu.comp_contMDiffOn hds).contDiffOn
    exact hud.comp (hr.mono (fun _ hy ↦ (hUN hy).1)) (fun _ hy ↦ (hUN hy).2.1)
  · intro x hxU
    have hx : x ∈ h.domChart.source := by
      rw [← hWpre]
      exact (hUN hxU).2.2
    change u (d.symm (r (f x))) = u x
    rw [hr_image x hx]
    exact congrArg u (h.domChart.extend_left_inv hx)

end KnotHolonomy.Unknotting.DiagramEquivalence

