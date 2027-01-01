import Native895Maps
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
  [TopologicalSpace M] [ChartedSpace H M]

theorem native895_smooth_readback
    (es : Coord 4 ≃L[ℝ] E) (P : OpenPartialHomeomorph (Coord 4) (Coord 4))
    (j : OpenPartialHomeomorph (Coord 4) M)
    (A : Set (Coord 4)) (oA : IsOpen A) (sub : A⊆P.source) (maps : MapsTo P A j.source)
    (pSmooth : ContDiffOn ℝ ∞ P A) (pInverse : ContDiffOn ℝ ∞ P.symm (P '' A))
    (jSmooth : ContMDiffOn 𝓘(ℝ,Coord 4) I ∞ j j.source)
    (jInverse : ContMDiffOn I 𝓘(ℝ,Coord 4) ∞ j.symm j.target) :
    ContMDiffOn 𝓘(ℝ,E) I ∞ (native895Forward es P j) (es '' A) ∧
    ContMDiffOn I 𝓘(ℝ,E) ∞ (native895Inverse es P j) (j '' (P '' A)) := by
  have op : IsOpen (P '' A) := P.isOpen_image_of_subset_source oA sub
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    have ce : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Coord 4) ∞ es.symm (es x) :=
      contMDiffAt_iff_contDiffAt.mpr es.symm.contDiff.contDiffAt
    have cp : ContMDiffAt 𝓘(ℝ,Coord 4) 𝓘(ℝ,Coord 4) ∞ P (es.symm (es x)) := by
      rw [es.symm_apply_apply]
      exact contMDiffAt_iff_contDiffAt.mpr (pSmooth.contDiffAt (oA.mem_nhds hx))
    have cj : ContMDiffAt 𝓘(ℝ,Coord 4) I ∞ j (P (es.symm (es x))) := by
      rw [es.symm_apply_apply]
      exact jSmooth.contMDiffAt (j.open_source.mem_nhds (maps hx))
    exact (cj.comp (es x) (cp.comp (es x) ce)).contMDiffWithinAt
  · rintro _ ⟨v,⟨x,hx,rfl⟩,rfl⟩
    have cj : ContMDiffAt I 𝓘(ℝ,Coord 4) ∞ j.symm (j (P x)) :=
      jInverse.contMDiffAt (j.open_target.mem_nhds (j.map_source (maps hx)))
    have cp : ContMDiffAt 𝓘(ℝ,Coord 4) 𝓘(ℝ,Coord 4) ∞ P.symm (j.symm (j (P x))) := by
      rw [j.left_inv (maps hx)]
      exact contMDiffAt_iff_contDiffAt.mpr
        (pInverse.contDiffAt (op.mem_nhds ⟨x,hx,rfl⟩))
    have ce : ContMDiffAt 𝓘(ℝ,Coord 4) 𝓘(ℝ,E) ∞ es (P.symm (j.symm (j (P x)))) :=
      contMDiffAt_iff_contDiffAt.mpr es.contDiff.contDiffAt
    exact (ce.comp (j (P x)) (cp.comp (j (P x)) cj)).contMDiffWithinAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
