import KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
Smoothness of the SAME literal open-collar quotient and its existing atlas.
The actual overlap and inverse must be smooth on their actual domains.
No Hausdorffness, actual cap geometry, orbifold bundle, or operator domain
is silently inferred from this local smooth gluing result.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261109.SourceSmoothCollarGluing
open SourceOpenCollarGluing

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [Nonempty H] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [IsManifold I ∞ N]
  (e : OpenPartialHomeomorph M N)

def leftChart (c : OpenPartialHomeomorph M H) : OpenPartialHomeomorph (GluedCollar e) H :=
  c.lift_openEmbedding (leftInclusion_isOpenEmbedding e)

def rightChart (d : OpenPartialHomeomorph N H) : OpenPartialHomeomorph (GluedCollar e) H :=
  d.lift_openEmbedding (rightInclusion_isOpenEmbedding e)

theorem right_left_eq_iff (y : N) (x : M) :
    rightInclusion e y = leftInclusion e x ↔ y ∈ e.target ∧ e.symm y = x := by
  constructor
  · intro h
    obtain ⟨hx, hxy⟩ := (left_right_eq_iff e x y).mp h.symm
    exact ⟨hxy ▸ e.map_source hx, hxy ▸ e.left_inv hx⟩
  · rintro ⟨hy, hyx⟩
    apply ((left_right_eq_iff e x y).mpr ?_).symm
    subst x
    exact ⟨e.map_target hy, e.right_inv hy⟩

theorem left_right_overlap (c : OpenPartialHomeomorph M H)
    (d : OpenPartialHomeomorph N H) (z : H)
    (hz : z ∈ ((leftChart e c).symm.trans (rightChart e d)).source) :
    z ∈ c.target ∧ c.symm z ∈ e.source ∧ e (c.symm z) ∈ d.source := by
  obtain ⟨y, hy, heq⟩ := hz.2
  have h := (left_right_eq_iff e (c.symm z) y).mp heq.symm
  exact ⟨hz.1, h.1, h.2 ▸ hy⟩

theorem left_right_transition_value (c : OpenPartialHomeomorph M H)
    (d : OpenPartialHomeomorph N H) (z : H)
    (hz : z ∈ ((leftChart e c).symm.trans (rightChart e d)).source) :
    ((leftChart e c).symm.trans (rightChart e d)) z = d (e (c.symm z)) := by
  have h := left_right_overlap e c d z hz
  change rightChart e d (leftInclusion e (c.symm z)) = _
  rw [(left_right_eq_iff e (c.symm z) (e (c.symm z))).mpr ⟨h.2.1, rfl⟩]
  exact d.lift_openEmbedding_apply (rightInclusion_isOpenEmbedding e)

theorem right_left_overlap (d : OpenPartialHomeomorph N H)
    (c : OpenPartialHomeomorph M H) (z : H)
    (hz : z ∈ ((rightChart e d).symm.trans (leftChart e c)).source) :
    z ∈ d.target ∧ d.symm z ∈ e.target ∧ e.symm (d.symm z) ∈ c.source := by
  obtain ⟨x, hx, heq⟩ := hz.2
  have h := (right_left_eq_iff e (d.symm z) x).mp heq.symm
  exact ⟨hz.1, h.1, h.2 ▸ hx⟩

theorem right_left_transition_value (d : OpenPartialHomeomorph N H)
    (c : OpenPartialHomeomorph M H) (z : H)
    (hz : z ∈ ((rightChart e d).symm.trans (leftChart e c)).source) :
    ((rightChart e d).symm.trans (leftChart e c)) z = c (e.symm (d.symm z)) := by
  have h := right_left_overlap e d c z hz
  change leftChart e c (rightInclusion e (d.symm z)) = _
  rw [(right_left_eq_iff e (d.symm z) (e.symm (d.symm z))).mpr ⟨h.2.1, rfl⟩]
  exact c.lift_openEmbedding_apply (leftInclusion_isOpenEmbedding e)

theorem left_right_transition_smooth
    (he : ContMDiffOn I I ∞ e e.source)
    (c : OpenPartialHomeomorph M H) (hc : c ∈ IsManifold.maximalAtlas I ∞ M)
    (d : OpenPartialHomeomorph N H) (hd : d ∈ IsManifold.maximalAtlas I ∞ N) :
    ContMDiffOn I I ∞ ((leftChart e c).symm.trans (rightChart e d))
      ((leftChart e c).symm.trans (rightChart e d)).source := by
  let D := ((leftChart e c).symm.trans (rightChart e d)).source
  have hcD : D ⊆ c.target := fun z hz => (left_right_overlap e c d z hz).1
  have hce : MapsTo c.symm D e.source := fun z hz => (left_right_overlap e c d z hz).2.1
  have hcd : MapsTo (e ∘ c.symm) D d.source := fun z hz => (left_right_overlap e c d z hz).2.2
  have hs := (contMDiffOn_of_mem_maximalAtlas hd).comp
    (he.comp ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono hcD) hce) hcd
  exact hs.congr (fun z hz => left_right_transition_value e c d z hz)

theorem right_left_transition_smooth
    (he : ContMDiffOn I I ∞ e.symm e.target)
    (d : OpenPartialHomeomorph N H) (hd : d ∈ IsManifold.maximalAtlas I ∞ N)
    (c : OpenPartialHomeomorph M H) (hc : c ∈ IsManifold.maximalAtlas I ∞ M) :
    ContMDiffOn I I ∞ ((rightChart e d).symm.trans (leftChart e c))
      ((rightChart e d).symm.trans (leftChart e c)).source := by
  let D := ((rightChart e d).symm.trans (leftChart e c)).source
  have hdD : D ⊆ d.target := fun z hz => (right_left_overlap e d c z hz).1
  have hde : MapsTo d.symm D e.target := fun z hz => (right_left_overlap e d c z hz).2.1
  have hdc : MapsTo (e.symm ∘ d.symm) D c.source := fun z hz => (right_left_overlap e d c z hz).2.2
  have hs := (contMDiffOn_of_mem_maximalAtlas hc).comp
    (he.comp ((contMDiffOn_symm_of_mem_maximalAtlas hd).mono hdD) hde) hdc
  exact hs.congr (fun z hz => right_left_transition_value e d c z hz)

theorem same_piece_transition_smooth {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] (c d : OpenPartialHomeomorph P H)
    (hc : c ∈ IsManifold.maximalAtlas I ∞ P)
    (hd : d ∈ IsManifold.maximalAtlas I ∞ P) :
    ContMDiffOn I I ∞ (c.symm.trans d) (c.symm.trans d).source :=
  (contMDiffOn_of_mem_maximalAtlas hd).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left) inter_subset_right

theorem pieceChart_transition_smooth
    (he : ContMDiffOn I I ∞ e e.source)
    (hi : ContMDiffOn I I ∞ e.symm e.target) (x y : M ⊕ N) :
    ContMDiffOn I I ∞ ((pieceChart (H := H) e x).symm.trans (pieceChart (H := H) e y))
      ((pieceChart (H := H) e x).symm.trans (pieceChart (H := H) e y)).source := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      simp only [pieceChart, OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact same_piece_transition_smooth I (chartAt H x) (chartAt H y)
        (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas y)
    | inr y =>
      exact left_right_transition_smooth I e he (chartAt H x)
        (IsManifold.chart_mem_maximalAtlas x) (chartAt H y) (IsManifold.chart_mem_maximalAtlas y)
  | inr x =>
    cases y with
    | inl y =>
      exact right_left_transition_smooth I e hi (chartAt H x)
        (IsManifold.chart_mem_maximalAtlas x) (chartAt H y) (IsManifold.chart_mem_maximalAtlas y)
    | inr y =>
      simp only [pieceChart, OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact same_piece_transition_smooth I (chartAt H x) (chartAt H y)
        (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas y)

theorem gluedCollar_isManifold
    (he : ContMDiffOn I I ∞ e e.source)
    (hi : ContMDiffOn I I ∞ e.symm e.target) : IsManifold I ∞ (GluedCollar e) := by
  apply isManifold_of_contDiffOn
  rintro c d ⟨x, rfl⟩ ⟨y, rfl⟩
  have hs := pieceChart_transition_smooth I e he hi x y
  have hI : ContMDiffOn 𝓘(ℝ,E) I ∞ I.symm
      (I.symm ⁻¹' ((pieceChart (H := H) e x).symm.trans (pieceChart (H := H) e y)).source ∩ range I) :=
    I.contMDiffOn_symm.mono (fun _ h => h.2)
  exact (I.contMDiff.comp_contMDiffOn (hs.comp hI (fun _ h => h.1))).contDiffOn

#print axioms gluedCollar_isManifold
end KnotHolonomy.ContractRevision20261109.SourceSmoothCollarGluing
