import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

/-- A total map to an actual open subset, retaining the given map at every
point where it lies in that subset. -/
def openLift {X M : Type*} [TopologicalSpace M] (V : TopologicalSpace.Opens M)
    (f : X → M) (b : V) : X → V := by
  classical
  exact fun p => if h : f p ∈ V then ⟨f p, h⟩ else b

theorem openLift_val {X M : Type*} [TopologicalSpace M] (V : TopologicalSpace.Opens M)
    (f : X → M) (b : V) (p : X) (hp : f p ∈ V) :
    (openLift V f b p).val = f p := by
  simp only [openLift, dite_eq_left hp]

theorem openLift_contMDiffWithinAt
    {E H M E' H' X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace X] [ChartedSpace H' X]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (V : TopologicalSpace.Opens M) (f : X → M) (b : V) (s : Set X) (p : X)
    (hm : MapsTo f s V) (hp : p ∈ s) (hf : ContMDiffWithinAt J I ∞ f s p) :
    ContMDiffWithinAt J I ∞ (openLift V f b) s p := by
  apply (ContMDiffWithinAt.subtypeVal_comp_iff V (openLift V f b) s p).mp
  exact hf.congr (fun y hy => openLift_val V f b y (hm hy))
    (openLift_val V f b p (hm hp))

theorem openLift_contMDiffOn
    {E H M E' H' X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace X] [ChartedSpace H' X]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (V : TopologicalSpace.Opens M) (f : X → M) (b : V) (s : Set X)
    (hm : MapsTo f s V) (hf : ContMDiffOn J I ∞ f s) :
    ContMDiffOn J I ∞ (openLift V f b) s := by
  intro p hp
  exact openLift_contMDiffWithinAt I J V f b s p hm hp (hf p hp)

#print axioms openLift_contMDiffWithinAt
#print axioms openLift_contMDiffOn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
