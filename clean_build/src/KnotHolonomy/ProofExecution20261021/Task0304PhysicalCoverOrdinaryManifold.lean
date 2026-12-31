import KnotHolonomy.ProofExecution20261021.Task0304EuclideanImmersionLocalLeftInverse
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
A cover by actual physical immersion parametrizations gives a smooth ordinary
atlas on the same topological space. No surface, orientation, boundary, or
bounding-manifold structure is asserted here.
-/
noncomputable section
set_option autoImplicit false
universe u
open Set Function Filter Manifold IsManifold
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalCoverOrdinaryManifold

open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open KnotHolonomy.Unknotting.SphereChart (E4)

private theorem physical_transition_contDiffAt
    {Sigma : Type u} [TopologicalSpace Sigma]
    (i : Sigma → E4) (c d : OpenPartialHomeomorph Sigma Plane)
    (hc : ∀ q ∈ c.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (c.symm z)) q ∧
        Injective (fderiv ℝ (fun z : Plane => i (c.symm z)) q))
    (hd : ∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (d.symm z)) q ∧
        Injective (fderiv ℝ (fun z : Plane => i (d.symm z)) q))
    {p : Plane} (hp : p ∈ (c.symm.trans d).source) :
    ContDiffAt ℝ ∞ (c.symm.trans d) p := by
  have hp' : p ∈ c.target ∧ c.symm p ∈ d.source := hp
  have hq : (c.symm.trans d) p ∈ d.target := d.map_source hp'.2
  obtain ⟨L, hL, hLid⟩ :=
    Task0304EuclideanImmersionLocalLeftInverse.plane_e4_local_ambient_left_inverse_germ
      (fun z : Plane => i (d.symm z)) ((c.symm.trans d) p)
      (hd _ hq).1 (hd _ hq).2
  have hbase : i (d.symm ((c.symm.trans d) p)) = i (c.symm p) := by
    change i (d.symm (d (c.symm p))) = i (c.symm p)
    exact congrArg i (d.left_inv hp'.2)
  have hLbase : ContDiffAt ℝ ∞ L (i (c.symm p)) := by
    rw [← hbase]
    exact hL
  have hT : Tendsto (c.symm.trans d) (𝓝 p) (𝓝 ((c.symm.trans d) p)) :=
    (c.symm.trans d).continuousAt hp
  have hpull : ∀ᶠ z in 𝓝 p,
      L (i (d.symm ((c.symm.trans d) z))) = (c.symm.trans d) z :=
    hT.eventually hLid
  have hsource : ∀ᶠ z in 𝓝 p, z ∈ (c.symm.trans d).source :=
    (c.symm.trans d).open_source.mem_nhds hp
  have heq : (fun z : Plane => (c.symm.trans d) z) =ᶠ[𝓝 p]
      (fun z : Plane => L (i (c.symm z))) := by
    filter_upwards [hpull, hsource] with z hz hzs
    have hzd : c.symm z ∈ d.source := hzs.2
    have heval : i (d.symm ((c.symm.trans d) z)) = i (c.symm z) := by
      change i (d.symm (d (c.symm z))) = i (c.symm z)
      exact congrArg i (d.left_inv hzd)
    exact hz.symm.trans (congrArg L heval)
  have hcomp : ContDiffAt ℝ ∞ (fun z : Plane => L (i (c.symm z))) p :=
    hLbase.comp p (hc p hp'.1).1
  exact hcomp.congr_of_eventuallyEq heq

/-- The same topology and actual physical chart maps carry an ordinary smooth
manifold structure. The embedding input is retained, though overlap inverse
identities already suffice for compatibility of the charts. -/
theorem physical_cover_ordinary_manifold
    {Sigma : Type u} [TopologicalSpace Sigma]
    (i : Sigma → E4) (_hi : _root_.Topology.IsEmbedding i)
    (hcover : ∀ s : Sigma, ∃ chi : OpenPartialHomeomorph Sigma Plane,
      s ∈ chi.source ∧ ∀ q ∈ chi.target,
        ContDiffAt ℝ ∞ (fun z : Plane => i (chi.symm z)) q ∧
          Injective (fderiv ℝ (fun z : Plane => i (chi.symm z)) q)) :
    ∃ cSigma : ChartedSpace Plane Sigma,
      letI : ChartedSpace Plane Sigma := cSigma
      IsManifold (𝓡 2) ∞ Sigma ∧
        ∀ chi ∈ atlas Plane Sigma, ∀ q ∈ chi.target,
          ContDiffAt ℝ ∞ (fun z : Plane => i (chi.symm z)) q ∧
            Injective (fderiv ℝ (fun z : Plane => i (chi.symm z)) q) := by
  classical
  let chosen : Sigma → OpenPartialHomeomorph Sigma Plane :=
    fun s => Classical.choose (hcover s)
  have hchosen (s : Sigma) : s ∈ (chosen s).source ∧
      ∀ q ∈ (chosen s).target,
        ContDiffAt ℝ ∞ (fun z : Plane => i ((chosen s).symm z)) q ∧
          Injective (fderiv ℝ (fun z : Plane => i ((chosen s).symm z)) q) :=
    Classical.choose_spec (hcover s)
  let cSigma : ChartedSpace Plane Sigma :=
    { atlas := {chi | ∀ q ∈ chi.target,
        ContDiffAt ℝ ∞ (fun z : Plane => i (chi.symm z)) q ∧
          Injective (fderiv ℝ (fun z : Plane => i (chi.symm z)) q)}
      chartAt := chosen
      mem_chart_source := fun s => (hchosen s).1
      chart_mem_atlas := fun s => (hchosen s).2 }
  refine ⟨cSigma, ?_⟩
  letI : ChartedSpace Plane Sigma := cSigma
  constructor
  · apply isManifold_of_contDiffOn (𝓡 2) ∞ Sigma
    intro c d hc hd
    change (∀ q ∈ c.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (c.symm z)) q ∧
        Injective (fderiv ℝ (fun z : Plane => i (c.symm z)) q)) at hc
    change (∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (d.symm z)) q ∧
        Injective (fderiv ℝ (fun z : Plane => i (d.symm z)) q)) at hd
    have hcd : ContDiffOn ℝ ∞ (c.symm.trans d) (c.symm.trans d).source := by
      intro p hp
      exact (physical_transition_contDiffAt i c d hc hd hp).contDiffWithinAt
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id_eq,
      Set.range_id, Set.inter_univ, id_eq] using hcd
  · intro chi hchi q hq
    exact hchi q hq

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalCoverOrdinaryManifold
