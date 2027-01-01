import P013BoundaryHalfSpace4Extension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Set Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "IL" => modelWithCornersSelf ℝ E₄

/-- The change between any two valid halfspace charts has one smooth ambient
extension near the point. The same neighbourhood also retains membership in
the target chart, so the coordinate equality can be composed directly. -/
theorem halfspace_chartChange_ambient_extension
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold IF ∞ M]
    (p q a : M)
    (haP : a ∈ (extChartAt IF p).source)
    (haQ : a ∈ (extChartAt IF q).source) :
    ∃ (U : Set E₄) (F : E₄ → E₄),
      IsOpen U ∧ extChartAt IF p a ∈ U ∧ ContDiff ℝ ∞ F ∧
      ∀ u : M, u ∈ (extChartAt IF p).source → extChartAt IF p u ∈ U →
        u ∈ (extChartAt IF q).source ∧ F (extChartAt IF p u) = extChartAt IF q u := by
  let cP := chartAt (EuclideanHalfSpace 4) p
  let cQ := chartAt (EuclideanHalfSpace 4) q
  let T := cP.symm.trans cQ
  have haP' : a ∈ cP.source := by simpa only [extChartAt_source] using haP
  have haQ' : a ∈ cQ.source := by simpa only [extChartAt_source] using haQ
  have hT : ContMDiffOn IF IF ∞ T T.source :=
    contMDiffOn_of_mem_contDiffGroupoid
      (IsManifold.compatible_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas q))
  let f : EuclideanHalfSpace 4 → E₄ := (IF) ∘ T
  have hf : ContMDiffOn IF IL ∞ f T.source :=
    ((IF).contMDiff (n := ∞)).comp_contMDiffOn hT
  obtain ⟨V,hV,hVD,hfV⟩ := halfspace_smooth_ambient_domain T.open_source hf
  have haT : cP a ∈ T.source := by
    change cP a ∈ cP.target ∧ cP.symm (cP a) ∈ cQ.source
    exact ⟨cP.map_source haP',by rwa [cP.left_inv haP']⟩
  have haV : extChartAt IF p a ∈ V := by
    change cP a ∈ (IF) ⁻¹' V
    rwa [hVD]
  have haH : extChartAt IF p a ∈ P013HalfSpace4.H :=
    ⟨cP a,rfl⟩
  obtain ⟨U,F,hU,haU,hUV,hF,hread⟩ :=
    P013HalfSpace4.exists_local_smooth_extension_on_halfSpace
      (f ∘ (IF).symm) V hV (extChartAt IF p a) ⟨haV,haH⟩ hfV
  refine ⟨U,F,hU,haU,hF,?_⟩
  intro u huP huU
  have huP' : u ∈ cP.source := by simpa only [extChartAt_source] using huP
  have huT : cP u ∈ T.source := by
    rw [← hVD]
    exact hUV huU
  have huQ : u ∈ cQ.source := by
    have h := huT.2
    change cP.symm (cP u) ∈ cQ.source at h
    rwa [cP.left_inv huP'] at h
  refine ⟨by simpa only [extChartAt_source] using huQ,?_⟩
  calc
    F (extChartAt IF p u) = (f ∘ (IF).symm) (extChartAt IF p u) :=
      hread ⟨huU,⟨cP u,rfl⟩⟩
    _ = extChartAt IF q u := by
      change (IF) (T ((IF).symm ((IF) (cP u)))) = (IF) (cQ u)
      rw [(IF).left_inv]
      change (IF) (cQ (cP.symm (cP u))) = (IF) (cQ u)
      rw [cP.left_inv huP']

#print axioms halfspace_chartChange_ambient_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
