import KnotHolonomy.ContractRevision20261020.PositiveWeightActualTime
import KnotHolonomy.ProofPlan.W03_06.Contract

/-! The actual entire positive-time surface ends in the physical monopole
integral are smooth. Their coordinate and side conventions are unchanged.
No assertion of integrability of the infinite tails is made by smoothness. -/
noncomputable section
open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeSurfaceEndRegularity
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply

variable {K : Representative} {d : ImmersedDisk K}

/-- The open parameter half-plane used by the original full-end integral. -/
def positiveSurfaceParameter : TopologicalSpace.Opens (Model 2) :=
  ⟨{z | 0 < z 1}, isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous⟩

def originalEndCoordinates (z : positiveSurfaceParameter) : Circle × Completion.PositiveTime :=
  (Circle.exp (z.val 0), ⟨z.val 1, z.property⟩)

theorem originalEndCoordinates_contMDiff :
    ContMDiff 𝓘(ℝ, Model 2) Completion.surfaceEndModel ∞ originalEndCoordinates := by
  have hzero : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun z : positiveSurfaceParameter => z.val 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.comp
      (contMDiff_subtype_val (I := 𝓘(ℝ, Model 2)) (U := positiveSurfaceParameter))
  have hone : ContMDiff 𝓘(ℝ, Model 2) 𝓘(ℝ, ℝ) ∞
      (fun z : positiveSurfaceParameter => (⟨z.val 1, z.property⟩ : Completion.PositiveTime)) := by
    apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff.comp
      (contMDiff_subtype_val (I := 𝓘(ℝ, Model 2)) (U := positiveSurfaceParameter))
  exact (contMDiff_circleExp.comp hzero).prodMk hone

theorem surfaceEndParam_eq_originalEnd (side : Bool) (z : positiveSurfaceParameter) :
    surfaceEndParam d side z.val = actualOpenSurfaceEnd d side (originalEndCoordinates z) := by
  have hz : max (z.val 1) 0 = z.val 1 := max_eq_left (le_of_lt z.property)
  cases side <;>
    simp only [surfaceEndParam, Bool.false_eq_true, if_false, if_true,
      actualOpenSurfaceEnd, originalEndCoordinates, Completion.outerOpenSurfaceEnd,
      Completion.innerOpenSurfaceEnd, Completion.positiveTimeToEndTime, hz]

variable (G : Completion.Geometry d)

/-- Every point with t>0 on both literal original ends has the required
smooth parametrization, including all infinite tails. -/
theorem surfaceEndParam_contMDiffOn (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ (surfaceEndParam d side) {z | 0 < z 1} := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have h : ContMDiff 𝓘(ℝ, Model 2) (𝓡 2) ∞
      (fun z : positiveSurfaceParameter => surfaceEndParam d side z.val) := by
    have hc := (actualOpenSurfaceEnd_contMDiff G side).comp originalEndCoordinates_contMDiff
    exact hc.congr (fun z => surfaceEndParam_eq_originalEnd side z)
  intro z hz
  have hlocal := h.contMDiffAt (x := (⟨z, hz⟩ : positiveSurfaceParameter))
  exact (contMDiffAt_subtype_iff.mp hlocal).contMDiffWithinAt

/-- The actual surface coordinates used in AxisCurvatureRelation are smooth
because both the given surface embedding and adapted chart inverse are smooth. -/
theorem surfaceChartCoordinates_contMDiffAt (C : ASDGeometry.AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 4) ∞
      (fun q : Completion.Surface d => C.chart.symm (Completion.surfaceMap d q)) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hp)).comp p
    (G.surfaceEmbedding.contMDiff.contMDiffAt)

#print axioms surfaceEndParam_contMDiffOn
#print axioms surfaceChartCoordinates_contMDiffAt

end KnotHolonomy.ContractRevision20261020.NativeSurfaceEndRegularity
