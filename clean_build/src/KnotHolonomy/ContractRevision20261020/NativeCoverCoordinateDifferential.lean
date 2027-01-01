import KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
import KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Exact fixed-chart coordinates of the literal original cover. The
scalar gradient in the Euclidean Cartan calculation is now identified
with the original coverTangent, in one common native coordinate chart. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeCoverCoordinateDifferential
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeOrbifoldBaseDifferential NativeGlobalChartFields NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
  (C : OrbifoldChart E ν omega)

def coverCoordinates (a : ASDGeometry.Complement G) : Model 4 → Model 4 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (extChartAt (𝓡 4) a) ∘ coverBaseExtension E C a

theorem coverCoordinates_contDiffAt (a : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) ν C.chart)
    (hz : by
      letI := G.ambientCharts; letI := G.ambientManifold
      exact coverPoint ν C.chart z ∈ (extChartAt (𝓡 4) a).source) :
    ContDiffAt ℝ ∞ (coverCoordinates E C a) z.val := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hchart : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (extChartAt (𝓡 4) a)
      (coverBaseExtension E C a z.val) := by
    rw [coverBaseExtension_apply E C a z]
    exact contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hz)
  exact (hchart.comp z.val (coverBaseExtension_contMDiffAt E C a z)).contDiffAt

/-- The same scalar derivative appearing in the finite-coordinate Cartan
formula is the literal push-forward of the original coverTangent. -/
theorem coverCoordinates_fderiv_apply (a : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) ν C.chart)
    (hz : by
      letI := G.ambientCharts; letI := G.ambientManifold
      exact coverPoint ν C.chart z ∈ (extChartAt (𝓡 4) a).source) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    fderiv ℝ (coverCoordinates E C a) z.val v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (extChartAt (𝓡 4) a (coverPoint ν C.chart z)))
        (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) a)
          (coverPoint ν C.chart z) (coverTangent ν C.chart z v)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hchart : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) a)
      (coverPoint ν C.chart z) := by
    exact (contMDiffAt_extChartAt' (n := ∞)
      (by simpa only [extChartAt_source] using hz)).mdifferentiableAt
      (by simp)
  have hbase := (coverBaseExtension_contMDiffAt E C a z).mdifferentiableAt (by simp)
  have hv := mvfderiv_comp_apply_of_eq z.val hchart hbase
    (coverBaseExtension_apply E C a z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  change mvfderiv 𝓘(ℝ,Model 4) (coverCoordinates E C a) z.val
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) = _ at hv
  rw [mvfderiv_eq_fderiv] at hv
  change fderiv ℝ (coverCoordinates E C a) z.val v =
    mvfderiv (𝓡 4) (extChartAt (𝓡 4) a) (coverPoint ν C.chart z)
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (coverBaseExtension E C a) z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) at hv
  rw [coverBaseExtension_mfderiv_apply E C a z v] at hv
  simpa only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hv

theorem coverTangent_eq_coordinate_sum (a : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) ν C.chart)
    (hz : by
      letI := G.ambientCharts; letI := G.ambientManifold
      exact coverPoint ν C.chart z ∈ (extChartAt (𝓡 4) a).source) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    coverTangent ν C.chart z v = ∑ i : Fin 4,
      (fderiv ℝ (coverCoordinates E C a) z.val v) i •
        nativeFixedChartField a i (coverPoint ν C.chart z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [coverCoordinates_fderiv_apply E C a z hz v]
  exact tangent_eq_sum_fixedChartFields a (coverPoint ν C.chart z) hz (coverTangent ν C.chart z v)

#print axioms coverCoordinates_fderiv_apply
#print axioms coverTangent_eq_coordinate_sum

end KnotHolonomy.ContractRevision20261020.NativeCoverCoordinateDifferential
