import SC221030ActualBodyFaceLimitsV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
theorem actual_local_only_stokes_limit
 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k+1⦌))
 (hs : letI := capFilledChartedSpace x d n hn;
   SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k+1⦌) s)
 (omega : SC01.OmegaF x d n hn k) :
 letI := capFilledChartedSpace x d n hn;
 letI := capFilledIsManifold x d n hn;
 ∃ (alpha : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
   (beta : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin (k+1)]→L[ℝ] ℂ),
 ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex (k+1)) ∧
 ContDiffOn ℝ ∞ beta (IF01.coordinateSimplex (k+1)) ∧
 ActualAffineReadback x d n hn (k+1) k s omega alpha ∧
 ActualAffineReadback x d n hn (k+1) (k+1) s (SC01.nativeD (𝓡∂4) k omega) beta ∧
 (∫ y in IF01.coordinateSimplex (k+1), beta y (Pi.basisFun ℝ (Fin (k+1)))) =
 IF03.boundaryIntegral k alpha := by
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 obtain ⟨alpha,beta,ha,hb,ra,rb,hstokes⟩ := actual_local_only_shrunk_stokes x d n hn k s hs omega
 refine ⟨alpha,beta,ha,hb,ra,rb,?_⟩
 let e : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
 have hepos (j : ℕ) : 0<e j := by dsimp [e]; positivity
 have hele (j : ℕ) : e j ≤ 1 := by
   dsimp [e]
   apply (div_le_one (by positivity : (0:ℝ)<(j:ℝ)+1)).mpr
   have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
   linarith
 have he (j : ℕ) : e j ∈ Icc (0:ℝ) 1 := ⟨le_of_lt (hepos j),hele j⟩
 have he0 : Tendsto e atTop (nhds 0) := by
   exact tendsto_one_div_add_atTop_nhds_zero_nat
 have hbody := actual_body_integral_limit (k+1) (k+1) beta hb (Pi.basisFun ℝ (Fin (k+1))) e he he0
 have hboundary := actual_boundary_integral_limit k alpha ha e he he0
 have heq : (fun j => IF03.boundaryIntegral k (shrunkCoefficient (k+1) k alpha (e j))) =ᶠ[atTop]
   (fun j => ∫ y in IF01.coordinateSimplex (k+1),
    shrunkCoefficient (k+1) (k+1) beta (e j) y (Pi.basisFun ℝ (Fin (k+1)))) :=
   Eventually.of_forall (fun j => (hstokes (e j) (hepos j) (hele j)).symm)
 exact tendsto_nhds_unique hbody (hboundary.congr' heq)
#print axioms actual_local_only_stokes_limit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
