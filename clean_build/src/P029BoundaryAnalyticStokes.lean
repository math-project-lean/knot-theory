import P029BoundaryAnalyticCoefficient
import SC221030ActualBodyFaceLimitsV3

/-! Original SC22 coefficient integration specialized to the actual boundary model.
The proof follows the adopted P023 local construction with model 𝓘(ℝ, Fin 3 → ℝ);
its coefficient integral, source orientation, and signed faces remain the original ones. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC22R1 SC22 SC20Actual

section OriginalProof0

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
theorem actual_local_only_shrunk_stokes
 (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M] (k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k+1⦌))
 (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k+1⦌) s)
 (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) :
 ∃ (alpha : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
   (beta : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin (k+1)]→L[ℝ] ℂ),
 ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex (k+1)) ∧
 ContDiffOn ℝ ∞ beta (IF01.coordinateSimplex (k+1)) ∧
 ActualAffineReadback M (k+1) k s omega alpha ∧
 ActualAffineReadback M (k+1) (k+1) s (SC01.nativeD (𝓘(ℝ,Fin 3 → ℝ)) k omega) beta ∧
 ∀ (e : ℝ), 0<e → e≤1 →
 (∫ y in IF01.coordinateSimplex (k+1),
   shrunkCoefficient (k+1) (k+1) beta e y (Pi.basisFun ℝ (Fin (k+1)))) =
 IF03.boundaryIntegral k (shrunkCoefficient (k+1) k alpha e) := by

 obtain ⟨alpha,beta,ha,hb,ra,rb,hD⟩ := actual_glued_pullback_native_D M (k+1) k s hs omega
 refine ⟨alpha,beta,ha,hb,ra,rb,?_⟩
 intro e he he1
 obtain ⟨hO,hK⟩ := affine_inner_shrink_open_neighborhood (k+1) he he1
 apply original_IF03_local_stokes k _ _ _ hO hK (shrunk_coefficient_smooth (k+1) k alpha ha e)
 intro z hz
 exact shrunk_coefficient_D (k+1) k alpha beta ha hD e z (hK hz)
#print axioms actual_local_only_shrunk_stokes

end OriginalProof0


section OriginalProof1

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
theorem actual_local_only_stokes_limit
 (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M] (k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k+1⦌))
 (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k+1⦌) s)
 (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) :
 ∃ (alpha : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
   (beta : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin (k+1)]→L[ℝ] ℂ),
 ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex (k+1)) ∧
 ContDiffOn ℝ ∞ beta (IF01.coordinateSimplex (k+1)) ∧
 ActualAffineReadback M (k+1) k s omega alpha ∧
 ActualAffineReadback M (k+1) (k+1) s (SC01.nativeD (𝓘(ℝ,Fin 3 → ℝ)) k omega) beta ∧
 (∫ y in IF01.coordinateSimplex (k+1), beta y (Pi.basisFun ℝ (Fin (k+1)))) =
 IF03.boundaryIntegral k alpha := by

 obtain ⟨alpha,beta,ha,hb,ra,rb,hstokes⟩ := actual_local_only_shrunk_stokes M k s hs omega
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

end OriginalProof1

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
