import Matrix867CostIdentityV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05OriginalNativeChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04 GC05 GC06 Geometry.GG02 Geometry.Native782
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
local notation "g₈" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
theorem source867_native_curve_speed (e : Coord 4 ≃L[ℝ] Model 4) (X : ℝ → Coord 4)
    (t : ℝ) (reg : DifferentiableAt ℝ X t) :
    ambientSpeed 𝓘(ℝ,Model 4) g₈ (fun s=>e (X s)) t =
    Real.sqrt (GC06.metricSquare (fun q=>tensorMatrix (originalTensor x d S p e q)) (X t) (deriv X t)) := by
  have h : HasDerivAt (fun s => e (X s)) (e (deriv X t)) t :=
    e.hasFDerivAt.comp_hasDerivAt t reg.hasDerivAt
  rw [native782_speed, matrix867_metricSquare_exact, h.deriv]
  rfl
theorem source867_native_leg_cost (e : Coord 4 ≃L[ℝ] Model 4) (O : Set (Coord 4))
    (X : ℝ → Coord 4) (reg : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 X t)
    (withinO : MapsTo X (Icc (0:ℝ) 1) O) :
    ambientPathLength 𝓘(ℝ,Model 4) g₈ (e '' O) (e (X 0)) (e (X 1))
      (pathLength (fun q=>tensorMatrix (originalTensor x d S p e q)) X 0 1) := by
  let Y := fun t => e (X t)
  have sm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) 1 Y t :=
    contMDiffAt_iff_contDiffAt.mpr (e.contDiff.contDiffAt.comp t (reg t ht))
  have inY : MapsTo Y (Icc (0:ℝ) 1) (e '' O) := fun t ht => ⟨X t,withinO ht,rfl⟩
  have leg := ambientPathLength.leg (I:=𝓘(ℝ,Model 4)) (G:=g₈) Y sm inY
  have eq : (∫ t in (0:ℝ)..1,ambientSpeed 𝓘(ℝ,Model 4) g₈ Y t) =
      pathLength (fun q=>tensorMatrix (originalTensor x d S p e q)) X 0 1 := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact source867_native_curve_speed x d S p e X t ((reg t (by simpa [uIcc_of_le zero_le_one] using ht)).differentiableAt (by simp))
  exact eq ▸ leg
#print axioms source867_native_leg_cost
end KnotHolonomy.ContractRevision20261117.SourceForward0306
