import Source867SameNativeLegV2
import Unit866Definition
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
variable (e : Coord 4 ≃L[ℝ] Model 4)
local notation "T₈" => fun q => tensorMatrix (originalTensor x d S p e q)

theorem source867_exact_push_unit (O : Set (Coord 4)) {a b : Coord 4} {l : ℝ}
    (h : Unit866Length T₈ O a b l) :
    ambientPathLength 𝓘(ℝ,Model 4) g₈ (e '' O) (e a) (e b) l := by
  induction h with
  | seg X reg ins => exact source867_native_leg_cost x d S p e O X reg ins
  | join _ _ ih jh => exact .join ih jh

theorem source867_exact_pull_unit (O : Set (Coord 4)) {a b : Model 4} {l : ℝ}
    (h : ambientPathLength 𝓘(ℝ,Model 4) g₈ (e '' O) a b l) :
    Unit866Length T₈ O (e.symm a) (e.symm b) l := by
  induction h with
  | leg Y sm ins =>
    let X := fun t => e.symm (Y t)
    have reg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 X t :=
      e.symm.contDiff.contDiffAt.comp t (contMDiffAt_iff_contDiffAt.mp (sm t ht))
    have inp : MapsTo X (Icc (0:ℝ) 1) O := by
      intro t ht
      obtain ⟨z,hz,eq⟩ := ins ht
      simpa [X,← eq] using hz
    have xy : (fun s => e (X s)) = Y := by
      funext t
      exact e.apply_symm_apply (Y t)
    have eq : pathLength T₈ X 0 1 =
        ∫ t in (0:ℝ)..1,ambientSpeed 𝓘(ℝ,Model 4) g₈ Y t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have h := source867_native_curve_speed x d S p e X t
        ((reg t (by simpa [uIcc_of_le zero_le_one] using ht)).differentiableAt (by simp))
      rw [xy] at h
      exact h.symm
    exact eq ▸ Unit866Length.seg X reg inp
  | join _ _ ih jh => exact .join ih jh

theorem source867_all_unit_competitors (O : Set (Coord 4)) (a b : Coord 4) (l : ℝ) :
    Unit866Length T₈ O a b l ↔ ambientPathLength 𝓘(ℝ,Model 4) g₈ (e '' O) (e a) (e b) l :=
  ⟨source867_exact_push_unit x d S p e O, fun h => by simpa using source867_exact_pull_unit x d S p e O h⟩
#print axioms source867_all_unit_competitors
end KnotHolonomy.ContractRevision20261117.SourceForward0306
