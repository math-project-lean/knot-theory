import BoundaryDensityFullBranch

/-! One-sheet physical readback for the same actual three-dimensional boundary. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff
namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas BoundaryActualChartSelection
local notation "E3" => BoundaryI01Atlas.E3
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

theorem fullProjection_oneSheet
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (s : Circle) (z₀ : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (l : OpenPartialHomeomorph E3 S3)
    (he : EqOn l (fullProjection (ASDGeometry.endKnot (K := K) side) n s) l.source)
    (hSource : l.source ⊆ nativeDomain S hS side s)
    (hAway : ∀ x ∈ l.source, (splitModel x).2 ≠ 0)
    (hTarget : l.target ⊆ (regularProjectionPartial (ASDGeometry.endKnot (K := K) side) p).target) :
    Measure.map l
      ((volume.withDensity (fun x => ENNReal.ofReal (fullDensity (ASDGeometry.endKnot (K := K) side) s x))).restrict l.source) =
      (physicalBoundaryMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)).restrict l.target := by
  let K' := ASDGeometry.endKnot (K := K) side
  let c := branchRegular K' p l
  let r := (regularProjectionPartial K' p).toOpenPartialHomeomorph
  let mu := volume.withDensity (fun x => ENNReal.ofReal (fullDensity K' s x))
  let nu := volume.withDensity (fun x => ENNReal.ofReal (regularDensity K' (n : ℝ) p x))
  let P := physicalBoundaryMeasure K' (n : ℝ)
  have hmapc : Measure.map c (mu.restrict l.source) = nu.restrict c.target :=
    fullBranch_coordinates_map S hS side s p l he hSource hAway hTarget
  have hc : AEMeasurable c (mu.restrict l.source) := by
    rw [← branchRegular_source K' p l hTarget]
    exact c.continuousOn.aemeasurable c.open_source.measurableSet
  have hct : c.target ⊆ r.source := by
    rw [branchRegular_target K' p l hTarget]
    rintro y ⟨x,hx,rfl⟩
    exact r.map_target (hTarget hx)
  have hr : AEMeasurable r (Measure.map c (mu.restrict l.source)) := by
    rw [hmapc]
    exact (r.continuousOn.mono hct).aemeasurable c.open_target.measurableSet
  have hmapr : Measure.map r (nu.restrict r.source) = P.restrict r.target :=
    regularProjection_physicalMeasure K' (n : ℝ) z₀ p
  have hsmall := partialMeasure_restrict_image r nu P hmapr l.target
    l.open_target.measurableSet hTarget
  calc
    Measure.map l (mu.restrict l.source) =
        Measure.map r (Measure.map c (mu.restrict l.source)) := by
      rw [AEMeasurable.map_map_of_aemeasurable hr hc]
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem l.open_source.measurableSet] with x hx
      exact (r.right_inv (hTarget (l.map_source hx))).symm
    _ = Measure.map r (nu.restrict c.target) := by rw [hmapc]
    _ = P.restrict l.target := by
      rw [show c.target = r.symm '' l.target from branchRegular_target K' p l hTarget]
      exact hsmall

#print axioms fullProjection_oneSheet
end P038.BoundaryDensity
