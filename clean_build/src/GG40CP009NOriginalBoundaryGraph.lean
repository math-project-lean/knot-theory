import KnotHolonomy.ContractRevision20261109.SourceCapBoundaryIdentification
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullSphereRestriction

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

open Set Function
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapMetricBoundaryCoverage SourceCapBoundaryIdentification

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OriginalCollar

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (n : ℕ) (hn : 0 < n)

/-- The retained GC01 gluing boundary, on its original cap charted space,
is precisely the projected unit-sphere subset of that same filled cap. -/
theorem gc01ActualBoundary_eq_originalProjectedBoundary :
    GC01.actualBoundary x d n hn = capProjectedBoundary x d n := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  rw [capProjectedBoundary_eq_intrinsic x d n hn]
  ext p
  change p ∈ GC01.actualBoundary x d n hn ↔
    (modelWithCornersEuclideanHalfSpace 4).IsBoundaryPoint p
  -- The archived readback itself proves this from the complement of
  -- capInteriorOpen and the real half-space boundary/interior theorem.
  exact GC01.actualBoundary_model_readback x d n hn p

private theorem originalProjectedSphere_iff_gc01 (p : CapFilledCarrier x d n) :
    (capBranchedProjection x d n p).val ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
    p ∈ GC01.actualBoundary x d n hn := by
  rw [gc01ActualBoundary_eq_originalProjectedBoundary x d n hn]
  change ((capBranchedProjection x d n p).val ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
    ‖(capBranchedProjection x d n p).val‖ = 1
  simp only [Metric.mem_sphere, dist_zero_right]

/-- Topological identification with the *literal* original GG25 pullback.
It is an all-point graph: neither the true point of the filled branched cap
nor its literal sphere projection is changed. -/
def gc01ActualBoundaryOriginalGG25Homeomorph :
    ↥(GC01.actualBoundary x d n hn) ≃ₜ GG25Canonical.originalFullBoundary x d n where
  toFun p := ⟨(p.val,
    ⟨(capBranchedProjection x d n p.val).val,
      (originalProjectedSphere_iff_gc01 x d n hn p.val).2 p.property⟩), rfl⟩
  invFun y := ⟨y.val.1, (originalProjectedSphere_iff_gc01 x d n hn y.val.1).1
    ((show (capBranchedProjection x d n y.val.1).val = y.val.2.val
        from y.property).symm ▸ y.val.2.property)⟩
  left_inv p := Subtype.ext rfl
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact y.property
  continuous_toFun := by
    have hcap : Continuous (fun p : ↥(GC01.actualBoundary x d n hn) => p.val) :=
      continuous_subtype_val
    have hbase : Continuous (fun p : ↥(GC01.actualBoundary x d n hn) =>
        (capBranchedProjection x d n p.val).val) :=
      continuous_subtype_val.comp ((capBranchedProjection_continuous x d n).comp hcap)
    exact (hcap.prodMk (hbase.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

@[simp] theorem gc01ActualBoundaryOriginalGG25Homeomorph_cap
    (p : ↥(GC01.actualBoundary x d n hn)) :
    (gc01ActualBoundaryOriginalGG25Homeomorph x d n hn p).val.1 = p.val :=
  rfl

@[simp] theorem gc01ActualBoundaryOriginalGG25Homeomorph_physical
    (p : ↥(GC01.actualBoundary x d n hn)) :
    (gc01ActualBoundaryOriginalGG25Homeomorph x d n hn p).val.2.val =
      (capBranchedProjection x d n p.val).val :=
  rfl

@[simp] theorem gc01ActualBoundaryOriginalGG25Homeomorph_symm_cap
    (y : GG25Canonical.originalFullBoundary x d n) :
    ((gc01ActualBoundaryOriginalGG25Homeomorph x d n hn).symm y).val = y.val.1 :=
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OriginalCollar
