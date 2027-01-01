import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The existing original H0 canonical tensor is transported to the SAME
normal cover on a compact set, including the axis up to its original
null set. Every supplied physical representative is retained almost
everywhere. This is only a readout identity; it supplies no new weak
equation or higher regularity premise.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualCanonicalH0CoverPhysical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The only exceptional points are supplied by the original normal
measure transfer. No pointwise equality of arbitrary L2 representatives
on the axis is asserted. -/
theorem actualCanonicalH0_cover_eq_physical_ae
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p : ℕ) (v : OriginalTensorSobolevModule S p 0)
    (T : CovariantTensor S.bundle p)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T) :
    canonicalCoverTensor S hS s p 0 v 0 =ᵐ[volume.restrict P]
      nativeNormalTensorPullback S s T := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have he := actualCanonicalH0_eq_physical_ae S hS p v T hT
  filter_upwards [nativeNormalCover_ae_compact S hS q0 s P hP hPU _ he]
    with z hz
  obtain ⟨hz,heq⟩ := hz
  apply ContinuousMultilinearMap.ext
  intro a
  change nativeNormalTensorPullback S s (actualCanonicalTensor S hS p 0 0 v) z a =
    nativeNormalTensorPullback S s T z a
  rw [nativeNormalTensorPullback_offAxis S s _ ⟨z,hz⟩,
    nativeNormalTensorPullback_offAxis S s _ ⟨z,hz⟩,heq]
  rfl

/-- The bounded original cover readout therefore has the same physical
normal tensor as its representative on the compact set. -/
theorem actualCoverH0Map_eq_physical_ae
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p : ℕ) (v : OriginalTensorSobolevModule S p 0)
    (T : CovariantTensor S.bundle p)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T) :
    (fun z : Model 4 => actualCoverJetMap S hS q0 s P hP hPU p 0 0 v z) =ᵐ[volume.restrict P]
      nativeNormalTensorPullback S s T :=
  (actualCoverJetMap_ae S hS q0 s P hP hPU p 0 0 v).trans
    (actualCanonicalH0_cover_eq_physical_ae S hS q0 s P hP hPU p v T hT)

#print axioms actualCanonicalH0_cover_eq_physical_ae
#print axioms actualCoverH0Map_eq_physical_ae
end KnotHolonomy.ContractRevision20261030.ActualCanonicalH0CoverPhysical
end
