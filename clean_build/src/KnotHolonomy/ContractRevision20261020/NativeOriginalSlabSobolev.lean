import KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
import KnotHolonomy.ContractRevision20261020.NativeGlobalSobolevNormBound
import KnotHolonomy.ContractRevision20261020.NativeOriginalGlobalL4Admission

/-! The original attached-time slabs supply all covering and multiplicity
data. A single uniform geometric slab inequality therefore gives a uniform
original-core estimate and, by the original two-jet closure, global L4 for
the SAME original physical representative. The geometric slab inequality
is kept explicit here and must be supplied by the actual metric geometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261020.NativeOriginalSlabSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeTimeSlabCover NativeGlobalSobolevNormBound
open NativeOriginalSolutionCurvature NativeOriginalCanonicalJetConvergence
open NativeOriginalGlobalL4Admission NativeFirstJetCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance nativeOriginalSlabMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

theorem nativeActualL4_norm_bound_of_slab_energy
    {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (μ : ASDGeometry.VolumeMeasure G)
    (a : ASDGeometry.Complement G → A) (da : ASDGeometry.Complement G → B)
    (ha : AEStronglyMeasurable a μ) (hda : AEStronglyMeasurable da μ)
    (C : ℝ≥0∞)
    (hlocal : ∀ n, (∫⁻ x in actualTimeSlab G n, ‖a x‖ₑ^4 ∂μ) ≤
      C * (∫⁻ x in actualExpandedTimeSlab G n, ‖a x‖ₑ^2 + ‖da x‖ₑ^2 ∂μ)^2) :
    eLpNorm a 4 μ ≤ (1+C+4) * (eLpNorm a 2 μ + eLpNorm da 2 μ) := by
  exact nativeL4_norm_bound_of_countable_local_energy μ a da ha hda
    (actualTimeSlab G) (actualExpandedTimeSlab G)
    (actualTimeSlab_measurable G) (actualExpandedTimeSlab_measurable G)
    (actualTimeSlab_cover G) C 4
    (Filter.Eventually.of_forall (actualExpandedTimeSlab_overlap_le_four G)) hlocal

variable {G}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)

include hμ hm in
theorem originalPhysicalRepresentative_global_L4_of_actual_slab_estimate
    (C : ℝ≥0∞) (hC : C < ⊤) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    (∀ (a : ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m) (n : ℕ),
      (∫⁻ x in actualTimeSlab G n,
        ‖ASDDomains.nativeTensorCoefficient E J g a.val.val x‖ₑ^4 ∂μ) ≤
      C * (∫⁻ x in actualExpandedTimeSlab G n,
        ‖ASDDomains.nativeTensorCoefficient E J g a.val.val x‖ₑ^2 +
        ‖ASDDomains.nativeTensorCoefficient E J g
          (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
            a.val.val) x‖ₑ^2 ∂μ)^2) →
    ∀ u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m,
      MemLp (ASDDomains.nativeTensorCoefficient E J g
        (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) 4 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hlocal
  apply originalPhysicalRepresentative_global_L4_of_core_estimate
    E J atlas g μ Aref Dref m hμ hm (1+C+4)
      (nativeGlobalSobolevConstant_lt_top C 4 hC (by norm_num))
  intro a
  exact nativeActualL4_norm_bound_of_slab_energy G μ _ _
    (originalCore_zero_coefficient_memLp E J atlas g μ Aref Dref m a).aestronglyMeasurable
    (originalCore_first_coefficient_memLp E J atlas g μ Aref Dref m hm a).aestronglyMeasurable
    C (hlocal a)

end KnotHolonomy.ContractRevision20261020.NativeOriginalSlabSobolev
