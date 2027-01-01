import KnotHolonomy.ContractRevision20261020.NativeOriginalLocalL4
import KnotHolonomy.ContractRevision20261020.NativeCompactChartIntegrability
import Mathlib.Topology.Sequences

/-! Every ORIGINAL configuration has an original orbifold-core sequence.
The same canonical physical representative belongs to L4 on every compact
subset of the actual complement. No new representative is selected. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalLocalL4
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeOriginalSolutionCurvature NativeOriginalCanonicalJetConvergence NativeMetricVolume

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ)

local instance nativeOriginalCompactL4Measurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

theorem originalConfiguration_core_sequence
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m) :
    ∃ a : ℕ → ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m,
      Tendsto (fun N => ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 1 (m-1) (a N))
        atTop (𝓝 u.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hu : u.val ∈ closure (range (ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 1 (m-1))) :=
    u.property
  obtain ⟨s,hs,hconv⟩ := mem_closure_iff_seq_limit.mp hu
  choose a ha using hs
  exact ⟨a,hconv.congr (fun N => (ha N).symm)⟩

variable (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)

include hμ hm in
theorem originalPhysicalRepresentative_coefficient_L4_compact
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m)
    (Q : Set (ASDGeometry.Complement G)) (hQ : IsCompact Q) :
    MemLp (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) 4 (μ.restrict Q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  obtain ⟨a,hconv⟩ := originalConfiguration_core_sequence E J atlas g μ Aref Dref m u
  have hf : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) μ := by
    rw [originalPhysicalRepresentative_coefficient_eq_zeroJet E J atlas g μ Aref Dref m u]
    exact (Lp.memLp (u.val 0)).aestronglyMeasurable
  apply actual_memLp_compact_of_compact_nativeChart_restrict G μ ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E) 4 (by norm_num) (by norm_num) _ hf ?_ Q hQ
  intro q C hC hCU
  exact (originalCore_zero_L4_restricted_tendsto E J atlas g μ Aref Dref m hμ hm
    a u hconv q C hC hCU).2

end KnotHolonomy.ContractRevision20261020.NativeOriginalLocalL4
