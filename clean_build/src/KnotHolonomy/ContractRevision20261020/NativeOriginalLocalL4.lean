import KnotHolonomy.ContractRevision20261020.NativeCoreLocalL4Convergence
import KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalJetConvergence
import KnotHolonomy.ContractRevision20261020.NativeChartRestrictedLp

/-! Local L4 control and convergence in literal restrictions of the ORIGINAL
measure, for the SAME original core sequence and SAME original physical
representative used to construct its actual curvature. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalLocalL4
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricVolume NativeOriginalCanonicalJetConvergence NativeOriginalCoreGraphSequence
open NativeOriginalSolutionCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)

local instance nativeOriginalLocalL4Measurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

include hμ hm in
theorem originalCore_zero_L4_restricted_memLp
    (a : ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      MemLp (ASDDomains.nativeTensorCoefficient E J g a.val.val) 4
        ((μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q C hC hCU
  obtain ⟨L,hL,hbound⟩ := nativeWeightedJet_zero_L4_compact_bound G g μ E J
    ASDDomains.coefficientBasis hμ Dref.val Dref.property.1 q 1 C hC hCU
  have h0 := a.val.property.2 (0 : Fin (m-1+1))
  have h1 := a.val.property.2 (⟨1, by omega⟩ : Fin (m-1+1))
  have hlocal : MemLp (fun z => weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0 ((extChartAt (𝓡 4) q).symm z))
      4 (volume.restrict C) :=
    (hbound a.val.val a.val.property.1 h0 h1).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hL) (ENNReal.add_lt_top.mpr ⟨h0,h1⟩))
  rw [nativeWeightedJet_order_zero E J g Aref Dref a.val.val] at hlocal
  exact actualCompactChart_native_restrict_memLp G g μ hμ q C hC
    (fun z hz => (hCU hz).1) 4 (ASDDomains.nativeTensorCoefficient E J g a.val.val)
    (originalCore_zero_coefficient_memLp E J atlas g μ Aref Dref m a).aestronglyMeasurable hlocal

include hμ hm in
theorem originalCore_zero_L4_restricted_tendsto
    (a : ℕ → ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m)
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m)
    (hconv : Tendsto (fun N => ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 1 (m-1) (a N))
      atTop (𝓝 u.val)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      Tendsto (fun N => eLpNorm
        (ASDDomains.nativeTensorCoefficient E J g (a N).val.val -
          ASDDomains.nativeTensorCoefficient E J g
            (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) 4
        ((μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)))
        atTop (𝓝 0) ∧
      MemLp (ASDDomains.nativeTensorCoefficient E J g
        (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) 4
        ((μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q C hC hCU
  have hloc := nativeCore_zero_L4_compact_tendsto G g μ E J ASDDomains.coefficientBasis hμ
    Dref.val Dref.property.1 1 (m-1) (by omega) (fun N => (a N).val) u.val hconv q C hC hCU
  have heq0 (N : ℕ) := nativeWeightedJet_order_zero E J g Aref Dref (a N).val.val
  have hequ := originalPhysicalRepresentative_coefficient_eq_zeroJet E J atlas g μ Aref Dref m u
  have hma (N : ℕ) :=
    (originalCore_zero_coefficient_memLp E J atlas g μ Aref Dref m (a N)).aestronglyMeasurable
  have hmu : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) μ := by
    rw [hequ]
    exact (Lp.memLp (u.val 0)).aestronglyMeasurable
  constructor
  · apply actualCompactChart_native_restrict_tendsto G g μ hμ q C hC
      (fun z hz => (hCU hz).1) 4
      (fun N => ASDDomains.nativeTensorCoefficient E J g (a N).val.val)
      (ASDDomains.nativeTensorCoefficient E J g
        (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) hma hmu
    simpa only [heq0,hequ,Fin.mk_zero,Fin.val_zero] using hloc.1
  · apply actualCompactChart_native_restrict_memLp G g μ hμ q C hC
      (fun z hz => (hCU hz).1) 4 _ hmu
    simpa only [hequ,Fin.mk_zero,Fin.val_zero] using hloc.2

end KnotHolonomy.ContractRevision20261020.NativeOriginalLocalL4
