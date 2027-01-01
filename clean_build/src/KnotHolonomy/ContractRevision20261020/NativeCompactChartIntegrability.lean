import KnotHolonomy.ContractRevision20261020.NativeCompactChartGlobalization
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The literal compact common-chart restrictions are actual neighborhoods
of every original point. Their integrability therefore gives integrability
on every compact subset of the original complement. This does not assert
integrability on the noncompact ends or across the removed surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (μ : ASDGeometry.VolumeMeasure G)
local instance nativeCompactIntegrabilityMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeCompactIntegrabilityBorel :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]

theorem actualCompactNativeChart_restriction_mem_nhds (q : ASDGeometry.Complement G) :
    ∃ C : Set (Model 4), IsCompact C ∧
      C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q ∧
      ((extChartAt (𝓡 4) q) ⁻¹' C ∩ (extChartAt (𝓡 4) q).source) ∈ 𝓝 q := by
  have hcenter : (extChartAt (𝓡 4) q) q ∈
      CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q := by
    refine ⟨mem_extChartAt_target q, ?_⟩
    change (extChartAt (𝓡 4) q).symm ((extChartAt (𝓡 4) q) q) ∈
      (trivializationAt F V q).baseSet
    rw [(extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)]
    exact mem_baseSet_trivializationAt F V q
  obtain ⟨C, hC, hcenterC, hCU⟩ := exists_compact_subset
    (NativeCovariantCalculus.nativeWeakChartDomain_isOpen (n := 4) F (V := V) q) hcenter
  refine ⟨C, hC, hCU, inter_mem ?_ ?_⟩
  · exact (continuousAt_extChartAt (I := 𝓡 4) q).preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hcenterC)
  · exact (isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q)

/-- The measure is the original double restriction at every step. -/
theorem actual_locallyIntegrable_of_compact_nativeChart_restrict
    {B : Type*} [NormedAddCommGroup B] (f : ASDGeometry.Complement G → B)
    (hf : ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
      Integrable f ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
        ((extChartAt (𝓡 4) q) ⁻¹' C))) : LocallyIntegrable f μ := by
  intro q
  obtain ⟨C,hC,hCU,hnhds⟩ := actualCompactNativeChart_restriction_mem_nhds G F (V := V) q
  refine ⟨(extChartAt (𝓡 4) q) ⁻¹' C ∩ (extChartAt (𝓡 4) q).source,hnhds,?_⟩
  simpa only [IntegrableOn, Measure.restrict_restrict' (isOpen_extChartAt_source q).measurableSet]
    using hf q C hC hCU

/-- Local original Lp membership entails Lp membership on every actual
compact subset. The fixed physical representative is retained. -/
theorem actual_memLp_compact_of_compact_nativeChart_restrict
    {B : Type*} [NormedAddCommGroup B] (p : ℝ≥0∞) (hp0 : p ≠ 0) (hpinf : p ≠ ⊤)
    (f : ASDGeometry.Complement G → B) (hf : AEStronglyMeasurable f μ)
    (hlocal : ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
      MemLp f p ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
        ((extChartAt (𝓡 4) q) ⁻¹' C))) :
    ∀ Q : Set (ASDGeometry.Complement G), IsCompact Q → MemLp f p (μ.restrict Q) := by
  have hloc : LocallyIntegrable (fun x => ‖f x‖ ^ p.toReal) μ :=
    actual_locallyIntegrable_of_compact_nativeChart_restrict G μ F (V := V) _
      (fun q C hC hCU => (hlocal q C hC hCU).integrable_norm_rpow hp0 hpinf)
  intro Q hQ
  exact (integrable_norm_rpow_iff hf.restrict hp0 hpinf).mp (hloc.integrableOn_isCompact hQ)

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
