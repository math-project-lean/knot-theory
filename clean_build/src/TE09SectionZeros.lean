import TE09FiniteSection
import TE09ZeroDisks

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [T2Space M] [CompactSpace M]
  {E : M → Type v} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]

namespace BundleChart
variable (a : BundleChart E)
theorem coefficient_at (s : ∀ y, E y) {y : M} (hy : y ∈ a.base.source) :
    a.coefficient s (a.base y) = a.frame y (s y) := by
  have he : a.base.symm (a.base y) = y := a.base.left_inv hy
  change a.frame (a.base.symm (a.base y)) (s (a.base.symm (a.base y))) = _
  rw [he]

theorem coefficient_zero_iff (s : ∀ y, E y) {y : M} (hy : y ∈ a.base.source) :
    a.coefficient s (a.base y) = 0 ↔ s y = 0 := by
  rw [a.coefficient_at s hy]
  exact (a.frame y).map_eq_zero_iff
end BundleChart

namespace OrientedBundleAtlas
variable (A : OrientedBundleAtlas.{u,v,w} E)

def ZeroSet (_ : OrientedBundleAtlas E) (s : ∀ y, E y) : Set M := {y | s y = 0}

theorem zeroSet_closed {s : ∀ y, E y} (hs : A.Smooth s) :
    IsClosed (A.ZeroSet s) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (A.cover (mem_univ y))
  have htarget := (A.chart i).base.map_source hi
  have hf := ((hs i).contDiffAt ((A.chart i).base.open_target.mem_nhds htarget)).continuousAt
  have hb := (A.chart i).base.continuousAt hi
  have hnonzero : (A.chart i).coefficient s ((A.chart i).base y) ≠ 0 :=
    fun hz => hy (((A.chart i).coefficient_zero_iff s (y := y) hi).mp hz)
  have hn : ∀ᶠ z in 𝓝 y,
      (A.chart i).coefficient s ((A.chart i).base z) ≠ 0 :=
    (hf.comp hb).eventually (isClosed_singleton.isOpen_compl.mem_nhds hnonzero)
  filter_upwards [hn, (A.chart i).base.open_source.mem_nhds hi] with z hz hzs
  exact fun hzero => hz (((A.chart i).coefficient_zero_iff s hzs).mpr hzero)

theorem zero_isolated {s : ∀ y, E y} (hs : A.Smooth s) (y : M) (hy : s y = 0)
    (i : A.Index) (hi : y ∈ (A.chart i).base.source)
    (hreg : Bijective (fderiv ℝ ((A.chart i).coefficient s) ((A.chart i).base y))) :
    ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, z ∈ A.ZeroSet s → z = y := by
  have htarget := (A.chart i).base.map_source hi
  obtain ⟨W, hW, hyW, huniq⟩ := TE09LocalAnalysis.isolated_zero_of_bijective_fderiv
    ((A.chart i).coefficient s) ((A.chart i).base y)
    (((hs i).of_le (by simp)).contDiffAt ((A.chart i).base.open_target.mem_nhds htarget))
    (((A.chart i).coefficient_zero_iff s hi).mpr hy) hreg
  refine ⟨(A.chart i).base.source ∩ (A.chart i).base ⁻¹' W,
    (A.chart i).base.isOpen_inter_preimage hW, ⟨hi, hyW⟩, ?_⟩
  intro z hz hzero
  apply (A.chart i).base.injOn hz.1 hi
  exact huniq ((A.chart i).base z) hz.2
    (((A.chart i).coefficient_zero_iff s hz.1).mpr hzero)

theorem zeroSet_finite {s : ∀ y, E y} (hs : A.Smooth s)
    (hreg : ∀ y, s y = 0 → ∃ i : A.Index, y ∈ (A.chart i).base.source ∧
      Bijective (fderiv ℝ ((A.chart i).coefficient s) ((A.chart i).base y))) :
    (A.ZeroSet s).Finite := by
  apply TE09LocalAnalysis.finite_of_compact_of_isolated _ (A.zeroSet_closed hs).isCompact
  intro y hy
  obtain ⟨i, hi, hdf⟩ := hreg y hy
  exact A.zero_isolated hs y hy i hi hdf

/-- The actual final section, with its exact finite zero set. -/
theorem exists_finite_regular_section :
    ∃ s : ∀ y, E y, A.Smooth s ∧ (A.ZeroSet s).Finite ∧
      ∀ y, s y = 0 → ∃ i : A.Index, y ∈ (A.chart i).base.source ∧
        Bijective (fderiv ℝ ((A.chart i).coefficient s) ((A.chart i).base y)) := by
  obtain ⟨s, hs, hreg⟩ := A.exists_regular_section
  exact ⟨s, hs, A.zeroSet_finite hs hreg, hreg⟩

#print axioms zeroSet_finite
#print axioms exists_finite_regular_section
end OrientedBundleAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
