import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalGeodesicJet
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeChartRegularity
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold Matrix
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02 GC03 GC04
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
local notation "V" => Coord m
local notation "Iv" => 𝓘(ℝ,V)
open GC05 GC06
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
structure OrdinaryChart (m : ℕ) where
  chart : OpenPartialHomeomorph M (Coord m)
  smooth : ContMDiffOn I 𝓘(ℝ,Coord m) ∞ chart chart.source
  inverse : ContMDiffOn 𝓘(ℝ,Coord m) I ∞ chart.symm chart.target
def NativeGeo {m : ℕ} (G : FibreTensor (M := M) I) (c : ℝ → M) : Prop :=
  ∀ f : OrdinaryChart (M := M) I m, MapsTo c (Icc (0:ℝ) 1) f.chart.source →
    ∃ Z : ℝ → Phase m, ∀ t ∈ Icc (0:ℝ) 1,
      (Z t).1 = f.chart (c t) ∧ HasDerivAt Z (spray (nativeChartMatrix I G f.chart) (Z t)) t
theorem geo_of_local_lift (G : FibreTensor (M := M) I)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (e : OrdinaryChart (M := M) I m) (Y : ℝ → Phase m)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ e.chart.target ∧
      HasDerivAt Y (spray (nativeChartMatrix I G e.chart) (Y t)) t) :
    NativeGeo (m := m) I G (fun t => e.chart.symm (Y t).1) := by
  intro f fits
  let T := e.chart.symm.trans f.chart
  refine ⟨fun t => tangentChange T (Y t),?_⟩
  intro t ht
  refine ⟨rfl,?_⟩
  exact (original_chart_geodesic_jet I G e.chart f.chart e.inverse f.smooth f.inverse Y
    (fun q hq i j => (native_matrix_smooth I G sm e.chart e.inverse q hq i j).differentiableAt (by simp))
    (fun q hq i j => (native_matrix_smooth I G sm f.chart f.inverse q hq i j).differentiableAt (by simp))
    (native_matrix_positive I G sym pos e.chart e.inverse e.smooth)
    (native_matrix_positive I G sym pos f.chart f.inverse f.smooth)
    (fun s hs => ⟨⟨(hy s hs).1,fits hs⟩,(hy s hs).2⟩) t ht).1
#print axioms geo_of_local_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
