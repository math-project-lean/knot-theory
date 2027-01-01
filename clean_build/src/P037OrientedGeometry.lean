import P037OrientedMetricRefinement

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OrientedGeometry
open P037NativeAtlas P037OrientedCharts
universe u
variable {m : ℕ} [NeZero m] {M ι : Type u} {EM HM : Type*} [TopologicalSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [ChartedSpace HM M] (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

/-- The actual source-point signs of the prescribed orientation. The
orientation law refers to the genuine full chart overlap derivative. -/
structure CalibrationData where
  sign : ∀ i, (C i).source → ℝ
  locally_constant : ∀ i, IsLocallyConstant (sign i)
  square : ∀ i (p : (C i).source), (sign i p)^2=1
  calibrated : ∀ i j (p : M) (hi : p ∈ (C i).source) (hj : p ∈ (C j).source),
    0 < sign i ⟨p,hi⟩ * sign j ⟨p,hj⟩ * (fderiv ℝ (overlap I C i j) (C i p)).det

variable (A : CalibrationData I C) (cover : ∀ p : M, ∃ i, p ∈ (C i).source)

def charts := refinedChart I C A.sign A.locally_constant

include cover in
theorem charts_cover : ∀ p : M, ∃ i, p ∈ (charts I C A i).source :=
  refinedChart_cover I C A.sign A.locally_constant A.square cover

def atlas : NativeAtlasData M :=
  ofDiffeomorphicCover I (charts I C A) (charts_cover I C A cover)

theorem atlas_dimension : (atlas I C A cover).dimension=m := rfl

def laws : NativeAtlasLaws (atlas I C A cover) :=
  orientedLaws I (charts I C A) (charts_cover I C A cover)
    (refined_overlap_positive I C A.sign A.locally_constant A.calibrated)

def metric (g : NativeMetricData (ofDiffeomorphicCover I C cover)) :
    NativeMetricData (atlas I C A cover) :=
  P037OrientedMetric.nativeMetric I C A.sign A.locally_constant cover g A.square

theorem chart_value (a : ι × Bool) (p : M) :
    charts I C A a p=signEquiv (m := m) a.2 (C a.1 p) := rfl

theorem chart_inverse (a : ι × Bool) (z : NativeE m) :
    (charts I C A a).symm z=(C a.1).symm ((signEquiv (m := m) a.2).symm z) := rfl

theorem metric_all_slots (g : NativeMetricData (ofDiffeomorphicCover I C cover))
    (a : ι × Bool) (z v w : NativeE m) :
    (metric I C A cover g).tensor a z v w =
      g.tensor a.1 ((signEquiv (m := m) a.2).symm z)
        ((signEquiv (m := m) a.2).symm v) ((signEquiv (m := m) a.2).symm w) := rfl

#print axioms laws
#print axioms metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OrientedGeometry
