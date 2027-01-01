import P053E29OriginalMetricRechart

/-! An actual common chart refinement on the unchanged native carrier.
Every old chart is retained and one actual global coordinate is added.
The metric functions on old charts are definitionally unchanged, including
their off-domain extensions, so their native Levi-Civita formulas agree. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAugmentedMetric
open P037NativeAtlas P037MetricGluing P037GlobalMetric

universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type u}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M,∃ i,p∈(C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))
  (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

def charts : ι ⊕ Unit→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞
  | .inl i=>C i
  | .inr _=>L.toPartialDiffeomorph

theorem cover (p : M) : ∃ i,p∈(charts I C L i).source :=
  ⟨.inr (),mem_univ p⟩

abbrev atlas : NativeAtlasData M :=
  ofDiffeomorphicCover I (charts I C L) (cover I C L)

def tensor : ι ⊕ Unit→ NativeE m→ NativeE m→L[ℝ]NativeE m→L[ℝ]ℝ
  | .inl i=>g.tensor i
  | .inr _=>P043MetricRechart.tensor I C covers g L

theorem tensor_read (i : ι ⊕ Unit) (z : NativeE m)
    (hz : z∈(charts I C L i).target) (v w : NativeE m) :
    tensor I C covers g L i z v w=
      chartTensor I (tangentTensor I C covers g) (charts I C L i) z v w := by
  cases i with
  | inl i=>exact (tangentTensor_chart I C covers g i z hz v w).symm
  | inr i=>rfl

theorem tensor_smooth (i : ι ⊕ Unit) :
    ContDiffOn ℝ ∞ (tensor I C covers g L i) (charts I C L i).target := by
  cases i with
  | inl i=>exact g.smooth i
  | inr _=>exact (P043MetricRechart.tensor_smooth I C covers g L).contDiffOn

theorem tensor_symmetric (i : ι ⊕ Unit) (z : NativeE m)
    (hz : z∈(charts I C L i).target) (v w : NativeE m) :
    tensor I C covers g L i z v w=tensor I C covers g L i z w v := by
  cases i with
  | inl i=>exact g.symmetric i z hz v w
  | inr _=>exact P043MetricRechart.tensor_symmetric I C covers g L z v w

theorem tensor_positive (i : ι ⊕ Unit) (z : NativeE m)
    (hz : z∈(charts I C L i).target) (v : NativeE m) (hv : v≠0) :
    0<tensor I C covers g L i z v v := by
  cases i with
  | inl i=>exact g.positive i z hz v hv
  | inr _=>exact P043MetricRechart.tensor_positive I C covers g L z v hv

theorem tensor_covariant (i j : ι ⊕ Unit) (z : NativeE m)
    (hz : z∈(overlap I (charts I C L) i j).source) (v w : NativeE m) :
    tensor I C covers g L j (overlap I (charts I C L) i j z)
      (fderiv ℝ (overlap I (charts I C L) i j) z v)
      (fderiv ℝ (overlap I (charts I C L) i j) z w)=tensor I C covers g L i z v w := by
  have hj : overlap I (charts I C L) i j z ∈ (charts I C L j).target :=
    ((overlap I (charts I C L) i j).map_source hz).1
  rw [tensor_read I C covers g L j (overlap I (charts I C L) i j z) hj,
    tensor_read I C covers g L i z hz.1]
  exact chartTensor_same I (charts I C L i) (charts I C L j)
    (tangentTensor I C covers g) z hz v w

def metric : NativeMetricData (atlas I C L) :=
  nativeOfCoordinateTensors I (charts I C L) (cover I C L)
    (tensor I C covers g L) (tensor_smooth I C covers g L)
    (tensor_symmetric I C covers g L) (tensor_positive I C covers g L)
    (tensor_covariant I C covers g L)

theorem old_tensor (i : ι) : (metric I C covers g L).tensor (.inl i)=g.tensor i := rfl

theorem new_tensor : (metric I C covers g L).tensor (.inr ())=
    P043MetricRechart.tensor I C covers g L := rfl

theorem old_arrow (i j : ι) :
    (atlas I C L).arrow (.inl i,.inl j)=overlap I C i j := rfl

theorem old_domain (i : ι) : (atlas I C L).domain (.inl i)=(C i).target := rfl

theorem new_domain : (atlas I C L).domain (.inr ())=univ := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAugmentedMetric
