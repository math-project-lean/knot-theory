import P053E29OriginalMetricRechart

/-! A native metric rechart is the original metric wherever the actual
global coordinate agrees with one existing native chart. The derivative
and metric rewrites are proved over abstract data before concrete cap
selection records are inserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationMetricRechartIdentity
open P037NativeAtlas P037MetricGluing P037GlobalMetric
universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type u}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))
  (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

theorem tensor_of_identity_germ (i : ι) (z : NativeE m)
    (hz : z∈(P043MetricRechart.changeChart I C L i).source)
    (he : (P043MetricRechart.changeChart I C L i : NativeE m→NativeE m)=ᶠ[𝓝 z] id)
    (v t : NativeE m) :
    P043MetricRechart.tensor I C covers g L z v t=g.tensor i z v t := by
  have hd : fderiv ℝ (P043MetricRechart.changeChart I C L i) z=
      ContinuousLinearMap.id ℝ (NativeE m) := by
    calc
      _=fderiv ℝ (id : NativeE m→NativeE m) z := he.fderiv_eq
      _=_ := fderiv_id
  have h := P043MetricRechart.tensor_chart I C covers g L i z hz v t
  rw [he.eq_of_nhds,hd] at h
  exact h

theorem tensor_of_chart_identity (i : ι)
    (h : ∀y,y∈(C i).target→L ((C i).symm y)=y)
    (z : NativeE m) (hz : z∈(C i).target) (v t : NativeE m) :
    P043MetricRechart.tensor I C covers g L z v t=g.tensor i z v t := by
  have hinv (y : NativeE m) (hy : y∈(C i).target) : L.symm y=(C i).symm y :=
    L.injective ((L.apply_symm_apply y).trans (h y hy).symm)
  have hs : z∈(P043MetricRechart.changeChart I C L i).source := by
    refine ⟨mem_univ _,?_⟩
    change L.symm z∈(C i).source
    exact (congrArg (fun p : M=>p∈(C i).source) (hinv z hz).symm).mp ((C i).map_target hz)
  have he : (P043MetricRechart.changeChart I C L i : NativeE m→NativeE m)=ᶠ[𝓝 z] id := by
    filter_upwards [(C i).open_target.mem_nhds hz] with y hy
    calc
      P043MetricRechart.changeChart I C L i y=C i (L.symm y) := rfl
      _=C i ((C i).symm y) := congrArg (C i) (hinv y hy)
      _=y := (C i).right_inv hy
  exact tensor_of_identity_germ I C covers g L i z hs he v t

#print axioms tensor_of_identity_germ
#print axioms tensor_of_chart_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationMetricRechartIdentity
