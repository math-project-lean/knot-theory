import P053E29OriginalMetricRechart

/-! The preserved metric in any genuine partial coordinate, with all
statements restricted to its actual open target. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PartialMetricRechart
open P037NativeAtlas P037MetricGluing P037GlobalMetric
universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type u}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M,∃i,p∈(C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))
  (L : PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

def tensor (z : NativeE m) : NativeE m→L[ℝ]NativeE m→L[ℝ]ℝ :=
  chartTensor I (tangentTensor I C covers g) L z

def changeChart (i : ι) : PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m)
    (NativeE m) (NativeE m) ∞ := L.symm.trans (C i)

theorem tensor_chart (i : ι) (z : NativeE m)
    (hz : z∈(changeChart I C L i).source) (v w : NativeE m) :
    tensor I C covers g L z v w=g.tensor i (changeChart I C L i z)
      (fderiv ℝ (changeChart I C L i) z v) (fderiv ℝ (changeChart I C L i) z w) := by
  have ht := tangentTensor_at_chart I C covers g i (L.symm z) hz.2
    (mfderiv 𝓘(ℝ,NativeE m) I L.symm z v)
    (mfderiv 𝓘(ℝ,NativeE m) I L.symm z w)
  have hd := mfderiv_comp z ((C i).mdifferentiableAt (by simp) hz.2)
    (L.symm.mdifferentiableAt (by simp) hz.1)
  change (mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (changeChart I C L i) z :
    NativeE m→L[ℝ]NativeE m)=_ at hd
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (changeChart I C L i) z=
    (mfderiv I 𝓘(ℝ,NativeE m) (C i) (L.symm z)).comp
      (mfderiv 𝓘(ℝ,NativeE m) I L.symm z) at hd
  rw [hd]
  exact ht

theorem tensor_smooth : ContDiffOn ℝ ∞ (tensor I C covers g L) L.target := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  intro z hz
  obtain ⟨i,hi⟩ := covers (L.symm z)
  let G := changeChart I C L i
  have hzG : z∈G.source := ⟨hz,hi⟩
  have hG : ContDiffOn ℝ ∞ G G.source := G.contMDiffOn_toFun.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ G) G.source :=
    hG.fderiv_of_isOpen G.open_source (by simp)
  have hg : ContDiffOn ℝ ∞ (fun y=>g.tensor i (G y)) G.source :=
    (g.smooth i).comp hG (fun y hy=>(C i).map_source hy.2)
  have hh : ContDiffOn ℝ ∞ (fun y=>
      g.tensor i (G y) (fderiv ℝ G y v) (fderiv ℝ G y w)) G.source :=
    (hg.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply
      (hd.clm_apply contDiffOn_const)
  apply ContDiffAt.contDiffWithinAt
  apply (hh.contDiffAt (G.open_source.mem_nhds hzG)).congr_of_eventuallyEq
  filter_upwards [G.open_source.mem_nhds hzG] with y hy
  exact tensor_chart I C covers g L i y hy v w

theorem tensor_symmetric (z v w : NativeE m) :
    tensor I C covers g L z v w=tensor I C covers g L z w v :=
  chartTensor_symmetric I _ (P043MetricRechart.tangent_symmetric I C covers g) L z v w

theorem tensor_positive (z : NativeE m) (hz : z∈L.target) (v : NativeE m) (hv : v≠0) :
    0<tensor I C covers g L z v v :=
  chartTensor_positive I _ (P043MetricRechart.tangent_positive I C covers g) L z hz v hv

#print axioms tensor_chart
#print axioms tensor_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PartialMetricRechart
end
