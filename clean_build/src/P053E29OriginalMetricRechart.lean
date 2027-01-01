import P037GlobalMetricTransport
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
/-! Mechanical recharting of the preserved native metric through an actual
global diffeomorphism. No new metric is substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043MetricRechart
open P037NativeAtlas P037MetricGluing P037GlobalMetric

universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))
  (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

def tensor (z : NativeE m) : NativeE m →L[ℝ] NativeE m →L[ℝ] ℝ :=
  chartTensor I (tangentTensor I C covers g) L.toPartialDiffeomorph z

def changeChart (i : ι) :
    PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m)
      (NativeE m) (NativeE m) ∞ := L.symm.toPartialDiffeomorph.trans (C i)

theorem tensor_chart (i : ι) (z : NativeE m)
    (hz : z∈(changeChart I C L i).source) (v w : NativeE m) :
    tensor I C covers g L z v w =
      g.tensor i (changeChart I C L i z)
        (fderiv ℝ (changeChart I C L i) z v)
        (fderiv ℝ (changeChart I C L i) z w) := by
  have ht := tangentTensor_at_chart I C covers g i (L.symm z) hz.2
    (mfderiv 𝓘(ℝ,NativeE m) I L.symm z v)
    (mfderiv 𝓘(ℝ,NativeE m) I L.symm z w)
  have hd := mfderiv_comp z ((C i).mdifferentiableAt (by simp) hz.2)
    (L.symm.contMDiff.mdifferentiable (by simp) z)
  change (mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (changeChart I C L i) z :
    NativeE m →L[ℝ] NativeE m)=_ at hd
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (changeChart I C L i) z=
    (mfderiv I 𝓘(ℝ,NativeE m) (C i) (L.symm z)).comp
      (mfderiv 𝓘(ℝ,NativeE m) I L.symm z) at hd
  rw [hd]
  exact ht

theorem tensor_smooth : ContDiff ℝ ∞ (tensor I C covers g L) := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  apply contDiff_clm_apply_iff.mpr
  intro w
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨i,hi⟩ := covers (L.symm z)
  let G := changeChart I C L i
  have hz : z∈G.source := ⟨mem_univ z,hi⟩
  have hG : ContDiffOn ℝ ∞ G G.source := G.contMDiffOn_toFun.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ G) G.source :=
    hG.fderiv_of_isOpen G.open_source (by simp)
  have hg : ContDiffOn ℝ ∞ (fun y => g.tensor i (G y)) G.source :=
    (g.smooth i).comp hG (fun y hy => (C i).map_source hy.2)
  have hh : ContDiffOn ℝ ∞ (fun y =>
      g.tensor i (G y) (fderiv ℝ G y v) (fderiv ℝ G y w)) G.source :=
    (hg.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply
      (hd.clm_apply contDiffOn_const)
  apply (hh.contDiffAt (G.open_source.mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [G.open_source.mem_nhds hz] with y hy
  exact tensor_chart I C covers g L i y hy v w

theorem tangent_symmetric (p : M) (v w : E) :
    tangentTensor I C covers g p v w=tangentTensor I C covers g p w v := by
  let i := Classical.choose (covers p)
  exact g.symmetric i (C i p) ((C i).map_source (Classical.choose_spec (covers p))) _ _

theorem tangent_positive (p : M) (v : E) (hv : v≠0) :
    0<tangentTensor I C covers g p v v := by
  let i := Classical.choose (covers p)
  have hi : p∈(C i).source := Classical.choose_spec (covers p)
  apply g.positive i (C i p) ((C i).map_source hi)
  let D := ((C i).isLocalDiffeomorphAt I 𝓘(ℝ,NativeE m) ∞ hi).mfderivToContinuousLinearEquiv (by simp)
  change D v≠0
  intro he
  exact hv (D.injective (he.trans D.map_zero.symm))

theorem tensor_symmetric (z v w : NativeE m) :
    tensor I C covers g L z v w=tensor I C covers g L z w v :=
  chartTensor_symmetric I _ (tangent_symmetric I C covers g) L.toPartialDiffeomorph z v w

theorem tensor_positive (z v : NativeE m) (hv : v≠0) :
    0<tensor I C covers g L z v v :=
  chartTensor_positive I _ (tangent_positive I C covers g) L.toPartialDiffeomorph z
    (mem_univ z) v hv

theorem tensor_covariance
    (F : Diffeomorph I I M M ∞) (R : NativeE m ≃L[ℝ] NativeE m)
    (hc : ∀ p, L (F p)=R (L p))
    (hg : ∀ p v w, tangentTensor I C covers g (F p)
      (mfderiv I I F p v) (mfderiv I I F p w)=tangentTensor I C covers g p v w)
    (z v w : NativeE m) :
    tensor I C covers g L (R z) (R v) (R w)=tensor I C covers g L z v w := by
  let G := (L.toPartialDiffeomorph.symm.trans F.toPartialDiffeomorph).trans L.toPartialDiffeomorph
  have hG : (G : NativeE m → NativeE m)=R := by
    funext y
    change L (F (L.symm y))=R y
    rw [hc,L.apply_symm_apply]
  have hz : z∈G.source := ⟨⟨mem_univ z,mem_univ _⟩,mem_univ _⟩
  have h := chartTensor_cross I I F.toPartialDiffeomorph L.toPartialDiffeomorph
    L.toPartialDiffeomorph (tangentTensor I C covers g) (tangentTensor I C covers g)
    (fun p _ => hg p) z hz v w
  change tensor I C covers g L (G z) (fderiv ℝ G z v) (fderiv ℝ G z w)=
    tensor I C covers g L z v w at h
  rw [hG] at h
  have hD : fderiv ℝ (R : NativeE m → NativeE m) z=R.toContinuousLinearMap :=
    R.toContinuousLinearMap.fderiv
  rw [hD] at h
  exact h

#print axioms tensor_chart
#print axioms tensor_smooth
#print axioms tensor_positive
#print axioms tensor_covariance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043MetricRechart
