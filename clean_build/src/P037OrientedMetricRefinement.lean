import P037OrientedChartRefinement
import P037MetricSmooth

/-! The oriented refinement carries exactly the previously constructed raw
metric. Each change is a restriction followed by one fixed genuine linear
reflection; both covariant slots and the base coordinate are transformed.
All metric laws are proved from the raw metric and actual chart maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OrientedMetric
open P037NativeAtlas P037OrientedCharts P037MetricGluing
variable {m : ℕ} [NeZero m]
universe u
variable {M ι : Type u} {EM HM : Type*} [TopologicalSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [ChartedSpace HM M] (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,(NativeE m)) M (NativeE m) ∞)
  (σ : ∀ i, (C i).source → ℝ) (hσ : ∀ i, IsLocallyConstant (σ i))

/-- Membership in an actual refined chart gives membership in the original
chart after undoing its fixed sign correction. -/
theorem refined_target_raw (a : ι × Bool) (z : (NativeE m))
    (hz : z ∈ (refinedChart I C σ hσ a).target) :
    (signEquiv (m := m) a.2).symm z ∈ (C a.1).target := by
  let D := refinedChart I C σ hσ
  let p := (D a).symm z
  have hp : p ∈ signSource I C σ a.1 a.2 := by
    have h := (D a).map_target hz
    rwa [refinedChart_source] at h
  have hv : C a.1 p = (signEquiv (m := m) a.2).symm z := by
    apply (signEquiv (m := m) a.2).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (D a).right_inv hz
  rw [←hv]
  exact (C a.1).map_source (signSource_subset I C σ a.1 a.2 hp)

theorem refined_overlap_raw (a b : ι × Bool) (z : (NativeE m))
    (hz : z ∈ (overlap I (refinedChart I C σ hσ) a b).source) :
    (signEquiv (m := m) a.2).symm z ∈ (overlap I C a.1 b.1).source := by
  refine ⟨refined_target_raw I C σ hσ a z hz.1, ?_⟩
  have h := hz.2
  change (refinedChart I C σ hσ a).symm z ∈ (refinedChart I C σ hσ b).source at h
  rw [refinedChart_source] at h
  exact signSource_subset I C σ b.1 b.2 h

theorem refined_overlap_value (a b : ι × Bool) (z : (NativeE m)) :
    overlap I (refinedChart I C σ hσ) a b z =
      signEquiv (m := m) b.2 (overlap I C a.1 b.1 ((signEquiv (m := m) a.2).symm z)) := rfl

theorem refined_overlap_tangent (a b : ι × Bool) (z : (NativeE m))
    (hz : z ∈ (overlap I (refinedChart I C σ hσ) a b).source) (v : (NativeE m)) :
    (signEquiv (m := m) b.2).symm
        (fderiv ℝ (overlap I (refinedChart I C σ hσ) a b) z v) =
      fderiv ℝ (overlap I C a.1 b.1) ((signEquiv (m := m) a.2).symm z)
        ((signEquiv (m := m) a.2).symm v) := by
  have hd : DifferentiableAt ℝ (overlap I C a.1 b.1) ((signEquiv (m := m) a.2).symm z) :=
    ((contMDiffOn_iff_contDiffOn.mp (overlap I C a.1 b.1).contMDiffOn_toFun).contDiffAt
      ((overlap I C a.1 b.1).open_source.mem_nhds
        (refined_overlap_raw I C σ hσ a b z hz))).differentiableAt (by simp)
  have hc := (signEquiv (m := m) b.2).hasFDerivAt.comp z
    (hd.hasFDerivAt.comp z (signEquiv (m := m) a.2).symm.hasFDerivAt)
  have hf : fderiv ℝ (overlap I (refinedChart I C σ hσ) a b) z =
      (signEquiv (m := m) b.2).toContinuousLinearMap.comp
        ((fderiv ℝ (overlap I C a.1 b.1) ((signEquiv (m := m) a.2).symm z)).comp
          (signEquiv (m := m) a.2).symm.toContinuousLinearMap) := hc.fderiv
  rw [hf]
  exact (signEquiv (m := m) b.2).symm_apply_apply _

variable (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C cover))

def refinedTensor (a : ι × Bool) (z : (NativeE m)) : (NativeE m) →L[ℝ] (NativeE m) →L[ℝ] ℝ :=
  (g.tensor a.1 ((signEquiv (m := m) a.2).symm z)).bilinearComp
    (signEquiv (m := m) a.2).symm.toContinuousLinearMap (signEquiv (m := m) a.2).symm.toContinuousLinearMap

theorem refinedTensor_all_slots (a : ι × Bool) (z v w : (NativeE m)) :
    refinedTensor I C cover g a z v w =
      g.tensor a.1 ((signEquiv (m := m) a.2).symm z)
        ((signEquiv (m := m) a.2).symm v) ((signEquiv (m := m) a.2).symm w) := rfl

theorem refinedTensor_smooth (a : ι × Bool) :
    ContDiffOn ℝ ∞ (refinedTensor I C cover g a) (refinedChart I C σ hσ a).target := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have hg : ContDiffOn ℝ ∞ (fun z => g.tensor a.1 ((signEquiv (m := m) a.2).symm z))
      (refinedChart I C σ hσ a).target :=
    (g.smooth a.1).comp (signEquiv (m := m) a.2).symm.contDiff.contDiffOn
      (refined_target_raw I C σ hσ a)
  exact (hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem refinedTensor_covariant (a b : ι × Bool) (z : (NativeE m))
    (hz : z ∈ (overlap I (refinedChart I C σ hσ) a b).source) (v w : (NativeE m)) :
    refinedTensor I C cover g b (overlap I (refinedChart I C σ hσ) a b z)
        (fderiv ℝ (overlap I (refinedChart I C σ hσ) a b) z v)
        (fderiv ℝ (overlap I (refinedChart I C σ hσ) a b) z w) =
      refinedTensor I C cover g a z v w := by
  have hz₀ := refined_overlap_raw I C σ hσ a b z hz
  have hg := g.arrow_covariant (a.1,b.1) ((signEquiv (m := m) a.2).symm z) hz₀
    ((signEquiv (m := m) a.2).symm v) ((signEquiv (m := m) a.2).symm w)
  have hd := overlapDerivative_eq I C a.1 b.1 ((signEquiv (m := m) a.2).symm z) hz₀
  rw [fderivWithin_of_isOpen (overlap I C a.1 b.1).open_source hz₀] at hd
  change g.tensor b.1 (overlap I C a.1 b.1 ((signEquiv (m := m) a.2).symm z))
    ((overlapDerivative I C a.1 b.1 ((signEquiv (m := m) a.2).symm z)).toContinuousLinearMap
      ((signEquiv (m := m) a.2).symm v))
    ((overlapDerivative I C a.1 b.1 ((signEquiv (m := m) a.2).symm z)).toContinuousLinearMap
      ((signEquiv (m := m) a.2).symm w)) = _ at hg
  rw [hd] at hg
  rw [refinedTensor_all_slots,refinedTensor_all_slots,refined_overlap_value,
    ContinuousLinearEquiv.symm_apply_apply,
    refined_overlap_tangent I C σ hσ a b z hz v,
    refined_overlap_tangent I C σ hσ a b z hz w]
  exact hg

variable (hsq : ∀ i (p : (C i).source), (σ i p)^2=1)

def nativeMetric : NativeMetricData (ofDiffeomorphicCover I (refinedChart I C σ hσ)
    (refinedChart_cover I C σ hσ hsq cover)) :=
  nativeOfCoordinateTensors I (refinedChart I C σ hσ)
    (refinedChart_cover I C σ hσ hsq cover) (refinedTensor I C cover g)
    (refinedTensor_smooth I C σ hσ cover g)
    (fun a z hz v w => g.symmetric a.1 ((signEquiv (m := m) a.2).symm z)
      (refined_target_raw I C σ hσ a z hz) ((signEquiv (m := m) a.2).symm v) ((signEquiv (m := m) a.2).symm w))
    (fun a z hz v hv => g.positive a.1 ((signEquiv (m := m) a.2).symm z)
      (refined_target_raw I C σ hσ a z hz) ((signEquiv (m := m) a.2).symm v)
      (fun he => hv ((signEquiv (m := m) a.2).symm.injective (he.trans (map_zero _).symm))))
    (refinedTensor_covariant I C σ hσ cover g)

theorem nativeMetric_readback (a : ι × Bool) (z v w : (NativeE m)) :
    (nativeMetric I C σ hσ cover g hsq).tensor a z v w =
      g.tensor a.1 ((signEquiv (m := m) a.2).symm z)
        ((signEquiv (m := m) a.2).symm v) ((signEquiv (m := m) a.2).symm w) := rfl

#print axioms refinedTensor_covariant
#print axioms nativeMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OrientedMetric
