import P026NativeLCOperator

/-! Levi-Civita naturality for an actual smooth local isometry, including
the full Hessian term. The source and target are unchanged charts of the
same native metric. No atlas-arrow or desired connection law is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053NativeLCIsometry
open GC03 GC04 P026LC
universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)

def coordinateMap (f : A.Model → A.Model) (q : Coord A.dimension) : Coord A.dimension :=
  coordinates A (f ((coordinates A).symm q))

theorem coordinateMap_smoothAt (U : Set A.Model) (hU : IsOpen U)
    (f : A.Model → A.Model) (hf : ContDiffOn ℝ ∞ f U)
    (q : Coord A.dimension) (hq : (coordinates A).symm q ∈ U) :
    ContDiffAt ℝ ∞ (coordinateMap A f) q := by
  exact (coordinates A).contDiff.contDiffAt.comp q
    ((hf.contDiffAt (hU.mem_nhds hq)).comp q (coordinates A).symm.contDiff.contDiffAt)

theorem coordinateMap_fderiv (U : Set A.Model) (hU : IsOpen U)
    (f : A.Model → A.Model) (hf : ContDiffOn ℝ ∞ f U)
    (q : Coord A.dimension) (hq : (coordinates A).symm q ∈ U) :
    fderiv ℝ (coordinateMap A f) q =
      (coordinates A).toContinuousLinearMap.comp
        ((fderiv ℝ f ((coordinates A).symm q)).comp
          (coordinates A).symm.toContinuousLinearMap) := by
  have hs := hf.contDiffAt (hU.mem_nhds hq)
  exact ((coordinates A).hasFDerivAt.comp q
    ((hs.differentiableAt (by simp)).hasFDerivAt.comp q
      (coordinates A).symm.hasFDerivAt)).fderiv

theorem coordinateMap_fderiv_apply (U : Set A.Model) (hU : IsOpen U)
    (f : A.Model → A.Model) (hf : ContDiffOn ℝ ∞ f U)
    (q : Coord A.dimension) (hq : (coordinates A).symm q ∈ U) (v : A.Model) :
    fderiv ℝ (coordinateMap A f) q (coordinates A v) =
      coordinates A (fderiv ℝ f ((coordinates A).symm q) v) := by
  rw [coordinateMap_fderiv A U hU f hf q hq]
  simp

theorem coordinateMap_hessian (U : Set A.Model) (hU : IsOpen U)
    (f : A.Model → A.Model) (hf : ContDiffOn ℝ ∞ f U)
    (q : Coord A.dimension) (hq : (coordinates A).symm q ∈ U) (v w : A.Model) :
    fderiv ℝ (fderiv ℝ (coordinateMap A f)) q (coordinates A v) (coordinates A w) =
      coordinates A (fderiv ℝ (fderiv ℝ f) ((coordinates A).symm q) v w) := by
  have hs := hf.contDiffAt (hU.mem_nhds hq)
  have hn : DifferentiableAt ℝ (fderiv ℝ f) ((coordinates A).symm q) :=
    (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fderiv ℝ (coordinateMap A f)) q :=
    ((coordinateMap_smoothAt A U hU f hf q hq).fderiv_right
      (m := 1) (by simp)).differentiableAt (by simp)
  have hleft := hc.hasFDerivAt.clm_apply (hasFDerivAt_const (coordinates A w) q)
  have hright := (coordinates A).hasFDerivAt.comp q
    ((hn.hasFDerivAt.comp q (coordinates A).symm.hasFDerivAt).clm_apply
      (hasFDerivAt_const w q))
  have heq : (fun y => fderiv ℝ (coordinateMap A f) y (coordinates A w)) =ᶠ[𝓝 q]
      fun y => coordinates A (fderiv ℝ f ((coordinates A).symm y) w) := by
    have hnb := (coordinates A).symm.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)
    filter_upwards [hnb] with y hy
    exact coordinateMap_fderiv_apply A U hU f hf y hy w
  have h := congrArg (fun L : Coord A.dimension →L[ℝ] Coord A.dimension => L (coordinates A v))
    (hleft.fderiv.symm.trans (heq.fderiv_eq.trans hright.fderiv))
  simpa using h

variable (g : NativeMetricData A) (i j : A.Chart)
  (U : Set A.Model) (hU : IsOpen U) (hi : U ⊆ A.domain i)
  (f : A.Model → A.Model) (hf : ContDiffOn ℝ ∞ f U)
  (hj : MapsTo f U (A.domain j))
  (hmetric : ∀ z ∈ U, ∀ v w,
    g.tensor j (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) = g.tensor i z v w)

include hU hf hmetric in
theorem coordinateMetric_covariant (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ U) (v w : Coord A.dimension) :
    coordinateTensor A g j (coordinateMap A f q)
      (fderiv ℝ (coordinateMap A f) q v) (fderiv ℝ (coordinateMap A f) q w) =
      coordinateTensor A g i q v w := by
  change g.tensor j ((coordinates A).symm (coordinateMap A f q))
      ((coordinates A).symm (fderiv ℝ (coordinateMap A f) q v))
      ((coordinates A).symm (fderiv ℝ (coordinateMap A f) q w)) = _
  rw [coordinateMap_fderiv A U hU f hf q hq]
  simp only [coordinateMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  exact hmetric _ hq _ _

def isometryMetricOverlap (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ U) :
    MetricOverlapAt (coordinateMetric A g i) (coordinateMetric A g j) (coordinateMap A f) q where
  smooth := coordinateMap_smoothAt A U hU f hf q hq
  source_entries := fun a b =>
    (coordinateMetric_smoothAt A g i q (hi hq) a b).differentiableAt (by simp)
  target_entries := fun a b =>
    (coordinateMetric_smoothAt A g j (coordinateMap A f q)
      (by simpa only [coordinateMap, ContinuousLinearEquiv.symm_apply_apply] using hj hq)
      a b).differentiableAt (by simp)
  source_det := (coordinateMetric_posDef A g i q (hi hq)).det_pos.ne'
  target_det := (coordinateMetric_posDef A g j (coordinateMap A f q)
    (by simpa only [coordinateMap, ContinuousLinearEquiv.symm_apply_apply] using hj hq)).det_pos.ne'
  target_symmetric := by
    have ht : (coordinates A).symm (coordinateMap A f q) ∈ A.domain j := by
      simpa only [coordinateMap, ContinuousLinearEquiv.symm_apply_apply] using hj hq
    have hn := (coordinates A).symm.continuousAt.preimage_mem_nhds
      ((A.domain_open j).mem_nhds ht)
    filter_upwards [hn] with y hy
    exact coordinateMetric_symmetric A g j y hy
  pull := by
    have hn := (coordinates A).symm.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)
    filter_upwards [hn] with y hy
    exact (tensorMatrix_covariant _ _ _
      (coordinateMetric_covariant A g i j U hU f hf hmetric y hy)).symm

include hU hi hf hj hmetric in
theorem nativeLC_isometry (z : A.Model) (hz : z ∈ U) (v w : A.Model) :
    fderiv ℝ f z (nativeLC A g i z v w) =
      fderiv ℝ (fderiv ℝ f) z v w +
        nativeLC A g j (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) := by
  have hz' : (coordinates A).symm (coordinates A z) ∈ U := by simpa using hz
  have h := coordinateLC_change
    (isometryMetricOverlap A g i j U hU hi f hf hj hmetric (coordinates A z) hz')
    (coordinates A v) (coordinates A w)
  have he : coordinateLC (coordinateMetric A g i) (coordinates A z)
      (coordinates A v) (coordinates A w) = coordinates A (nativeLC A g i z v w) := by
    rw [nativeLC_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [he, coordinateMap_fderiv_apply A U hU f hf _ hz',
    coordinateMap_hessian A U hU f hf _ hz',
    coordinateMap_fderiv_apply A U hU f hf _ hz',
    coordinateMap_fderiv_apply A U hU f hf _ hz'] at h
  apply (coordinates A).injective
  simpa only [ContinuousLinearEquiv.map_add, nativeLC_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
    coordinateMap] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053NativeLCIsometry

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053NativeLCIsometry.nativeLC_isometry
