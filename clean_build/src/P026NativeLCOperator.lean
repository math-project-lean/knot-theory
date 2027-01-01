import P026NativeMetricLC

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
open GC03 GC04

universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
variable (g : NativeMetricData A)

/-- The LC bilinear operator on the ORIGINAL native Euclidean model. The
canonical coordinate equivalence is internal to the coefficient construction. -/
def nativeLC (i : A.Chart) (z : A.Model) : A.Model →L[ℝ] A.Model →L[ℝ] A.Model :=
  (ContinuousLinearMap.compL ℝ A.Model (Coord A.dimension) A.Model
    (coordinates A).symm.toContinuousLinearMap).comp
      ((coordinateLC (coordinateMetric A g i) (coordinates A z)).bilinearComp
        (coordinates A).toContinuousLinearMap (coordinates A).toContinuousLinearMap)

theorem nativeLC_apply (i : A.Chart) (z v w : A.Model) :
    nativeLC A g i z v w = (coordinates A).symm
      (coordinateLC (coordinateMetric A g i) (coordinates A z)
        (coordinates A v) (coordinates A w)) := rfl

theorem nativeLC_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (nativeLC A g i) (A.domain i) := by
  rw [contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  have hs := (native_coordinateLC_smooth A g i).comp
    (coordinates A).contDiff.contDiffOn (by intro z hz; simpa using hz)
  exact (coordinates A).symm.contDiff.comp_contDiffOn
    ((hs.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

theorem native_arrow_fderiv (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a) :
    fderiv ℝ (A.arrow a) z = (A.derivative a z).toContinuousLinearMap :=
  ((A.derivative_eq a z hz).trans (fderivWithin_of_isOpen (A.arrowDomain_open a) hz)).symm

theorem coordinateArrow_fderiv_apply (a : A.Arrow) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.arrowDomain a) (v : A.Model) :
    fderiv ℝ (coordinateArrow A a) q (coordinates A v) =
      coordinates A (fderiv ℝ (A.arrow a) ((coordinates A).symm q) v) := by
  rw [coordinateArrow_fderiv A a q hq,native_arrow_fderiv A a _ hq]
  simp

/-- Exact second derivative under the fixed linear coordinate equivalence. -/
theorem coordinateArrow_hessian (a : A.Arrow) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.arrowDomain a) (v w : A.Model) :
    fderiv ℝ (fderiv ℝ (coordinateArrow A a)) q (coordinates A v) (coordinates A w) =
      coordinates A (fderiv ℝ (fderiv ℝ (A.arrow a)) ((coordinates A).symm q) v w) := by
  have hs := (A.arrow_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds hq)
  have hn : DifferentiableAt ℝ (fderiv ℝ (A.arrow a)) ((coordinates A).symm q) :=
    (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fderiv ℝ (coordinateArrow A a)) q :=
    ((coordinateArrow_smoothAt A a q hq).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hleft := hc.hasFDerivAt.clm_apply (hasFDerivAt_const (coordinates A w) q)
  have hright := (coordinates A).hasFDerivAt.comp q
    ((hn.hasFDerivAt.comp q (coordinates A).symm.hasFDerivAt).clm_apply (hasFDerivAt_const w q))
  have heq : (fun y => fderiv ℝ (coordinateArrow A a) y (coordinates A w)) =ᶠ[𝓝 q]
      fun y => coordinates A (fderiv ℝ (A.arrow a) ((coordinates A).symm y) w) := by
    have hnb := (coordinates A).symm.continuousAt.preimage_mem_nhds
      ((A.arrowDomain_open a).mem_nhds hq)
    filter_upwards [hnb] with y hy
    exact coordinateArrow_fderiv_apply A a y hy w
  have h := congrArg (fun L : Coord A.dimension →L[ℝ] Coord A.dimension => L (coordinates A v))
    (hleft.fderiv.symm.trans (heq.fderiv_eq.trans hright.fderiv))
  simpa using h

/-- Full LC transformation for the actual original native arrow differential
and Hessian, with two independent tangent slots. -/
theorem nativeLC_change (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a) (v w : A.Model) :
    fderiv ℝ (A.arrow a) z (nativeLC A g (A.sourceChart a) z v w) =
      fderiv ℝ (fderiv ℝ (A.arrow a)) z v w +
        nativeLC A g (A.targetChart a) (A.arrow a z)
          (fderiv ℝ (A.arrow a) z v) (fderiv ℝ (A.arrow a) z w) := by
  have hz' : (coordinates A).symm (coordinates A z) ∈ A.arrowDomain a := by simpa using hz
  have h := native_coordinateLC_change A g a (coordinates A z) hz' (coordinates A v) (coordinates A w)
  have he : coordinateLC (coordinateMetric A g (A.sourceChart a)) (coordinates A z)
      (coordinates A v) (coordinates A w) = coordinates A (nativeLC A g (A.sourceChart a) z v w) := by
    rw [nativeLC_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [he, coordinateArrow_fderiv_apply A a _ hz', coordinateArrow_hessian A a _ hz',
    coordinateArrow_fderiv_apply A a _ hz', coordinateArrow_fderiv_apply A a _ hz'] at h
  apply (coordinates A).injective
  simpa only [ContinuousLinearEquiv.map_add, nativeLC_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
    coordinateArrow] using h

#print axioms nativeLC_smooth
#print axioms nativeLC_change
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
end
