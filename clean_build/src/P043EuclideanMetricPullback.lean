import P043NativeMetricConnectionIdentity
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! True two-slot LC transformation from the existing metric pullback,
for two actual Euclidean chart tensors. The coordinate equivalence is
only used internally to apply the preserved GC04 calculation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043EuclideanMetricPullback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GC03 GC04 P026LC
variable {m : ℕ}
local notation "E" => Model m
local notation "C" => (modelCoordinates (m:=m))

def coordinateMap (f : E→E) : Coord m→Coord m := fun q=>C (f ((C).symm q))
def matrixMetric (g : E→E→L[ℝ] E→L[ℝ] ℝ) : MetricCoeff m := fun q=>
  tensorMatrix ((g ((C).symm q)).bilinearComp (C).symm.toContinuousLinearMap (C).symm.toContinuousLinearMap)
def coefficient (g : E→E→L[ℝ] E→L[ℝ] ℝ) (z : E) : E→L[ℝ] E→L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (Coord m) E (C).symm.toContinuousLinearMap).comp
    ((coordinateLC (matrixMetric g) (C z)).bilinearComp
      (C).toContinuousLinearMap (C).toContinuousLinearMap)

theorem coefficient_apply (g : E→E→L[ℝ] E→L[ℝ] ℝ) (z u v : E) :
    coefficient g z u v=(C).symm (coordinateLC (matrixMetric g) (C z) (C u) (C v)) := rfl

theorem coordinateMap_fderiv (f : E→E) (q : Coord m) :
    fderiv ℝ (coordinateMap f) q=
      (C).toContinuousLinearMap.comp ((fderiv ℝ f ((C).symm q)).comp (C).symm.toContinuousLinearMap) := by
  change fderiv ℝ (C ∘ (f ∘ (C).symm)) q=_
  rw [ContinuousLinearEquiv.comp_fderiv,ContinuousLinearEquiv.comp_right_fderiv]

theorem coordinateMap_fderiv_apply (f : E→E) (q : Coord m) (v : E) :
    fderiv ℝ (coordinateMap f) q (C v)=C (fderiv ℝ f ((C).symm q) v) := by
  rw [coordinateMap_fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem coordinateMap_smoothAt (f : E→E) (z : E) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (coordinateMap f) (C z) := by
  change ContDiffAt ℝ ∞ (fun q=>C (f ((C).symm q))) (C z)
  have hh := (C).contDiff.contDiffAt.comp (C z)
    ((hf.comp (C z) (C).symm.contDiff.contDiffAt))
  simpa only [coordinateMap,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using hh

theorem coordinateMap_hessian (f : E→E) (z : E) (hf : ContDiffAt ℝ ∞ f z) (v w : E) :
    fderiv ℝ (fderiv ℝ (coordinateMap f)) (C z) (C v) (C w)=
      C (fderiv ℝ (fderiv ℝ f) z v w) := by
  have hcf := coordinateMap_smoothAt f z hf
  have hd := (hf.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  have hcd := (hcf.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  have hleft := hcd.hasFDerivAt.clm_apply (hasFDerivAt_const (C w) (C z))
  have hright := (C).hasFDerivAt.comp (C z)
    ((hd.hasFDerivAt.comp (C z) (C).symm.hasFDerivAt).clm_apply
      (hasFDerivAt_const w (C z)))
  have heq : (fun q=>fderiv ℝ (coordinateMap f) q (C w))=ᶠ[𝓝 (C z)]
      (fun q=>C (fderiv ℝ f ((C).symm q) w)) :=
    Filter.Eventually.of_forall (fun q=>coordinateMap_fderiv_apply f q w)
  have h := congrArg (fun L : Coord m→L[ℝ] Coord m=>L (C v))
    (hleft.fderiv.symm.trans (heq.fderiv_eq.trans hright.fderiv))
  simpa using h

theorem matrixMetric_smoothAt (g : E→E→L[ℝ] E→L[ℝ] ℝ) (z : E)
    (hg : ContDiffAt ℝ ∞ g z) (j k : Fin m) :
    ContDiffAt ℝ ∞ (fun q=>matrixMetric g q j k) (C z) := by
  have hs := ((hg.comp (C z) (C).symm.contDiff.contDiffAt).clm_apply
    (contDiffAt_const (c:=(C).symm (axisVector j)))).clm_apply
      (contDiffAt_const (c:=(C).symm (axisVector k)))
  simpa [matrixMetric,tensorMatrix,Function.comp_def] using hs

theorem matrixMetric_posDef (g : E→E→L[ℝ] E→L[ℝ] ℝ) (z : E)
    (hs : ∀ u v, g z u v=g z v u) (hp : ∀ v, v≠0→0<g z v v) :
    (matrixMetric g (C z)).PosDef := by
  apply tensorMatrix_posDef
  · intro u v
    simpa using hs ((C).symm u) ((C).symm v)
  · intro v hv
    have hn : (C).symm v≠0 := fun h=>hv ((C).symm.injective (h.trans (C).symm.map_zero.symm))
    simpa using hp ((C).symm v) hn

def actualOverlap (g h : E→E→L[ℝ] E→L[ℝ] ℝ) (f : E→E) (z : E)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (hh : ContDiffAt ℝ ∞ h (f z))
    (hgs : ∀ u v, g z u v=g z v u) (hgp : ∀ v, v≠0→0<g z v v)
    (hhs : ∀ᶠ y in 𝓝 (f z), ∀ u v, h y u v=h y v u)
    (hhp : ∀ v, v≠0→0<h (f z) v v)
    (hpull : ∀ᶠ y in 𝓝 z, ∀ u v, h (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)=g y u v) :
    MetricOverlapAt (matrixMetric g) (matrixMetric h) (coordinateMap f) (C z) where
  smooth := coordinateMap_smoothAt f z hf
  source_entries := fun j k=>(matrixMetric_smoothAt g z hg j k).differentiableAt (by simp)
  target_entries := fun j k=>by
    simpa only [coordinateMap,ContinuousLinearEquiv.symm_apply_apply] using
      (matrixMetric_smoothAt h (f z) hh j k).differentiableAt (by simp)
  source_det := (matrixMetric_posDef g z hgs hgp).det_pos.ne'
  target_det := by
    simpa only [coordinateMap,ContinuousLinearEquiv.symm_apply_apply] using
      (matrixMetric_posDef h (f z) hhs.self_of_nhds hhp).det_pos.ne'
  target_symmetric := by
    have ht : Tendsto (C).symm (𝓝 (C (f z))) (𝓝 (f z)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        ((C).symm.continuousAt (x:=C (f z))).tendsto
    have hn := ht.eventually hhs
    simp only [coordinateMap,ContinuousLinearEquiv.symm_apply_apply] at hn ⊢
    filter_upwards [hn] with q hq
    ext j k
    exact hq _ _
  pull := by
    have ht : Tendsto (C).symm (𝓝 (C z)) (𝓝 z) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        ((C).symm.continuousAt (x:=C z)).tendsto
    have hn := ht.eventually hpull
    filter_upwards [hn] with q hq
    apply (tensorMatrix_covariant _ _ _ ?_).symm
    intro u v
    change h ((C).symm (coordinateMap f q))
      ((C).symm (fderiv ℝ (coordinateMap f) q u))
      ((C).symm (fderiv ℝ (coordinateMap f) q v))=g ((C).symm q) ((C).symm u) ((C).symm v)
    rw [coordinateMap_fderiv]
    simp only [coordinateMap,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    exact hq _ _

theorem coefficient_pullback (g h : E→E→L[ℝ] E→L[ℝ] ℝ) (f : E→E) (z : E)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (hh : ContDiffAt ℝ ∞ h (f z))
    (hgs : ∀ u v, g z u v=g z v u) (hgp : ∀ v, v≠0→0<g z v v)
    (hhs : ∀ᶠ y in 𝓝 (f z), ∀ u v, h y u v=h y v u)
    (hhp : ∀ v, v≠0→0<h (f z) v v)
    (hpull : ∀ᶠ y in 𝓝 z, ∀ u v, h (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)=g y u v)
    (v w : E) :
    fderiv ℝ f z (coefficient g z v w)=fderiv ℝ (fderiv ℝ f) z v w+
      coefficient h (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) := by
  have h := coordinateLC_change (actualOverlap g h f z hf hg hh hgs hgp hhs hhp hpull) (C v) (C w)
  have hc : coordinateLC (matrixMetric g) (C z) (C v) (C w)=C (coefficient g z v w) := by
    rw [coefficient_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [hc,coordinateMap_fderiv_apply,coordinateMap_hessian f z hf,
    coordinateMap_fderiv_apply,coordinateMap_fderiv_apply] at h
  apply (C).injective
  simpa only [coefficient_apply,coordinateMap,ContinuousLinearEquiv.map_add,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply] using h

universe u
variable {X : Type u} [TopologicalSpace X] (A : NativeAtlasData X) (g : NativeMetricData A)
theorem coefficient_native (i : A.Chart) : coefficient (g.tensor i)=nativeLC A g i := rfl

#print axioms coefficient_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043EuclideanMetricPullback
