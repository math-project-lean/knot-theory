import P026LCMatrixTransport
import Mathlib.LinearAlgebra.Matrix.BilinearForm

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
open GC03 GC04

variable {m : ℕ}
theorem tensorMatrix_covariant
    (B H : Coord m →L[ℝ] Coord m →L[ℝ] ℝ) (L : Coord m →L[ℝ] Coord m)
    (h : ∀ u v, H (L u) (L v) = B u v) :
    Matrix.transpose (Matrix.of fun k j => L (axisVector j) k) * tensorMatrix H *
      (Matrix.of fun k j => L (axisVector j) k) = tensorMatrix B := by
  change (LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m)) L.toLinearMap).transpose *
    LinearMap.BilinForm.toMatrix (Pi.basisFun ℝ (Fin m)) H.toBilinForm *
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m)) L.toLinearMap =
    LinearMap.BilinForm.toMatrix (Pi.basisFun ℝ (Fin m)) B.toBilinForm
  rw [← LinearMap.BilinForm.toMatrix_comp]
  congr 1
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  exact h u v

universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)

/-- Only the canonical linear equivalence between Euclidean coordinate norms
is used. No chart or physical base is changed. -/
abbrev coordinates : A.Model ≃L[ℝ] Coord A.dimension :=
  EuclideanSpace.equiv (Fin A.dimension) ℝ

variable (g : NativeMetricData A)

def coordinateTensor (i : A.Chart) (q : Coord A.dimension) :
    Coord A.dimension →L[ℝ] Coord A.dimension →L[ℝ] ℝ :=
  (g.tensor i ((coordinates A).symm q)).bilinearComp
    (coordinates A).symm.toContinuousLinearMap (coordinates A).symm.toContinuousLinearMap

def coordinateMetric (i : A.Chart) : MetricCoeff A.dimension :=
  fun q => tensorMatrix (coordinateTensor A g i q)

def coordinateArrow (a : A.Arrow) (q : Coord A.dimension) : Coord A.dimension :=
  coordinates A (A.arrow a ((coordinates A).symm q))

theorem coordinateMetric_smoothAt (i : A.Chart) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.domain i) (j k : Fin A.dimension) :
    ContDiffAt ℝ ∞ (fun y => coordinateMetric A g i y j k) q := by
  have hs := (g.smooth i).contDiffAt ((A.domain_open i).mem_nhds hq)
  exact (((hs.comp q (coordinates A).symm.contDiff.contDiffAt).clm_apply contDiffAt_const
    ).clm_apply contDiffAt_const)

theorem coordinateMetric_posDef (i : A.Chart) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.domain i) :
    (coordinateMetric A g i q).PosDef := by
  apply tensorMatrix_posDef
  · intro v w
    exact g.symmetric i _ hq _ _
  · intro v hv
    apply g.positive i _ hq
    intro he
    apply hv
    have he' := congrArg (coordinates A) he
    simpa using he'

theorem coordinateMetric_symmetric (i : A.Chart) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.domain i) :
    (coordinateMetric A g i q).transpose = coordinateMetric A g i q := by
  ext j k
  exact g.symmetric i _ hq _ _

theorem coordinateArrow_smoothAt (a : A.Arrow) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.arrowDomain a) :
    ContDiffAt ℝ ∞ (coordinateArrow A a) q := by
  exact (coordinates A).contDiff.contDiffAt.comp q
    (((A.arrow_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds hq)
      ).comp q (coordinates A).symm.contDiff.contDiffAt)

theorem coordinateArrow_fderiv (a : A.Arrow) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.arrowDomain a) :
    fderiv ℝ (coordinateArrow A a) q =
      (coordinates A).toContinuousLinearMap.comp
        ((A.derivative a ((coordinates A).symm q)).toContinuousLinearMap.comp
          (coordinates A).symm.toContinuousLinearMap) := by
  have ha := (A.arrow_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds hq)
  have he := (A.derivative_eq a ((coordinates A).symm q) hq).trans
    (fderivWithin_of_isOpen (A.arrowDomain_open a) hq)
  have hd := ((coordinates A).hasFDerivAt.comp q
    ((ha.differentiableAt (by simp)).hasFDerivAt.comp q (coordinates A).symm.hasFDerivAt)).fderiv
  change fderiv ℝ (coordinateArrow A a) q = _ at hd
  rw [← he] at hd
  exact hd

theorem coordinateMetric_arrow_covariant (a : A.Arrow) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.arrowDomain a) (v w : Coord A.dimension) :
    coordinateTensor A g (A.targetChart a) (coordinateArrow A a q)
      (fderiv ℝ (coordinateArrow A a) q v) (fderiv ℝ (coordinateArrow A a) q w) =
      coordinateTensor A g (A.sourceChart a) q v w := by
  change g.tensor (A.targetChart a) ((coordinates A).symm (coordinateArrow A a q))
      ((coordinates A).symm (fderiv ℝ (coordinateArrow A a) q v))
      ((coordinates A).symm (fderiv ℝ (coordinateArrow A a) q w)) = _
  rw [coordinateArrow_fderiv A a q hq]
  simp only [coordinateArrow,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  exact g.arrow_covariant a _ hq _ _

/-- The GC04 analytic overlap hypotheses are ALL derived from the actual
NativeMetricData and the actual arrow; none is an extra input to P026. -/
def nativeMetricOverlap (a : A.Arrow) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.arrowDomain a) :
    MetricOverlapAt (coordinateMetric A g (A.sourceChart a))
      (coordinateMetric A g (A.targetChart a)) (coordinateArrow A a) q where
  smooth := coordinateArrow_smoothAt A a q hq
  source_entries := fun j k =>
    (coordinateMetric_smoothAt A g _ q (A.arrowDomain_subset a hq) j k).differentiableAt (by simp)
  target_entries := fun j k =>
    (coordinateMetric_smoothAt A g _ (coordinateArrow A a q)
      (by simpa only [coordinateArrow,ContinuousLinearEquiv.symm_apply_apply] using A.arrow_mem a _ hq)
      j k).differentiableAt (by simp)
  source_det := (coordinateMetric_posDef A g _ q (A.arrowDomain_subset a hq)).det_pos.ne'
  target_det := (coordinateMetric_posDef A g _ (coordinateArrow A a q)
    (by simpa only [coordinateArrow,ContinuousLinearEquiv.symm_apply_apply] using A.arrow_mem a _ hq)).det_pos.ne'
  target_symmetric := by
    have ht : (coordinates A).symm (coordinateArrow A a q) ∈ A.domain (A.targetChart a) := by
      simpa only [coordinateArrow,ContinuousLinearEquiv.symm_apply_apply] using A.arrow_mem a _ hq
    have hn := (coordinates A).symm.continuousAt.preimage_mem_nhds
      ((A.domain_open (A.targetChart a)).mem_nhds ht)
    filter_upwards [hn] with y hy
    exact coordinateMetric_symmetric A g _ y hy
  pull := by
    have hn := (coordinates A).symm.continuousAt.preimage_mem_nhds
      ((A.arrowDomain_open a).mem_nhds hq)
    filter_upwards [hn] with y hy
    exact (tensorMatrix_covariant _ _ _ (coordinateMetric_arrow_covariant A g a y hy)).symm

/-- Every TRUE native arrow satisfies the full two-tangent-slot LC law for
this literal D8 metric, including through chart-axis points. -/
theorem native_coordinateLC_change (a : A.Arrow) (q : Coord A.dimension)
    (hq : (coordinates A).symm q ∈ A.arrowDomain a) (v w : Coord A.dimension) :
    fderiv ℝ (coordinateArrow A a) q
        (coordinateLC (coordinateMetric A g (A.sourceChart a)) q v w) =
      fderiv ℝ (fderiv ℝ (coordinateArrow A a)) q v w +
        coordinateLC (coordinateMetric A g (A.targetChart a)) (coordinateArrow A a q)
          (fderiv ℝ (coordinateArrow A a) q v) (fderiv ℝ (coordinateArrow A a) q w) :=
  coordinateLC_change (nativeMetricOverlap A g a q hq) v w

/-- Actual smooth LC coefficients require only the original chart-domain
smoothness of D8, not a fabricated globally positive metric extension. -/
theorem native_coordinateLC_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (coordinateLC (coordinateMetric A g i))
      ((coordinates A).symm ⁻¹' A.domain i) := by
  intro q hq
  exact (coordinateLC_smoothAt _ q (coordinateMetric_smoothAt A g i q hq)
    (coordinateMetric_posDef A g i q hq).det_pos.ne').contDiffWithinAt

#print axioms native_coordinateLC_change
#print axioms native_coordinateLC_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
end
