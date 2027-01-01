import KnotHolonomy.P002I02.MetricChristoffelIntrinsic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The tangent coefficient law of the Christoffel symbols constructed from
the same native metric. The only coordinate law used below is the original
native metric pullback identity. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff

namespace KnotHolonomy.P002I02
open ContractRevision20261117.SourceForward0306
open ContractRevision20261117.SourceForward0306.NativeFiniteJets

universe u
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}

/-- The derivative of the literal arrow Jacobian is symmetric because that
Jacobian is the actual derivative of the smooth original arrow. -/
theorem nativeArrowJacobian_derivative_symmetric
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a) (u v : A.Model) :
    (fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) v =
      (fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x v) u := by
  have he : (fun y => (A.derivative a y).toContinuousLinearMap) =ᶠ[𝓝 x]
      fderiv ℝ (A.arrow a) := by
    filter_upwards [(A.arrowDomain_open a).mem_nhds hx] with y hy
    exact nativeArrowJacobian_eq_fderiv a y hy
  rw [he.fderiv_eq]
  exact (((A.arrow_smooth a x hx).contDiffAt
    ((A.arrowDomain_open a).mem_nhds hx)).isSymmSndFDerivAt (by simp)) u v

variable (g : NativeMetricData A)

/-- Differentiate the actual metric pullback; both moving Jacobian slots
appear explicitly. -/
theorem nativeMetricArrow_differentiated
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a) (u v w : A.Model) :
    (fderiv ℝ (g.tensor (A.sourceChart a)) x u) v w =
      (fderiv ℝ (g.tensor (A.targetChart a)) (A.arrow a x) (A.derivative a x u))
          (A.derivative a x v) (A.derivative a x w) +
        g.tensor (A.targetChart a) (A.arrow a x)
          ((fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) v)
          (A.derivative a x w) +
        g.tensor (A.targetChart a) (A.arrow a x) (A.derivative a x v)
          ((fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) w) := by
  have hφ : DifferentiableAt ℝ (A.arrow a) x :=
    ((A.arrow_smooth a x hx).contDiffAt
      ((A.arrowDomain_open a).mem_nhds hx)).differentiableAt (by simp)
  have hJ : DifferentiableAt ℝ
      (fun y => (A.derivative a y).toContinuousLinearMap) x :=
    ((nativeArrowJacobian_smooth a x hx).contDiffAt
      ((A.arrowDomain_open a).mem_nhds hx)).differentiableAt (by simp)
  have hgt : DifferentiableAt ℝ (g.tensor (A.targetChart a)) (A.arrow a x) :=
    ((g.smooth (A.targetChart a) (A.arrow a x) (A.arrow_mem a x hx)).contDiffAt
      ((A.domain_open _).mem_nhds (A.arrow_mem a x hx))).differentiableAt (by simp)
  have hgs : DifferentiableAt ℝ (g.tensor (A.sourceChart a)) x :=
    ((g.smooth (A.sourceChart a) x (A.arrowDomain_subset a hx)).contDiffAt
      ((A.domain_open _).mem_nhds (A.arrowDomain_subset a hx))).differentiableAt (by simp)
  have hl := congrArg (fun L : A.Model →L[ℝ] ℝ => L u)
    ((((hgt.hasFDerivAt.comp x hφ.hasFDerivAt).clm_apply
      (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const v x))).clm_apply
        (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const w x))).fderiv)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearEquiv.coe_coe] at hl
  rw [← nativeArrowJacobian_eq_fderiv a x hx] at hl
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe] at hl
  have hr := congrArg (fun L : A.Model →L[ℝ] ℝ => L u)
    ((hgs.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
      (hasFDerivAt_const w x)).fderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] at hr
  have he :
      (fun y => g.tensor (A.targetChart a) (A.arrow a y)
        (A.derivative a y v) (A.derivative a y w)) =ᶠ[𝓝 x]
      (fun y => g.tensor (A.sourceChart a) y v w) := by
    filter_upwards [(A.arrowDomain_open a).mem_nhds hx] with y hy
    exact g.arrow_covariant a y hy v w
  have hd := congrArg (fun L : A.Model →L[ℝ] ℝ => L u) he.fderiv_eq
  rw [hl, hr] at hd
  rw [← hd]
  ring

/-- The Christoffel field of the same native metric satisfies the genuine
tangent connection law on every actual native arrow. -/
theorem metricChristoffel_arrow
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a) (u v : A.Model) :
    (fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) v +
      metricChristoffel g (A.targetChart a) (A.arrow a x)
        (A.derivative a x u) (A.derivative a x v) =
      A.derivative a x (metricChristoffel g (A.sourceChart a) x u v) := by
  apply nativeMetric_eq_of_pairing g (A.targetChart a) (A.arrow a x) (A.arrow_mem a x hx)
  intro z
  obtain ⟨w, rfl⟩ := (A.derivative a x).surjective z
  simp only [map_add, add_apply]
  rw [metricChristoffel_Koszul g (A.targetChart a) (A.arrow a x) (A.arrow_mem a x hx),
    g.arrow_covariant a x hx,
    metricChristoffel_Koszul g (A.sourceChart a) x (A.arrowDomain_subset a hx)]
  rw [nativeMetricArrow_differentiated g a x hx u v w,
    nativeMetricArrow_differentiated g a x hx v u w,
    nativeMetricArrow_differentiated g a x hx w u v]
  rw [nativeArrowJacobian_derivative_symmetric a x hx v u,
    nativeArrowJacobian_derivative_symmetric a x hx w u,
    nativeArrowJacobian_derivative_symmetric a x hx w v]
  rw [g.symmetric (A.targetChart a) (A.arrow a x) (A.arrow_mem a x hx)
    (A.derivative a x v)
    ((fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u) w)]
  ring

/-- Adapter for a local colour connection whose tangent coefficient has been
identified with this metric's formula on the original chart domains. -/
theorem metricChristoffel_primitiveTangentArrowLaw
    {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)]
    (C : LocalConnectionCoefficients A V)
    (hΓ : ∀ i x, x ∈ A.domain i → C.christoffel i x = metricChristoffel g i x) :
    PrimitiveTangentArrowLaw C := by
  intro a x hx u v
  rw [hΓ (A.targetChart a) (A.arrow a x) (A.arrow_mem a x hx),
    hΓ (A.sourceChart a) x (A.arrowDomain_subset a hx)]
  exact metricChristoffel_arrow g a x hx u v

#print axioms nativeArrowJacobian_derivative_symmetric
#print axioms nativeMetricArrow_differentiated
#print axioms metricChristoffel_arrow
#print axioms metricChristoffel_primitiveTangentArrowLaw

end KnotHolonomy.P002I02
