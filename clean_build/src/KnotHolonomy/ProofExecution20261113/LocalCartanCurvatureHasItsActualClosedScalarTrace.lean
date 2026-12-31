import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

noncomputable section
open Set ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.LocalCartanCurvatureHasItsActualClosedScalarTrace

def ExpectedLocalCartanCurvatureHasItsActualClosedScalarTrace : Prop :=
  ∀ (U : Set (Model 4)), IsOpen U →
    ∀ (Γ : Model 4 → Model 4 →L[ℝ] ASDAdjoint.EndModel)
      (J : Model 4 → ASDAdjoint.EndModel),
      ContDiffOn ℝ ∞ Γ U →
      ContDiffOn ℝ ∞ J U →
      (∀ x ∈ U, ∀ v, fderiv ℝ J x v + Γ x v * J x - J x * Γ x v = 0) →
      let F := fun (x v w : Model 4) =>
        (fderiv ℝ Γ x v) w - (fderiv ℝ Γ x w) v + Γ x v * Γ x w - Γ x w * Γ x v
      let b := fun (x v w : Model 4) =>
        -(LinearMap.trace ℂ SU2Model ((J x) * F x v w).toLinearMap).re / 2
      (∀ v w, ContDiffOn ℝ ∞ (fun x => b x v w) U) ∧
      (∀ x ∈ U, ∀ u v w,
        fderiv ℝ (fun y => F y v w) x u +
          fderiv ℝ (fun y => F y w u) x v + fderiv ℝ (fun y => F y u v) x w +
          (Γ x u * F x v w - F x v w * Γ x u) +
          (Γ x v * F x w u - F x w u * Γ x v) +
          (Γ x w * F x u v - F x u v * Γ x w) = 0) ∧
      (∀ x ∈ U, ∀ u v w,
        fderiv ℝ (fun y => b y v w) x u +
          fderiv ℝ (fun y => b y w u) x v +
          fderiv ℝ (fun y => b y u v) x w = 0)


open private complexCartanCoefficient modelTrace derivative_of_evaluated_linear_coefficient
  fderiv_postcompose_linear
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

set_option backward.isDefEq.respectTransparency false

local notation "V" => Model 4
local notation "End" => ASDAdjoint.EndModel

local instance : NormedAddCommGroup (V →L[ℝ] End) := inferInstance
local instance : NormedSpace ℝ (V →L[ℝ] End) := inferInstance
local instance : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] End) := inferInstance
local instance : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] End) := inferInstance

private abbrev nativeCartanCoefficient (Γ : V → V →L[ℝ] End) (x v w : V) : End :=
  complexCartanCoefficient Γ x v w

private def scalarTraceRead : End →L[ℝ] ℝ :=
  let T : End →L[ℝ] ℂ := modelTrace
  (-(1 / 2) : ℝ) • Complex.reCLM.comp T

private theorem scalarTraceRead_apply (A : End) :
    scalarTraceRead A = -(LinearMap.trace ℂ SU2Model A.toLinearMap).re / 2 := by
  change (-(1 / 2) : ℝ) * (LinearMap.trace ℂ SU2Model A.toLinearMap).re = _
  ring

private theorem scalarTraceRead_mul_comm (A B : End) :
    scalarTraceRead (A * B) = scalarTraceRead (B * A) := by
  have h : LinearMap.trace ℂ SU2Model (A * B).toLinearMap =
      LinearMap.trace ℂ SU2Model (B * A).toLinearMap :=
    LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap
  rw [scalarTraceRead_apply, scalarTraceRead_apply, h]

/-- The Fréchet derivative of the original B1631 coefficient in three fixed directions. -/
private theorem cartanDirectionalDerivative (Γ : V → V →L[ℝ] End) (x : V)
    (hΓ : ContDiffAt ℝ ∞ Γ x) (u v w : V) :
    fderiv ℝ (fun y => nativeCartanCoefficient Γ y v w) x u =
      (fderiv ℝ (fderiv ℝ Γ) x u v) w - (fderiv ℝ (fderiv ℝ Γ) x u w) v +
      ((fderiv ℝ Γ x u) v * Γ x w + Γ x v * (fderiv ℝ Γ x u) w) -
      ((fderiv ℝ Γ x u) w * Γ x v + Γ x w * (fderiv ℝ Γ x u) v) := by
  have h₁ := hΓ.differentiableAt (by simp)
  have h₂ := (hΓ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hA (a : V) : DifferentiableAt ℝ (fun y => Γ y a) x :=
    h₁.clm_apply (differentiableAt_const a)
  have hD (a b : V) : DifferentiableAt ℝ (fun y => fderiv ℝ Γ y a b) x :=
    (h₂.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
  have ha (a : V) : fderiv ℝ (fun y => Γ y a) x u = fderiv ℝ Γ x u a :=
    derivative_of_evaluated_linear_coefficient (ContinuousLinearMap.id ℝ End) Γ x u a h₁
  have hd (a b : V) :
      fderiv ℝ (fun y => fderiv ℝ Γ y a b) x u = fderiv ℝ (fderiv ℝ Γ) x u a b :=
    derivative_of_evaluated_linear_coefficient (ContinuousLinearMap.apply ℝ End b)
      (fderiv ℝ Γ) x u a h₂
  have hF := ((((hD v w).hasFDerivAt.sub (hD w v).hasFDerivAt).add
    ((hA v).hasFDerivAt.mul' (hA w).hasFDerivAt))).sub ((hA w).hasFDerivAt.mul' (hA v).hasFDerivAt)
  have h := congrArg (fun L : V →L[ℝ] End => L u) hF.fderiv
  change fderiv ℝ (fun y => nativeCartanCoefficient Γ y v w) x u = _ at h
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, op_smul_eq_mul, ha, hd] at h
  rw [h]
  abel

private theorem cartanBianchiAt (Γ : V → V →L[ℝ] End) (x : V)
    (hΓ : ContDiffAt ℝ ∞ Γ x) (u v w : V) :
    fderiv ℝ (fun y => nativeCartanCoefficient Γ y v w) x u +
      fderiv ℝ (fun y => nativeCartanCoefficient Γ y w u) x v +
      fderiv ℝ (fun y => nativeCartanCoefficient Γ y u v) x w +
      (Γ x u * nativeCartanCoefficient Γ x v w - nativeCartanCoefficient Γ x v w * Γ x u) +
      (Γ x v * nativeCartanCoefficient Γ x w u - nativeCartanCoefficient Γ x w u * Γ x v) +
      (Γ x w * nativeCartanCoefficient Γ x u v - nativeCartanCoefficient Γ x u v * Γ x w) = 0 := by
  have hsym := hΓ.isSymmSndFDerivAt (by simp)
  have huv := congrArg (fun L : V →L[ℝ] End => L w) (hsym.eq u v)
  have hvw := congrArg (fun L : V →L[ℝ] End => L u) (hsym.eq v w)
  have hwu := congrArg (fun L : V →L[ℝ] End => L v) (hsym.eq w u)
  rw [cartanDirectionalDerivative Γ x hΓ u v w, cartanDirectionalDerivative Γ x hΓ v w u,
    cartanDirectionalDerivative Γ x hΓ w u v, huv, hvw, hwu]
  unfold nativeCartanCoefficient complexCartanCoefficient
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  noncomm_ring

private theorem cartanCoefficientSmoothOn (U : Set V) (hU : IsOpen U)
    (Γ : V → V →L[ℝ] End) (hΓ : ContDiffOn ℝ ∞ Γ U) (v w : V) :
    ContDiffOn ℝ ∞ (fun y => nativeCartanCoefficient Γ y v w) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Γ) U := hΓ.fderiv_of_isOpen hU (by simp)
  have hA (r : V) : ContDiffOn ℝ ∞ (fun y => Γ y r) U :=
    hΓ.clm_apply contDiffOn_const
  have hDA (r s : V) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ Γ y r s) U :=
    (hD.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact (((hDA v w).sub (hDA w v)).add ((hA v).mul (hA w))).sub ((hA w).mul (hA v))

/-- Parallel transport of the original J converts scalar differentiation to the curvature
covariant derivative. The final term uses cyclicity of the same complex trace. -/
private theorem scalarDirectionalDerivative
    (Γ : V → V →L[ℝ] End) (J : V → End) (x u v w : V)
    (hJ : DifferentiableAt ℝ J x)
    (hF : DifferentiableAt ℝ (fun y => nativeCartanCoefficient Γ y v w) x)
    (hparallel : fderiv ℝ J x u + Γ x u * J x - J x * Γ x u = 0) :
    fderiv ℝ (fun y => scalarTraceRead (J y * nativeCartanCoefficient Γ y v w)) x u =
      scalarTraceRead (J x * (fderiv ℝ (fun y => nativeCartanCoefficient Γ y v w) x u +
        (Γ x u * nativeCartanCoefficient Γ x v w -
          nativeCartanCoefficient Γ x v w * Γ x u))) := by
  let F := fun y => nativeCartanCoefficient Γ y v w
  change fderiv ℝ (fun y => scalarTraceRead (J y * F y)) x u = _
  have hJ' : fderiv ℝ J x u = J x * Γ x u - Γ x u * J x :=
    eq_sub_of_add_eq (sub_eq_zero.mp hparallel)
  have hprod :
      fderiv ℝ (fun y => J y * F y) x u =
        J x * fderiv ℝ F x u + fderiv ℝ J x u * F x := by
    rw [fderiv_fun_mul' hJ hF]
    rfl
  have hcyc : scalarTraceRead (Γ x u * (J x * F x)) =
      scalarTraceRead (J x * (F x * Γ x u)) := by
    rw [scalarTraceRead_mul_comm (Γ x u) (J x * F x), mul_assoc]
  change fderiv ℝ (fun y => scalarTraceRead (J y * F y)) x u =
    scalarTraceRead (J x * (fderiv ℝ F x u + (Γ x u * F x - F x * Γ x u)))
  have hJF : DifferentiableAt ℝ (fun y => J y * F y) x := hJ.mul hF
  rw [fderiv_postcompose_linear scalarTraceRead (fun y => J y * F y) x hJF,
    comp_apply, hprod, hJ']
  simp only [sub_mul, mul_add, mul_sub, mul_assoc, map_add, map_sub, hcyc]

theorem the_local_cartan_curvature_has_its_actual_closed_scalar_trace :
    ExpectedLocalCartanCurvatureHasItsActualClosedScalarTrace := by
  intro U hU Γ J hΓ hJ hparallel
  dsimp only
  have hF (v w : V) := cartanCoefficientSmoothOn U hU Γ hΓ v w
  constructor
  · intro v w
    simp only [← scalarTraceRead_apply]
    exact scalarTraceRead.contDiff.comp_contDiffOn (hJ.mul (hF v w))
  constructor
  · intro x hx u v w
    exact cartanBianchiAt Γ x (hΓ.contDiffAt (hU.mem_nhds hx)) u v w
  · intro x hx u v w
    simp only [← scalarTraceRead_apply]
    let F := nativeCartanCoefficient Γ
    have hB := cartanBianchiAt Γ x (hΓ.contDiffAt (hU.mem_nhds hx)) u v w
    let D (a b c : V) := fderiv ℝ (fun y => F y b c) x a
    let C (a b c : V) := Γ x a * F x b c - F x b c * Γ x a
    change fderiv ℝ (fun y => scalarTraceRead (J y * F y v w)) x u +
      fderiv ℝ (fun y => scalarTraceRead (J y * F y w u)) x v +
      fderiv ℝ (fun y => scalarTraceRead (J y * F y u v)) x w = 0
    have hJx := (hJ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hread (a b c : V) :
        fderiv ℝ (fun y => scalarTraceRead (J y * F y b c)) x a =
          scalarTraceRead (J x * (D a b c + C a b c)) :=
      scalarDirectionalDerivative Γ J x a b c hJx
        (((hF b c).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
        (hparallel x hx a)
    change D u v w + D v w u + D w u v + C u v w + C v w u + C w u v = 0 at hB
    have hsum : D u v w + C u v w + (D v w u + C v w u) + (D w u v + C w u v) = 0 := by
      rw [← hB]
      abel
    rw [hread u v w, hread v w u, hread w u v, ← map_add, ← map_add,
      ← mul_add, ← mul_add, hsum, mul_zero, map_zero]

end KnotHolonomy.ProofExecution20261113.LocalCartanCurvatureHasItsActualClosedScalarTrace
