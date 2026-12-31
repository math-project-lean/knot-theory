import KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedAxisIntegralsKeepTheirActualOrientedChartValues

def ExpectedWholeB2675 : Prop :=
  let E2 := EuclideanSpace ℝ (Fin 2)
  let OneForm := Fin 2 → E2 → ℂ
  let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
  let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
  let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
  let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
  let E1 := EuclideanSpace ℝ (Fin 1)
  let b := fun i : Fin 1 => (EuclideanSpace.single i (1 : ℝ) : E1)
  let density := fun (A B : OneForm) (x : E2) => firstChern (curv A x - curv B x)
  let rel := fun (A B : OneForm) (x : E2) (v : E2) =>
    firstChern (∑ i : Fin 2, (v i) • (A i x - B i x))
  ∀ (O V : Set E2) (q : E2 → E2) (A B : OneForm) (g : E2 → Circle) (χ : E2 → ℝ),
    IsOpen O → IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
    ContDiffOn ℝ ∞ (fun x => (g x : ℂ)) O → ContDiffOn ℝ ∞ χ V →
    let pull := fun (C : OneForm) (i : Fin 2) (x : E2) =>
      ∑ j : Fin 2, (fderiv ℝ q x (e i)) j • C j (q x)
    let transform := fun (C : OneForm) (i : Fin 2) (x : E2) =>
      (g x : ℂ) * pull C i x * (g x : ℂ)⁻¹ -
        d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹
    let A' := transform A
    let B' := transform B
    (∀ x ∈ O, density A' B' x = LinearMap.det (fderiv ℝ q x).toLinearMap * density A B (q x)) ∧
    (∀ x ∈ O, ∀ v : E2,
      χ (q x) * rel A' B' x v = χ (q x) * rel A B (q x) (fderiv ℝ q x v)) ∧
    (∀ (D : Set E2) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
      (sign = 1 ∨ sign = -1) →
      (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
      (∫ x in D, χ (q x) * density A' B' x) =
        sign * (∫ y in q '' D, χ y * density A B y)) ∧
    ∀ (U W : Set E1) (src dst : E1 → E2) (ψ : E1 → E1),
      IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
      ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
      EqOn (q ∘ src) (dst ∘ ψ) U →
      let left := fun z : E1 => χ (q (src z)) * rel A' B' (src z) (fderiv ℝ src z (b 0))
      let right := fun z : E1 => χ (dst z) * rel A B (dst z) (fderiv ℝ dst z (b 0))
      (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
      ∀ (D : Set E1) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
        (sign = 1 ∨ sign = -1) →
        (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
        (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)

set_option Elab.async false

open scoped _root_.Topology
open MeasureTheory.Measure
open private E2 OneForm basisVector directional curvature firstChern chernMap chernMap_apply
  derivative_at SmoothOn from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes
open OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes
  (the_same_ordered_axis_line_supplies_its_actual_oriented_box_stokes)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev edgeBasis (i : Fin 1) : E1 := EuclideanSpace.single i 1

private abbrev coordEval (i : Fin 2) : E2 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

private abbrev pullLine (q : E2 → E2) (C : OneForm) (i : Fin 2) (x : E2) : ℂ :=
  ∑ j : Fin 2, (fderiv ℝ q x (basisVector i)) j • C j (q x)

private abbrev chartGauge (q : E2 → E2) (g : E2 → Circle) (C : OneForm) (i : Fin 2) (x : E2) : ℂ :=
  (g x : ℂ) * pullLine q C i x * (g x : ℂ)⁻¹ -
    directional i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹

private abbrev relativeLine (A B : OneForm) : OneForm := fun i x => A i x - B i x

private abbrev density (A B : OneForm) (x : E2) : ℝ :=
  firstChern (curvature A x - curvature B x)

private abbrev relativeRead (A B : OneForm) (x v : E2) : ℝ :=
  firstChern (∑ i : Fin 2, (v i) • (A i x - B i x))

private def normalizedRow (C : OneForm) (x : E2) : E2 →L[ℝ] ℝ :=
  ∑ i : Fin 2, (ContinuousLinearMap.smulRightL ℝ E2 ℝ (coordEval i)) (chernMap (C i x))

private def normalizedForm (C : OneForm) (x : E2) : E2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (normalizedRow C x)

private theorem normalizedRow_apply (C : OneForm) (x v : E2) :
    normalizedRow C x v = firstChern (∑ i : Fin 2, v i • C i x) := by
  rw [← chernMap_apply, _root_.map_sum]
  unfold normalizedRow
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (v i) • chernMap (C i x) = chernMap ((v i) • C i x)
  exact (chernMap.map_smul (v i) (C i x)).symm

private theorem normalizedRow_basis (C : OneForm) (x : E2) (i : Fin 2) :
    normalizedRow C x (basisVector i) = firstChern (C i x) := by
  rw [normalizedRow_apply]
  congr 1
  simp [basisVector]

private theorem normalizedForm_smooth {O : Set E2} {C : OneForm} (hC : SmoothOn C O) :
    ContDiffOn ℝ ∞ (normalizedForm C) O := by
  have hRow : ContDiffOn ℝ ∞ (normalizedRow C) O := by
    unfold normalizedRow
    apply ContDiffOn.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ E2 ℝ (coordEval i)).contDiff.comp_contDiffOn
      (chernMap.contDiff.comp_contDiffOn (hC i))
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hRow

private theorem extDeriv_normalizedForm {O : Set E2} {C : OneForm}
    (hO : IsOpen O) (hC : SmoothOn C O) {x : E2} (hx : x ∈ O) :
    extDeriv (normalizedForm C) x basisVector = firstChern (curvature C x) := by
  have hForm : DifferentiableAt ℝ (normalizedForm C) x :=
    ((normalizedForm_smooth hC).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have h0 : (0 : Fin 2).removeNth basisVector = fun _ : Fin 1 => basisVector 1 := by
    funext i
    fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth basisVector = fun _ : Fin 1 => basisVector 0 := by
    funext i
    fin_cases i; rfl
  have hBasis (i : Fin 2) :
      (fun y => normalizedForm C y (fun _ => basisVector i)) = fun y => chernMap (C i y) := by
    funext y
    exact (normalizedRow_basis C y i).trans (chernMap_apply _).symm
  have hDeriv (i j : Fin 2) :
      fderiv ℝ (fun y => chernMap (C j y)) x (basisVector i) =
        chernMap (directional i (C j) x) := by
    exact congrArg (fun l : E2 →L[ℝ] ℝ => l (basisVector i))
      (chernMap.hasFDerivAt.comp x (derivative_at hO (hC j) hx).hasFDerivAt).fderiv
  rw [extDeriv_apply hForm, Fin.sum_univ_two, h0, h1, hBasis 1, hBasis 0, hDeriv, hDeriv]
  have hNorm : chernMap (directional 0 (C 1) x) - chernMap (directional 1 (C 0) x) =
      firstChern (curvature C x) :=
    (chernMap.map_sub _ _).symm.trans (chernMap_apply _)
  simpa [← sub_eq_add_neg] using hNorm

private theorem same_two_form_determinant (form : E2 [⋀^Fin 2]→L[ℝ] ℝ) (L : E2 →L[ℝ] E2) :
    form (fun i => L (basisVector i)) = LinearMap.det L.toLinearMap * form basisVector := by
  let e := PiLp.basisFun 2 ℝ (Fin 2)
  have he : (e : Fin 2 → E2) = basisVector := by
    funext i
    exact PiLp.basisFun_apply 2 ℝ (Fin 2) i
  rw [← he]
  let w := form.toAlternatingMap
  change w (L.toLinearMap ∘ e) = _ * w e
  calc
    _ = w e * e.det (L.toLinearMap ∘ e) :=
      congrArg (fun f : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ => f (L.toLinearMap ∘ e)) (w.eq_smul_basis_det e)
    _ = _ := by rw [e.det_comp, e.det_self, mul_one, mul_comm]

private theorem one_dim_det_basis (L : E1 →L[ℝ] E1) :
    L (edgeBasis 0) = LinearMap.det L.toLinearMap • edgeBasis 0 := by
  let e := PiLp.basisFun 2 ℝ (Fin 1)
  have he : e 0 = edgeBasis 0 := PiLp.basisFun_apply 2 ℝ (Fin 1) 0
  rw [← he, ← LinearMap.det_toMatrix e, Matrix.det_fin_one, LinearMap.toMatrix_apply]
  change L (e 0) = e.repr (L (e 0)) 0 • e 0
  have h := (e.sum_repr (L (e 0))).symm
  rw [Fin.sum_univ_one] at h
  exact h

private theorem gauge_difference (q : E2 → E2) (g : E2 → Circle)
    (A B : OneForm) (i : Fin 2) (x : E2) :
    chartGauge q g A i x - chartGauge q g B i x =
      pullLine q (relativeLine A B) i x := by
  have h (z : ℂ) : (g x : ℂ) * z * (g x : ℂ)⁻¹ = z := by
    rw [mul_comm (g x : ℂ) z, mul_assoc, mul_inv_cancel₀ (g x).coe_ne_zero, mul_one]
  unfold chartGauge
  rw [sub_sub_sub_cancel_right, h, h]
  simp only [pullLine, relativeLine, smul_sub, Finset.sum_sub_distrib]

private theorem gauge_smooth {O V : Set E2} {q : E2 → E2} {g : E2 → Circle} {C : OneForm}
    (hO : IsOpen O) (hmap : MapsTo q O V) (hq : ContDiffOn ℝ ∞ q O) (hC : SmoothOn C V)
    (hg : ContDiffOn ℝ ∞ (fun x => (g x : ℂ)) O) :
    SmoothOn (chartGauge q g C) O := by
  intro i
  have hpull : ContDiffOn ℝ ∞ (pullLine q C i) O := by
    unfold pullLine
    apply ContDiffOn.sum
    intro j _
    have hCoeff : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ q x (basisVector i)) j) O :=
      (coordEval j).contDiff.comp_contDiffOn
        ((hq.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply contDiffOn_const)
    exact hCoeff.smul ((hC j).comp hq hmap)
  have hinv : ContDiffOn ℝ ∞ (fun x => (g x : ℂ)⁻¹) O :=
    hg.inv (fun x _ => (g x).coe_ne_zero)
  have hDg : ContDiffOn ℝ ∞ (directional i (fun x => (g x : ℂ))) O :=
    (hg.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply contDiffOn_const
  exact ((hg.mul hpull).mul hinv).sub (hDg.mul hinv)

private theorem same_pullback_row (q : E2 → E2) (g : E2 → Circle) (A B : OneForm) (x : E2) :
    normalizedRow (relativeLine (chartGauge q g A) (chartGauge q g B)) x =
      (normalizedRow (relativeLine A B) (q x)).comp (fderiv ℝ q x) := by
  apply ContinuousLinearMap.coe_injective
  apply (PiLp.basisFun 2 ℝ (Fin 2)).ext
  intro i
  change normalizedRow (relativeLine (chartGauge q g A) (chartGauge q g B)) x
      (PiLp.basisFun 2 ℝ (Fin 2) i) =
    normalizedRow (relativeLine A B) (q x) (fderiv ℝ q x (PiLp.basisFun 2 ℝ (Fin 2) i))
  rw [PiLp.basisFun_apply]
  change normalizedRow (relativeLine (chartGauge q g A) (chartGauge q g B)) x
      (basisVector i) =
    normalizedRow (relativeLine A B) (q x) (fderiv ℝ q x (basisVector i))
  rw [normalizedRow_basis, normalizedRow_apply]
  exact congrArg firstChern (gauge_difference q g A B i x)

private theorem same_pullback_form (q : E2 → E2) (g : E2 → Circle) (A B : OneForm) (x : E2) :
    normalizedForm (relativeLine (chartGauge q g A) (chartGauge q g B)) x =
      (normalizedForm (relativeLine A B) (q x)).compContinuousLinearMap (fderiv ℝ q x) := by
  ext v
  exact congrArg (fun L : E2 →L[ℝ] ℝ => L (v 0)) (same_pullback_row q g A B x)

private theorem signed_chart_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {O D : Set E} {q : E → E}
    (hO : IsOpen O) (hq : ContDiffOn ℝ ∞ q O)
    (F G : E → ℝ) (sign : ℝ) (hD : MeasurableSet D) (hDO : D ⊆ O) (hinj : InjOn q D)
    (hSign : sign = 1 ∨ sign = -1)
    (hOrient : ∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap)
    (hRead : ∀ x ∈ O, F x = LinearMap.det (fderiv ℝ q x).toLinearMap * G (q x)) :
    (∫ x in D, F x ∂μ) = sign * (∫ y in q '' D, G y ∂μ) := by
  have hDerivative (x) (hx : x ∈ D) :
      HasFDerivWithinAt q (fderiv ℝ q x) D x :=
    ((hq.contDiffAt (hO.mem_nhds (hDO hx))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hSub := integral_image_eq_integral_abs_det_fderiv_smul μ hD hDerivative hinj G
  have hAbs (x) (hx : x ∈ D) : LinearMap.det (fderiv ℝ q x).toLinearMap =
      sign * |LinearMap.det (fderiv ℝ q x).toLinearMap| := by
    obtain hs | hs := hSign
    · have hpos : 0 ≤ LinearMap.det (fderiv ℝ q x).toLinearMap := by simpa [hs] using hOrient x hx
      simp [hs, abs_of_nonneg hpos]
    · have hneg : LinearMap.det (fderiv ℝ q x).toLinearMap ≤ 0 := by simpa [hs] using hOrient x hx
      simp [hs, abs_of_nonpos hneg]
  calc
    _ = ∫ x in D, sign * (|LinearMap.det (fderiv ℝ q x).toLinearMap| • G (q x)) ∂μ := by
      apply setIntegral_congr_fun hD
      intro x hx
      rw [hRead x (hDO hx)]
      calc
        _ = (sign * |LinearMap.det (fderiv ℝ q x).toLinearMap|) * G (q x) :=
          congrArg (fun r : ℝ => r * G (q x)) (hAbs x hx)
        _ = _ := by simp only [smul_eq_mul, mul_assoc]
    _ = sign * (∫ x in D, |LinearMap.det (fderiv ℝ q x).toLinearMap| • G (q x) ∂μ) :=
      integral_const_mul sign _
    _ = _ := congrArg (fun v : ℝ => sign * v) hSub.symm

private theorem same_compositions_derivative_vector
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {src : X → Y} {q : Y → Z} {ψ : X → X} {dst : X → Z} {z : X}
    (hSrc : DifferentiableAt ℝ src z) (hq : DifferentiableAt ℝ q (src z))
    (hψ : DifferentiableAt ℝ ψ z) (hDst : DifferentiableAt ℝ dst (ψ z))
    (hGerm : (q ∘ src) =ᶠ[𝓝 z] dst ∘ ψ) (v : X) :
    fderiv ℝ q (src z) (fderiv ℝ src z v) =
      fderiv ℝ dst (ψ z) (fderiv ℝ ψ z v) := by
  let eval := fun L : X →L[ℝ] Z => L v
  calc
    _ = fderiv ℝ (q ∘ src) z v := (congrArg eval (fderiv_comp z hq hSrc)).symm
    _ = fderiv ℝ (dst ∘ ψ) z v := congrArg eval (hGerm.fderiv_eq (𝕜 := ℝ))
    _ = _ := congrArg eval (fderiv_comp z hDst hψ)

private theorem edge_read_determinant (F : E2 →L[ℝ] ℝ) (K : E1 →L[ℝ] E2)
    (L : E1 →L[ℝ] E1) (c : ℝ) :
    c * F (K (L (edgeBasis 0))) = LinearMap.det L.toLinearMap * (c * F (K (edgeBasis 0))) := by
  rw [one_dim_det_basis L]
  change c * (F.comp K) (LinearMap.det L.toLinearMap • edgeBasis 0) = _
  rw [map_smul, smul_eq_mul]
  change c * (LinearMap.det L.toLinearMap * F (K (edgeBasis 0))) = _
  ring

set_option maxHeartbeats 1000000 in
private theorem same_boundary_chart_derivative {O : Set E2} {q : E2 → E2}
    {A B A' B' : OneForm} {χ : E2 → ℝ}
    {U W : Set E1} {src dst : E1 → E2} {ψ : E1 → E1}
    (hO : IsOpen O) (hU : IsOpen U) (hW : IsOpen W) (hSrcMap : MapsTo src U O)
    (hψMap : MapsTo ψ U W) (hq : ContDiffOn ℝ ∞ q O)
    (hSrc : ContDiffOn ℝ ∞ src U) (hDst : ContDiffOn ℝ ∞ dst W) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hEq : EqOn (q ∘ src) (dst ∘ ψ) U)
    (hRel : ∀ x ∈ O, ∀ v : E2,
      χ (q x) * relativeRead A' B' x v = χ (q x) * relativeRead A B (q x) (fderiv ℝ q x v)) :
    ∀ z ∈ U,
      χ (q (src z)) * relativeRead A' B' (src z) (fderiv ℝ src z (edgeBasis 0)) =
        LinearMap.det (fderiv ℝ ψ z).toLinearMap *
          (χ (dst (ψ z)) * relativeRead A B (dst (ψ z)) (fderiv ℝ dst (ψ z) (edgeBasis 0))) := by
  intro z hz
  have hGerm : (q ∘ src) =ᶠ[𝓝 z] dst ∘ ψ := by
    filter_upwards [hU.mem_nhds hz] with t ht
    exact hEq ht
  have hsAt : DifferentiableAt ℝ src z :=
    (hSrc.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz)
  have hqAt : DifferentiableAt ℝ q (src z) :=
    (hq.differentiableOn (by simp) (src z) (hSrcMap hz)).differentiableAt (hO.mem_nhds (hSrcMap hz))
  have hdAt : DifferentiableAt ℝ dst (ψ z) :=
    (hDst.differentiableOn (by simp) (ψ z) (hψMap hz)).differentiableAt (hW.mem_nhds (hψMap hz))
  have hψAt : DifferentiableAt ℝ ψ z :=
    (hψ.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz)
  have hVector : fderiv ℝ q (src z) (fderiv ℝ src z (edgeBasis 0)) =
      fderiv ℝ dst (ψ z) (fderiv ℝ ψ z (edgeBasis 0)) :=
    same_compositions_derivative_vector hsAt hqAt hψAt hdAt hGerm (edgeBasis 0)
  have hPoint : q (src z) = dst (ψ z) := @hEq z hz
  have hPair :
      (q (src z), fderiv ℝ q (src z) (fderiv ℝ src z (edgeBasis 0))) =
        (dst (ψ z), fderiv ℝ dst (ψ z) (fderiv ℝ ψ z (edgeBasis 0))) := by
    apply Prod.ext
    · exact hPoint
    · exact hVector
  have hRead (v : E2) : relativeRead A B (dst (ψ z)) v =
      normalizedRow (relativeLine A B) (dst (ψ z)) v :=
    (normalizedRow_apply (relativeLine A B) (dst (ψ z)) v).symm
  calc
    _ = χ (q (src z)) * relativeRead A B (q (src z))
        (fderiv ℝ q (src z) (fderiv ℝ src z (edgeBasis 0))) :=
      hRel (src z) (hSrcMap hz) (fderiv ℝ src z (edgeBasis 0))
    _ = χ (dst (ψ z)) * relativeRead A B (dst (ψ z))
        (fderiv ℝ dst (ψ z) (fderiv ℝ ψ z (edgeBasis 0))) :=
      congrArg (fun p : E2 × E2 => χ p.1 * relativeRead A B p.1 p.2) hPair
    _ = _ := by
      let R := normalizedRow (relativeLine A B) (dst (ψ z))
      let D := fderiv ℝ dst (ψ z)
      let L := fderiv ℝ ψ z
      let c := χ (dst (ψ z))
      calc
        _ = c * R (D (L (edgeBasis 0))) := congrArg (fun t : ℝ => c * t) (hRead (D (L (edgeBasis 0))))
        _ = LinearMap.det L.toLinearMap * (c * R (D (edgeBasis 0))) := edge_read_determinant R D L c
        _ = _ := congrArg (fun t : ℝ => LinearMap.det L.toLinearMap * (c * t)) (hRead (D (edgeBasis 0))).symm

set_option maxHeartbeats 1000000 in
theorem the_same_weighted_axis_integrals_keep_their_actual_oriented_chart_values :
    ExpectedWholeB2675 := by
  dsimp only [ExpectedWholeB2675]
  intro O V q A B g χ hO hV hmap hq hAB hg _hχ
  let A' := chartGauge q g A
  let B' := chartGauge q g B
  let F := relativeLine A B
  let F' := relativeLine A' B'
  have hA : SmoothOn A V := fun i => (hAB i).1
  have hB : SmoothOn B V := fun i => (hAB i).2
  have hA' : SmoothOn A' O := gauge_smooth hO hmap hq hA hg
  have hB' : SmoothOn B' O := gauge_smooth hO hmap hq hB hg
  have hF : SmoothOn F V := fun i => (hA i).sub (hB i)
  have hF' : SmoothOn F' O := fun i => (hA' i).sub (hB' i)
  have hBase := the_same_ordered_axis_line_supplies_its_actual_oriented_box_stokes V A B hV hAB
  have hChosen := the_same_ordered_axis_line_supplies_its_actual_oriented_box_stokes O A' B' hO
    (fun i => ⟨hA' i, hB' i⟩)
  have hDensity (x) (hx : x ∈ O) :
      density A' B' x = LinearMap.det (fderiv ℝ q x).toLinearMap * density A B (q x) := by
    have hTarget : extDeriv (normalizedForm F) (q x) basisVector = density A B (q x) := by
      rw [extDeriv_normalizedForm hV hF (hmap hx)]
      exact congrArg firstChern (hBase.1 (q x) (hmap hx))
    have hSource : extDeriv (normalizedForm F') x basisVector = density A' B' x := by
      rw [extDeriv_normalizedForm hO hF' hx]
      exact congrArg firstChern (hChosen.1 x hx)
    have hω : DifferentiableAt ℝ (normalizedForm F) (q x) :=
      ((normalizedForm_smooth hF).contDiffAt (hV.mem_nhds (hmap hx))).differentiableAt (by simp)
    have hPull := extDeriv_pullback hω (hq.contDiffAt (hO.mem_nhds hx)) (by simp)
    have hGerm : normalizedForm F' =ᶠ[𝓝 x]
        (fun z => (normalizedForm F (q z)).compContinuousLinearMap (fderiv ℝ q z)) :=
      Filter.Eventually.of_forall (same_pullback_form q g A B)
    rw [← hSource, hGerm.extDeriv_eq, hPull]
    change extDeriv (normalizedForm F) (q x) (fun i => fderiv ℝ q x (basisVector i)) = _
    rw [same_two_form_determinant, hTarget]
  have hRel (x : E2) (_ : x ∈ O) (v : E2) :
      χ (q x) * relativeRead A' B' x v = χ (q x) * relativeRead A B (q x) (fderiv ℝ q x v) := by
    rw [show relativeRead A' B' x v = normalizedRow F' x v from
      (normalizedRow_apply F' x v).symm,
      show relativeRead A B (q x) (fderiv ℝ q x v) =
          normalizedRow F (q x) (fderiv ℝ q x v) from (normalizedRow_apply F (q x) _).symm]
    exact congrArg (fun l : E2 →L[ℝ] ℝ => χ (q x) * l v) (same_pullback_row q g A B x)
  refine ⟨hDensity, hRel, ?_, ?_⟩
  · intro D sign hD hDO hinj hSign hOrient
    exact signed_chart_integral volume hO hq
      (fun x => χ (q x) * density A' B' x) (fun y => χ y * density A B y)
      sign hD hDO hinj hSign hOrient (fun x hx => by rw [hDensity x hx]; ring)
  · intro U W src dst ψ hU hW hSrcMap _hDstMap hψMap hSrc hDst hψ hEq
    have hBoundary := same_boundary_chart_derivative
      (q := q) (A := A) (B := B) (A' := A') (B' := B') (χ := χ)
      (src := src) (dst := dst) (ψ := ψ) hO hU hW hSrcMap hψMap hq hSrc hDst hψ hEq hRel
    refine ⟨hBoundary, ?_⟩
    intro D sign hD hDU hinj hSign hOrient
    exact signed_chart_integral volume hU hψ
      (fun z => χ (q (src z)) * relativeRead A' B' (src z) (fderiv ℝ src z (edgeBasis 0)))
      (fun z => χ (dst z) * relativeRead A B (dst z) (fderiv ℝ dst z (edgeBasis 0)))
      sign hD hDU hinj hSign hOrient hBoundary

end KnotHolonomy.ProofExecution20261113.OriginalWeightedAxisIntegralsKeepTheirActualOrientedChartValues
