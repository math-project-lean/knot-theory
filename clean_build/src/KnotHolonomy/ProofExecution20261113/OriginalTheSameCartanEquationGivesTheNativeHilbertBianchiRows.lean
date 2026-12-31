import KnotHolonomy.ProofExecution20261113.LocalCartanCurvatureHasItsActualClosedScalarTrace
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertBracket

noncomputable section

open Set Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open scoped _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 8000000

local notation "V" => Model 4
local notation "H" => HilbertSU2
local notation "E" => ASDAdjoint.EndModel

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113.LocalCartanCurvatureHasItsActualClosedScalarTrace
open private derivative_of_evaluated_linear_coefficient fderiv_postcompose_linear from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCartanEquationGivesTheNativeHilbertBianchiRows

private abbrev op : Matrix2 ≃⋆ₐ[ℂ] E := Matrix.toEuclideanCLM

private def readEnd : H →L[ℝ] E :=
  (op.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    toMatrix

private theorem faithful : Function.Injective readEnd := by
  intro a b h
  apply toActual.injective
  apply Subtype.val_injective
  change toMatrix a = toMatrix b
  exact op.injective h

private abbrev bracket (a b : H) := adjoint (toActual a) b

private theorem readBracket (a b : H) :
    readEnd (bracket a b) = readEnd a * readEnd b - readEnd b * readEnd a := by
  change op (toMatrix (adjoint (toActual a) b)) =
    op (toMatrix a) * op (toMatrix b) - op (toMatrix b) * op (toMatrix a)
  rw [adjoint_eq_bracketCoordinates, toMatrix_bracketCoordinates, map_sub, map_mul, map_mul]

private theorem skew (a b : H) : bracket a b = -bracket b a := by
  apply faithful
  rw [map_neg, readBracket, readBracket, neg_sub]

/-- Skew symmetry supplies linearity in the connection slot from the given
bounded adjoint in the field slot. -/
private def action : H →L[ℝ] H →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => adjoint (toActual a)
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro q
        change bracket (a + b) q = bracket a q + bracket b q
        rw [skew (a + b), skew a q, skew b q]
        unfold bracket
        rw [map_add, neg_add]
      map_smul' := by
        intro r a
        apply ContinuousLinearMap.ext
        intro q
        change bracket (r • a) q = r • bracket a q
        rw [skew (r • a), skew a q]
        unfold bracket
        rw [map_smul, smul_neg] }

private def curv (A : V → V →L[ℝ] H) (x u v : V) : H :=
  (fderiv ℝ A x u) v - (fderiv ℝ A x v) u + bracket (A x u) (A x v)

private def covCurv (A : V → V →L[ℝ] H) (x u v w : V) : H :=
  fderiv ℝ (fun z => curv A z v w) x u + bracket (A x u) (curv A x v w)

private theorem smoothCurv (O : Set V) (hO : IsOpen O)
    (A : V → V →L[ℝ] H) (hA : ContDiffOn ℝ ∞ A O) (u v : V) :
    ContDiffOn ℝ ∞ (fun z => curv A z u v) O := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ A) O := hA.fderiv_of_isOpen hO (by simp)
  have he (r : V) : ContDiffOn ℝ ∞ (fun z => A z r) O :=
    hA.clm_apply contDiffOn_const
  have hd' (r s : V) : ContDiffOn ℝ ∞ (fun z => fderiv ℝ A z r s) O :=
    (hd.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have ha : ContDiffOn ℝ ∞ (fun z => action (A z u)) O :=
    action.contDiff.comp_contDiffOn (he u)
  exact ((hd' u v).sub (hd' v u)).add (ha.clm_apply (he v))

private theorem curvSwap (A : V → V →L[ℝ] H) (x u v : V) :
    curv A x u v = -curv A x v u := by
  unfold curv
  rw [skew (A x u) (A x v)]
  abel

private theorem covSwap (A : V → V →L[ℝ] H) (x u v w : V)
    (hd : DifferentiableAt ℝ (fun z => curv A z w v) x) :
    covCurv A x u v w = -covCurv A x u w v := by
  have heq : (fun z => curv A z v w) = (fun z => -curv A z w v) :=
    funext fun z => curvSwap A z v w
  have hn : fderiv ℝ (fun z => -curv A z w v) x =
      -fderiv ℝ (fun z => curv A z w v) x := hd.hasFDerivAt.neg.fderiv
  unfold covCurv
  rw [heq, hn, curvSwap A x v w]
  unfold bracket
  rw [neg_apply, map_neg, neg_add]

private def connection (A : V → V →L[ℝ] H) (x : V) : V →L[ℝ] E :=
  readEnd.comp (A x)

private def cartan (Γ : V → V →L[ℝ] E) (x u v : V) : E :=
  fderiv ℝ Γ x u v - fderiv ℝ Γ x v u + Γ x u * Γ x v - Γ x v * Γ x u

private theorem smoothConnection (O : Set V)
    (A : V → V →L[ℝ] H) (hA : ContDiffOn ℝ ∞ A O) :
    ContDiffOn ℝ ∞ (connection A) O := by
  change ContDiffOn ℝ ∞ (fun z => readEnd.comp (A z)) O
  exact contDiffOn_const.clm_comp hA

private theorem readCurv (A : V → V →L[ℝ] H) (x : V)
    (hd : DifferentiableAt ℝ A x) (u v : V) :
    readEnd (curv A x u v) =
      fderiv ℝ (fun z => connection A z v) x u -
      fderiv ℝ (fun z => connection A z u) x v +
      connection A x u * connection A x v - connection A x v * connection A x u := by
  have h (r s : V) : fderiv ℝ (fun z => connection A z s) x r =
      readEnd (fderiv ℝ A x r s) :=
    derivative_of_evaluated_linear_coefficient readEnd A x r s hd
  rw [h, h, curv, map_add, map_sub, readBracket, ← add_sub_assoc]
  rfl

private theorem readCartan (A : V → V →L[ℝ] H) (x : V)
    (hd : DifferentiableAt ℝ A x) (u v : V) :
    readEnd (curv A x u v) = cartan (connection A) x u v := by
  let P : (V →L[ℝ] H) →L[ℝ] (V →L[ℝ] E) := ContinuousLinearMap.compL ℝ V H E readEnd
  have h : fderiv ℝ (connection A) x = P.comp (fderiv ℝ A x) :=
    fderiv_postcompose_linear («V» := V →L[ℝ] H) (W := V →L[ℝ] E) P A x hd
  rw [cartan, h, curv, map_add, map_sub, readBracket, ← add_sub_assoc]
  rfl

/-- Equality is only used on the original open set. In particular there is
no regularity assumption on any extension through its boundary. -/
private theorem readDerivative (O : Set V) (hO : IsOpen O)
    (A : V → V →L[ℝ] H) (hA : ContDiffOn ℝ ∞ A O)
    (x : V) (hx : x ∈ O) (u v w : V) :
    readEnd (fderiv ℝ (fun z => curv A z v w) x u) =
      fderiv ℝ (fun z => cartan (connection A) z v w) x u := by
  have he : (fun z => readEnd (curv A z v w)) =ᶠ[𝓝 x]
      (fun z => cartan (connection A) z v w) := by
    filter_upwards [hO.mem_nhds hx] with z hz
    exact readCartan A z ((hA.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) v w
  have hd := ((smoothCurv O hO A hA v w).contDiffAt
    (hO.mem_nhds hx)).differentiableAt (by simp)
  rw [← he.fderiv_eq (𝕜 := ℝ),
    fderiv_postcompose_linear readEnd (fun z => curv A z v w) x hd]
  rfl

private theorem readCovCurv (O : Set V) (hO : IsOpen O)
    (A : V → V →L[ℝ] H) (hA : ContDiffOn ℝ ∞ A O)
    (x : V) (hx : x ∈ O) (u v w : V) :
    readEnd (covCurv A x u v w) =
      fderiv ℝ (fun z => cartan (connection A) z v w) x u +
        (connection A x u * cartan (connection A) x v w -
          cartan (connection A) x v w * connection A x u) := by
  have hd := (hA.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  rw [covCurv, map_add, readDerivative O hO A hA x hx, readBracket, readCartan A x hd]
  rfl

/-- The parallel zero endomorphism discharges the trace hypotheses. Only
the endomorphism-valued component of the Cartan theorem enters this row. -/
private theorem operatorCycle (O : Set V) (hO : IsOpen O)
    (Γ : V → V →L[ℝ] E) (hΓ : ContDiffOn ℝ ∞ Γ O)
    (x : V) (hx : x ∈ O) (u v w : V) :
    let d := fun (a b c : V) => fderiv ℝ (fun z => cartan Γ z b c) x a
    let c := fun (a b e : V) => Γ x a * cartan Γ x b e - cartan Γ x b e * Γ x a
    d u v w + c u v w + (d v w u + c v w u) + (d w u v + c w u v) = 0 := by
  intro d c
  let J : V → E := fun _ => 0
  have hJ : ContDiffOn ℝ ∞ J O := contDiffOn_const
  have hp : ∀ z ∈ O, ∀ a, fderiv ℝ J z a + Γ z a * J z - J z * Γ z a = 0 := by
    intro z _ a
    simp [J]
  have h := (the_local_cartan_curvature_has_its_actual_closed_scalar_trace
    O hO Γ J hΓ hJ hp).2.1 x hx u v w
  change d u v w + d v w u + d w u v + c u v w + c v w u + c w u v = 0 at h
  rw [← h]
  abel

private theorem hilbertCycle (O : Set V) (hO : IsOpen O)
    (A : V → V →L[ℝ] H) (hA : ContDiffOn ℝ ∞ A O)
    (x : V) (hx : x ∈ O) (u v w : V) :
    covCurv A x u v w + covCurv A x v w u + covCurv A x w u v = 0 := by
  apply faithful
  rw [map_add, map_add, map_zero, readCovCurv O hO A hA x hx u v w,
    readCovCurv O hO A hA x hx v w u, readCovCurv O hO A hA x hx w u v]
  exact operatorCycle O hO (connection A) (smoothConnection O A hA) x hx u v w

private theorem timeRow (O : Set V) (hO : IsOpen O)
    (A : V → V →L[ℝ] H) (hA : ContDiffOn ℝ ∞ A O)
    (x : V) (hx : x ∈ O) (t i j : V) :
    covCurv A x t i j = covCurv A x i t j - covCurv A x j t i := by
  have hd := ((smoothCurv O hO A hA t j).contDiffAt
    (hO.mem_nhds hx)).differentiableAt (by simp)
  have hc := hilbertCycle O hO A hA x hx t i j
  rw [covSwap A x i j t hd] at hc
  calc
    _ = (covCurv A x t i j + -covCurv A x i t j + covCurv A x j t i) +
        (covCurv A x i t j - covCurv A x j t i) := by abel
    _ = _ := by rw [hc, zero_add]

theorem the_same_cartan_equation_gives_the_native_hilbert_bianchi_rows :
    ∀ (O : Set V), IsOpen O →
    ∀ (A : V → V →L[ℝ] H), ContDiffOn ℝ ∞ A O →
    let C := fun (a b : H) => adjoint (toActual a) b
    let F := fun (x u v : V) =>
      (fderiv ℝ A x u) v - (fderiv ℝ A x v) u + C (A x u) (A x v)
    let L := fun q : H =>
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (toMatrix q) : E)
    let Γ := fun (x v : V) => L (A x v)
    let D := fun (x u v w : V) =>
      fderiv ℝ (fun z => F z v w) x u + C (A x u) (F x v w)
    (∀ u v, ContDiffOn ℝ ∞ (fun x => F x u v) O) ∧
    (∀ x u v, F x u v = -F x v u) ∧
    (∀ x ∈ O, ∀ u v, L (F x u v) =
      fderiv ℝ (fun z => Γ z v) x u - fderiv ℝ (fun z => Γ z u) x v +
        Γ x u * Γ x v - Γ x v * Γ x u) ∧
    (∀ x ∈ O, ∀ u v w, D x u v w + D x v w u + D x w u v = 0) ∧
    ∀ x ∈ O, ∀ t i j, D x t i j = D x i t j - D x j t i := by
  intro O hO A hA C F L Γ D
  refine ⟨smoothCurv O hO A hA, curvSwap A, ?_, hilbertCycle O hO A hA,
    timeRow O hO A hA⟩
  intro x hx u v
  exact readCurv A x ((hA.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)) u v

private theorem checkedExpected :
  ∀ (O : Set V), IsOpen O →
    ∀ (A : V → V →L[ℝ] H), ContDiffOn ℝ ∞ A O →
    let C := fun (a b : H) => adjoint (toActual a) b
    let F := fun (x u v : V) =>
      (fderiv ℝ A x u) v - (fderiv ℝ A x v) u + C (A x u) (A x v)
    let L := fun q : H =>
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (toMatrix q) : E)
    let Γ := fun (x v : V) => L (A x v)
    let D := fun (x u v w : V) =>
      fderiv ℝ (fun z => F z v w) x u + C (A x u) (F x v w)
    (∀ u v, ContDiffOn ℝ ∞ (fun x => F x u v) O) ∧
    (∀ x u v, F x u v = -F x v u) ∧
    (∀ x ∈ O, ∀ u v, L (F x u v) =
      fderiv ℝ (fun z => Γ z v) x u - fderiv ℝ (fun z => Γ z u) x v +
        Γ x u * Γ x v - Γ x v * Γ x u) ∧
    (∀ x ∈ O, ∀ u v w, D x u v w + D x v w u + D x w u v = 0) ∧
    ∀ x ∈ O, ∀ t i j, D x t i j = D x i t j - D x j t i := the_same_cartan_equation_gives_the_native_hilbert_bianchi_rows

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCartanEquationGivesTheNativeHilbertBianchiRows
