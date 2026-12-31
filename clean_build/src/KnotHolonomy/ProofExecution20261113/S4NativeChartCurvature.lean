import KnotHolonomy.ProofExecution20261113.S4GrassmannConnection
import KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector
import KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Matrix.Normed

noncomputable section

open Set Function Bundle Manifold Topology Filter Module
open scoped BigOperators InnerProductSpace Manifold Matrix ComplexConjugate ContDiff Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4NativeChartCurvature

abbrev E4 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.E4
abbrev E5 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.E5
abbrev S4 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.S4
abbrev H4 := KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.H4
abbrev Mat4 := KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.M

local instance : ChartedSpace Mat4 Mat4 := chartedSpaceSelf Mat4

def chartCovariant : Bool → (E4 → E4) → (E4 → H4) → E4 → H4 :=
  fun (c : Bool) (V : E4 → E4) (ψ : E4 → H4) (x : E4) =>
    fderiv ℝ ψ x (V x) +
      KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (V x))) (ψ x)

def chartCurvature : Bool → (E4 → E4) → (E4 → E4) → (E4 → H4) → E4 → H4 :=
  fun (c : Bool) (U V : E4 → E4) (ψ : E4 → H4) (x : E4) =>
    chartCovariant c U (chartCovariant c V ψ) x -
      chartCovariant c V (chartCovariant c U ψ) x -
      chartCovariant c (VectorField.lieBracket ℝ U V) ψ x

theorem chart_data_values :
chartCovariant =
  (fun (c : Bool) (V : E4 → E4) (ψ : E4 → H4) (x : E4) =>
  fderiv ℝ ψ x (V x) +
    KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (V x))) (ψ x)) ∧
chartCurvature =
  (fun (c : Bool) (U V : E4 → E4) (ψ : E4 → H4) (x : E4) =>
  chartCovariant c U (chartCovariant c V ψ) x -
    chartCovariant c V (chartCovariant c U ψ) x -
    chartCovariant c (VectorField.lieBracket ℝ U V) ψ x) := by
  exact ⟨rfl, rfl⟩

theorem actual_connection_pullback :
∀ (c : Bool) (V : E4 → E4) (ψ : S4 → H4)
  (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ ψ) (x : E4),
 chartCovariant c V (fun (y : E4) => ψ (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c y)) x =
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x)
     (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (V x)) ψ := by
  intro c V ψ hψ x
  have hs := (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap_smooth c ∞).mdifferentiableAt (x := x) (by simp)
  have hp := hψ.mdifferentiableAt (x := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (by simp)
  have h := mvfderiv_comp_apply (I' := 𝓘(ℝ, E4)) (I := 𝓡 4) x hp hs
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (V x))
  simpa [chartCovariant, KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant,
    KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent,
    mvfderiv, mfderiv_eq_fderiv, Function.comp_def] using congrArg
      (fun z => z + KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act
        (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm
          (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x)
          (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (V x)))
        (ψ (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x))) h

run_cmd do let err ← IO.getStderr; err.putStrLn "B121:PULLBACK:NOT_PASS"; err.flush

private def gammaLinear : E5 →ₗ[ℝ] Mat4 where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

private def gammaCLM : E5 →L[ℝ] Mat4 := gammaLinear.toContinuousLinearMap

private theorem gammaCLM_apply (x : E5) : gammaCLM x = S4AmbientClifford.G x := rfl


private def actLinear (m : Mat4) : H4 →ₗ[ℝ] H4 where
  toFun := S4GrassmannConnection.act m
  map_add' x y := by
    ext i
    simp [S4GrassmannConnection.act, Matrix.mulVec_add]
  map_smul' r x := by
    ext i
    simp [S4GrassmannConnection.act, Matrix.mulVec_smul, smul_eq_mul, mul_comm]

private def actCLM (m : Mat4) : H4 →L[ℝ] H4 := (actLinear m).toContinuousLinearMap

private def actionLinear : Mat4 →ₗ[ℝ] (H4 →L[ℝ] H4) where
  toFun := actCLM
  map_add' m n := by
    ext z i
    simp [actCLM, actLinear, S4GrassmannConnection.act, Matrix.add_mulVec]
  map_smul' r m := by
    ext z i
    simp [actCLM, actLinear, S4GrassmannConnection.act, Matrix.smul_mulVec, smul_eq_mul, mul_comm]

private def actionCLM : Mat4 →L[ℝ] (H4 →L[ℝ] H4) := actionLinear.toContinuousLinearMap

private theorem actionCLM_apply (m : Mat4) (z : H4) : actionCLM m z = S4GrassmannConnection.act m z := rfl


private def leftMulLinear (m : Mat4) : Mat4 →ₗ[ℝ] Mat4 where
  toFun := fun n => m * n
  map_add' x y := mul_add m x y
  map_smul' r x := by
    ext i j
    simp [Matrix.mul_apply, Finset.mul_sum, smul_eq_mul, mul_assoc, mul_left_comm]

private def leftMulCLM (m : Mat4) : Mat4 →L[ℝ] Mat4 :=
  (leftMulLinear m).toContinuousLinearMap

private def matrixMulLinear : Mat4 →ₗ[ℝ] (Mat4 →L[ℝ] Mat4) where
  toFun := leftMulCLM
  map_add' m n := by
    ext x i j
    simp [leftMulCLM, leftMulLinear, add_mul]
  map_smul' r m := by
    ext x i j
    simp [leftMulCLM, leftMulLinear, Matrix.mul_apply, Finset.mul_sum, smul_eq_mul, mul_assoc]

private def matrixMulCLM : Mat4 →L[ℝ] (Mat4 →L[ℝ] Mat4) :=
  matrixMulLinear.toContinuousLinearMap

private theorem matrixMulCLM_apply (m n : Mat4) : matrixMulCLM m n = m * n := rfl

private def gammaChart (c : Bool) (x : E4) : Mat4 :=
  S4AmbientClifford.G (S4StereographicMetric.sphereMap c x : E5)

private theorem gammaChart_smooth (c : Bool) : ContDiff ℝ ∞ (gammaChart c) := by
  have hco := (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).comp
    (S4StereographicMetric.sphereMap_smooth c ∞)
  have hg := (gammaCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, Mat4) ∞ gammaCLM).comp hco
  change ContDiff ℝ ∞ (fun x => S4AmbientClifford.G (S4StereographicMetric.sphereMap c x : E5))
  simpa [gammaCLM_apply, Function.comp_def] using hg.contDiff

private theorem gammaChart_derivative (c : Bool) (x v : E4) :
    fderiv ℝ (gammaChart c) x v =
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn
        (S4StereographicMetric.sphereMap c x) (S4StereographicMetric.nativeTangent c x v)) := by
  have hs := (S4StereographicMetric.sphereMap_smooth c ∞).mdifferentiableAt (x := x) (by simp)
  have hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4)
      (fun p : S4 => S4AmbientClifford.G (p : E5)) (S4StereographicMetric.sphereMap c x) := by
    have hco := (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt
      (x := S4StereographicMetric.sphereMap c x) (by simp)
    exact ((gammaCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, Mat4) ∞ gammaCLM).mdifferentiableAt (by simp)).comp _ hco
  have h := mvfderiv_comp_apply (I' := 𝓘(ℝ, E4)) (I := 𝓡 4) x hg hs
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  change fderiv ℝ (fun y => S4AmbientClifford.G (S4StereographicMetric.sphereMap c y : E5)) x v = _
  simpa [S4StereographicMetric.nativeTangent, mvfderiv, mfderiv_eq_fderiv,
    Function.comp_def, S4GrassmannConnection.gamma_sphere_derivative] using h

private theorem matrixProduct_derivative (F G : E4 → Mat4) (x v : E4)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun y => F y * G y) x v =
      (fderiv ℝ F x v) * G x + F x * (fderiv ℝ G x v) := by
  have h := (matrixMulCLM.hasFDerivAt.comp x hF.hasFDerivAt).clm_apply hG.hasFDerivAt
  have hv := congrArg (fun d => d v) h.fderiv
  simpa [matrixMulCLM_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm] using hv

private theorem actionProduct_derivative (F : E4 → Mat4) (ψ : E4 → H4) (x v : E4)
    (hF : DifferentiableAt ℝ F x) (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (fun y => S4GrassmannConnection.act (F y) (ψ y)) x v =
      S4GrassmannConnection.act (fderiv ℝ F x v) (ψ x) +
      S4GrassmannConnection.act (F x) (fderiv ℝ ψ x v) := by
  have h := (actionCLM.hasFDerivAt.comp x hF.hasFDerivAt).clm_apply hψ.hasFDerivAt
  have hv := congrArg (fun d => d v) h.fderiv
  simpa [actionCLM_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm] using hv

private theorem connection_as_gamma (c : Bool) (x v : E4) :
    S4GrassmannConnection.connectionForm (S4StereographicMetric.sphereMap c x)
      (S4StereographicMetric.nativeTangent c x v) =
      (1 / 2 : ℂ) • (gammaChart c x * fderiv ℝ (gammaChart c) x v) := by
  rw [gammaChart_derivative]
  rfl

private theorem gamma_direction_smooth (c : Bool) (V : E4 → E4)
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (fun x => fderiv ℝ (gammaChart c) x (V x)) := by
  exact ((gammaChart_smooth c).fderiv_right (by simp)).clm_apply hV

private theorem coefficient_smooth (c : Bool) (V : E4 → E4)
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (fun x =>
      S4GrassmannConnection.connectionForm (S4StereographicMetric.sphereMap c x)
        (S4StereographicMetric.nativeTangent c x (V x))) := by
  have h := ((matrixMulCLM.contDiff.comp (gammaChart_smooth c)).clm_apply
    (gamma_direction_smooth c V hV)).const_smul (1 / 2 : ℂ)
  convert h using 1
  funext y
  exact connection_as_gamma c y (V y)

private theorem coefficient_derivative (c : Bool) (V : E4 → E4)
    (hV : ContDiff ℝ ∞ V) (x w : E4) :
    fderiv ℝ (fun y => S4GrassmannConnection.connectionForm
      (S4StereographicMetric.sphereMap c y)
      (S4StereographicMetric.nativeTangent c y (V y))) x w =
      (1 / 2 : ℂ) • (fderiv ℝ (gammaChart c) x w * fderiv ℝ (gammaChart c) x (V x) +
        gammaChart c x * fderiv ℝ (fun y => fderiv ℝ (gammaChart c) y (V y)) x w) := by
  let g := gammaChart c
  let dV : E4 → Mat4 := fun y => fderiv ℝ g y (V y)
  have hg := gammaChart_smooth c
  have hdV := gamma_direction_smooth c V hV
  simp_rw [connection_as_gamma]
  rw [fderiv_fun_const_smul]
  · simp only [ContinuousLinearMap.smul_apply]
    exact congrArg ((1 / 2 : ℂ) • ·) (matrixProduct_derivative g dV x w
      (hg.differentiable (by simp) x) (hdV.differentiable (by simp) x))
  · exact (((matrixMulCLM.contDiff.comp hg).clm_apply hdV).differentiable (by simp) x)

private theorem connection_commutator (p : S4) (u v : TangentSpace (𝓡 4) p) :
    S4GrassmannConnection.connectionForm p u * S4GrassmannConnection.connectionForm p v -
      S4GrassmannConnection.connectionForm p v * S4GrassmannConnection.connectionForm p u =
      - S4ChiralCurvatureSelector.finiteCurvature p u v := by
  rw [S4ChiralCurvatureSelector.finiteCurvature_native]
  simp only [S4GrassmannConnection.connectionForm, smul_mul_assoc, mul_smul_comm,
    smul_smul, neg_smul]
  first | module

private theorem act_add (m n : Mat4) (z : H4) : S4GrassmannConnection.act (m + n) z = S4GrassmannConnection.act m z + S4GrassmannConnection.act n z := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.add_mulVec]

private theorem act_sub (m n : Mat4) (z : H4) :
    S4GrassmannConnection.act (m - n) z = S4GrassmannConnection.act m z - S4GrassmannConnection.act n z := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.sub_mulVec]

private theorem act_vector_add (m : Mat4) (z w : H4) :
    S4GrassmannConnection.act m (z + w) = S4GrassmannConnection.act m z + S4GrassmannConnection.act m w := by
  exact (actLinear m).map_add z w

private theorem act_mul (m n : Mat4) (z : H4) : S4GrassmannConnection.act (m * n) z = S4GrassmannConnection.act m (S4GrassmannConnection.act n z) := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_mulVec]

private theorem act_zero (m : Mat4) : S4GrassmannConnection.act m 0 = 0 := by
  ext i
  simp [S4GrassmannConnection.act]

private theorem act_one (z : H4) : S4GrassmannConnection.act (1 : Mat4) z = z := by
  ext i
  simp [S4GrassmannConnection.act]


run_cmd do let err ← IO.getStderr; err.putStrLn "B121:HELPERS:NOT_PASS"; err.flush

theorem chart_connection_form_curvature :
∀ (c : Bool) (U V : E4 → E4)
  (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) (x : E4),
 (fderiv ℝ (fun (y : E4) => KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c y) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c y (V y))) x (U x) -
   fderiv ℝ (fun (y : E4) => KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c y) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c y (U y))) x (V x) -
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (VectorField.lieBracket ℝ U V x))) +
 ((KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (U x))) * (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (V x))) -
   (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (V x))) * (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (U x)))) =
   KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector.finiteCurvature (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (U x)) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (V x)) := by
  intro c U V hU hV x
  have hb := VectorField.fderiv_apply_lieBracket (𝕜 := ℝ) (V := U) (W := V)
    (x := x) (gammaChart_smooth c).contDiffAt (by simp)
    (hV.differentiable (by simp) x) (hU.differentiable (by simp) x)
  have hmul := congrArg (fun m : Mat4 => gammaChart c x * m) hb
  simp only [mul_sub] at hmul
  have hc := congrFun (congrFun (congrFun S4ChiralCurvatureSelector.finiteCurvature_full_value
    (S4StereographicMetric.sphereMap c x))
    (S4StereographicMetric.nativeTangent c x (U x)))
    (S4StereographicMetric.nativeTangent c x (V x))
  rw [← gammaChart_derivative c x (U x), ← gammaChart_derivative c x (V x)] at hc
  rw [coefficient_derivative c V hV x (U x), coefficient_derivative c U hU x (V x),
      connection_as_gamma, connection_commutator]
  rw [hc, hmul]
  first | module

theorem chart_curvature_identification :
∀ (c : Bool) (U V : E4 → E4) (ψ : E4 → H4)
 (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
 (hψ : ContDiff ℝ ∞ ψ) (x : E4),
 chartCurvature c U V ψ x =
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector.finiteCurvature (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (U x)) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (V x))) (ψ x) := by
  intro c U V ψ hU hV hψ x
  let A : (E4 → E4) → E4 → Mat4 := fun W y =>
    S4GrassmannConnection.connectionForm (S4StereographicMetric.sphereMap c y)
      (S4StereographicMetric.nativeTangent c y (W y))
  let dU : E4 → H4 := fun y => fderiv ℝ ψ y (U y)
  let dV : E4 → H4 := fun y => fderiv ℝ ψ y (V y)
  have hdU : ContDiff ℝ ∞ dU := ((hψ.fderiv_right (by simp)).clm_apply hU)
  have hdV : ContDiff ℝ ∞ dV := ((hψ.fderiv_right (by simp)).clm_apply hV)
  have hAU : ContDiff ℝ ∞ (A U) := coefficient_smooth c U hU
  have hAV : ContDiff ℝ ∞ (A V) := coefficient_smooth c V hV
  have hb := VectorField.fderiv_apply_lieBracket (𝕜 := ℝ) (V := U) (W := V)
    (x := x) hψ.contDiffAt (by simp) (hV.differentiable (by simp) x)
    (hU.differentiable (by simp) x)
  have hc := congrArg (fun m : Mat4 => S4GrassmannConnection.act m (ψ x))
    (chart_connection_form_curvature c U V hU hV x)
  simp only [act_add, act_sub, act_mul] at hc
  change (fderiv ℝ (fun y => dV y + S4GrassmannConnection.act (A V y) (ψ y)) x (U x) +
      S4GrassmannConnection.act (A U x) (dV x + S4GrassmannConnection.act (A V x) (ψ x))) -
    (fderiv ℝ (fun y => dU y + S4GrassmannConnection.act (A U y) (ψ y)) x (V x) +
      S4GrassmannConnection.act (A V x) (dU x + S4GrassmannConnection.act (A U x) (ψ x))) -
    (fderiv ℝ ψ x (VectorField.lieBracket ℝ U V x) +
      S4GrassmannConnection.act (A (VectorField.lieBracket ℝ U V) x) (ψ x)) = _
  have haV : DifferentiableAt ℝ (fun y => S4GrassmannConnection.act (A V y) (ψ y)) x := by
    simpa only [Function.comp_apply, actionCLM_apply] using
      (((actionCLM.contDiff.comp hAV).clm_apply hψ).differentiable (by simp) x)
  have haU : DifferentiableAt ℝ (fun y => S4GrassmannConnection.act (A U y) (ψ y)) x := by
    simpa only [Function.comp_apply, actionCLM_apply] using
      (((actionCLM.contDiff.comp hAU).clm_apply hψ).differentiable (by simp) x)
  rw [fderiv_fun_add (hdV.differentiable (by simp) x) haV,
    fderiv_fun_add (hdU.differentiable (by simp) x) haU]
  simp only [ContinuousLinearMap.add_apply]
  rw [actionProduct_derivative (A V) ψ x (U x) (hAV.differentiable (by simp) x) (hψ.differentiable (by simp) x),
    actionProduct_derivative (A U) ψ x (V x) (hAU.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  simp only [act_vector_add]
  rw [hb, ← hc]
  abel

theorem chart_curvature_point_values :
∀ (c : Bool) (U V U' V' : E4 → E4) (ψ ψ' : E4 → H4)
 (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
 (hU' : ContDiff ℝ ∞ U') (hV' : ContDiff ℝ ∞ V')
 (hψ : ContDiff ℝ ∞ ψ) (hψ' : ContDiff ℝ ∞ ψ')
 (x : E4) (hUx : U x = U' x) (hVx : V x = V' x) (hψx : ψ x = ψ' x),
 chartCurvature c U V ψ x = chartCurvature c U' V' ψ' x := by
  intro c U V U' V' ψ ψ' hU hV hU' hV' hψ hψ' x hUx hVx hψx
  rw [chart_curvature_identification c U V ψ hU hV hψ x,
      chart_curvature_identification c U' V' ψ' hU' hV' hψ' x,
      hUx, hVx, hψx]

end KnotHolonomy.ProofExecution20261113.S4NativeChartCurvature
