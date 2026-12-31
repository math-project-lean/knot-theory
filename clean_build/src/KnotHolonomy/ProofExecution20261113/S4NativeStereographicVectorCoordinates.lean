import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Manifold Module Bundle
open KnotHolonomy.ProofExecution20261113
open scoped Manifold ContDiff InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B213:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b5a055e7a49f_B213_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B213" then
    IO.FS.withFile "B213_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

namespace KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates

open S4StereographicMetric

run_cmd recordBoundary "BEGIN"

def roundChartVector :
∀ (c : Bool) (V : (p : S4StereographicMetric.S4) → TangentSpace (𝓡 4) p),
  S4StereographicMetric.E4 → S4StereographicMetric.E4 :=
  fun c V x => ((conformalFactor x) ^ 2)⁻¹ •
    ∑ i : Fin 4,
      ⟪ambientDerivative c x (basis i), S4NativeProjectedConnection.ambientField V (sphereMap c x)⟫_ℝ • basis i

run_cmd recordBoundary "LITERAL_DATA_DONE"

-- The original Gram matrix determines the coefficients for every tangent value.
private theorem chart_repr_coefficient (c : Bool) (x : E4)
    (z : TangentSpace (𝓡 4) (sphereMap c x)) (i : Fin 4) :
    ((conformalFactor x) ^ 2)⁻¹ *
        ⟪ambientDerivative c x (basis i), S4OutwardNativeOrientation.ambientColumn (sphereMap c x) z⟫_ℝ =
      (S4OutwardNativeOrientation.chartTangentBasis c x).repr z i := by
  let p := sphereMap c x
  let b := S4OutwardNativeOrientation.chartTangentBasis c x
  let P : TangentSpace (𝓡 4) p →L[ℝ] E5 := mvfderiv (𝓡 4) ((↑) : S4 → E5) p
  let l : TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ :=
    (innerSL ℝ (P (b i))).toLinearMap.comp P.toLinearMap
  let scaleSq := (conformalFactor x) ^ 2
  have hCol : P (b i) = ambientDerivative c x (basis i) := by
    change S4OutwardNativeOrientation.ambientColumn p (b i) = _
    rw [show b i = nativeTangent c x (basis i) from S4OutwardNativeOrientation.chartTangentBasis_apply c x i]
    exact S4OutwardNativeOrientation.actual_chart_column c x i
  have hGram (j : Fin 4) : l (b j) = scaleSq * (if i = j then 1 else 0) := by
    change roundInner p (b i) (b j) = _
    have hbasis : ⟪basis i, basis j⟫_ℝ = if i = j then 1 else 0 := by
      simpa only [basis, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j
    rw [show b i = nativeTangent c x (basis i) from S4OutwardNativeOrientation.chartTangentBasis_apply c x i,
      show b j = nativeTangent c x (basis j) from S4OutwardNativeOrientation.chartTangentBasis_apply c x j,
      (native_metric c x (basis i) (basis j)).2.2, hbasis]
  have hSum : l z = scaleSq * b.repr z i := by
    calc
      l z = ∑ j : Fin 4, b.repr z j • l (b j) := by
        simpa only [map_sum, map_smul] using
          (congrArg (fun y => l y) (b.sum_repr z)).symm
      _ = scaleSq * b.repr z i := by
        simp only [hGram, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
  change scaleSq⁻¹ * ⟪ambientDerivative c x (basis i), P z⟫_ℝ = b.repr z i
  rw [← hCol]
  change scaleSq⁻¹ * l z = b.repr z i
  rw [hSum]
  exact inv_mul_cancel_left₀
    (pow_ne_zero 2 (ne_of_gt (conformalFactor_positive x))) _

run_cmd recordBoundary "CHART_REPR_DONE"

private theorem reconstruct_chart_vector (c : Bool) (V : (p : S4) → TangentSpace (𝓡 4) p)
    (x : E4) :
    nativeTangent c x (roundChartVector c V x) = V (sphereMap c x) := by
  let p := sphereMap c x
  let b := S4OutwardNativeOrientation.chartTangentBasis c x
  let z := V p
  let T : E4 →ₗ[ℝ] TangentSpace (𝓡 4) p :=
    (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x).toLinearMap.comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearMap
  change T (roundChartVector c V x) = z
  calc
    T (roundChartVector c V x) = ∑ i : Fin 4,
        (((conformalFactor x) ^ 2)⁻¹ *
          ⟪ambientDerivative c x (basis i), S4OutwardNativeOrientation.ambientColumn p z⟫_ℝ) • T (basis i) := by
      simp only [roundChartVector, map_smul, map_sum, Finset.smul_sum, smul_smul,
        S4NativeProjectedConnection.ambientField, z, p]
    _ = ∑ i : Fin 4, b.repr z i • b i := by
      apply Finset.sum_congr rfl
      intro i _
      have hT : T (basis i) = b i := (S4OutwardNativeOrientation.chartTangentBasis_apply c x i).symm
      rw [chart_repr_coefficient c x z i, hT]
    _ = z := b.sum_repr z

run_cmd recordBoundary "NATIVE_RECONSTRUCTION_DONE"

private theorem ambient_field_smooth (V : (p : S4) → TangentSpace (𝓡 4) p)
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ (S4NativeProjectedConnection.ambientField V) := by
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  have ht : ContMDiff (𝓡 4).tangent (𝓘(ℝ, E5)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5)) :=
    hi.contMDiff_tangentMap (by simp)
  have hs : ContMDiff (𝓘(ℝ, E5)).tangent 𝓘(ℝ, E5) ∞
      (fun z : TangentBundle 𝓘(ℝ, E5) E5 => z.2) :=
    contMDiff_snd_tangentBundle_modelSpace E5 𝓘(ℝ, E5)
  exact hs.comp (ht.comp hV)

run_cmd recordBoundary "AMBIENT_FIELD_SMOOTH_DONE"

private theorem ambient_derivative_column_smooth (c : Bool) (v : E4) :
    ContDiff ℝ ∞ (fun x : E4 => ambientDerivative c x v) := by
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  have hσ : ContDiff ℝ ∞ (sigma c) := (hi.comp (sphereMap_smooth c ∞)).contDiff
  exact (hσ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem inverse_conformal_square_smooth :
    ContDiff ℝ ∞ (fun x : E4 => ((conformalFactor x) ^ 2)⁻¹) := by
  have hd : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  have hFactor : ContDiff ℝ ∞ conformalFactor :=
    contDiff_const.div hd (fun x => ne_of_gt (denominator_positive x))
  exact (hFactor.pow 2).inv (fun x => pow_ne_zero 2 (ne_of_gt (conformalFactor_positive x)))

run_cmd recordBoundary "AMBIENT_COLUMNS_AND_SCALE_SMOOTH_DONE"

private theorem chart_vector_smooth (c : Bool) (V : (p : S4) → TangentSpace (𝓡 4) p)
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p))) :
    ContDiff ℝ ∞ (roundChartVector c V) := by
  have hField : ContDiff ℝ ∞ (fun x : E4 => S4NativeProjectedConnection.ambientField V (sphereMap c x)) :=
    ((ambient_field_smooth V hV).comp (sphereMap_smooth c ∞)).contDiff
  have hSum : ContDiff ℝ ∞ (fun x : E4 => ∑ i : Fin 4,
      ⟪ambientDerivative c x (basis i), S4NativeProjectedConnection.ambientField V (sphereMap c x)⟫_ℝ • basis i) := by
    apply ContDiff.sum
    intro i _
    exact ((ambient_derivative_column_smooth c (basis i)).inner ℝ hField).smul_const (basis i)
  exact inverse_conformal_square_smooth.smul hSum

run_cmd recordBoundary "COORDINATE_SMOOTHNESS_DONE"

theorem roundChartVector_exact :
∀ (c : Bool) (V : (p : S4StereographicMetric.S4) → TangentSpace (𝓡 4) p),
  (∀ x : S4StereographicMetric.E4,
    roundChartVector c V x = ((S4StereographicMetric.conformalFactor x) ^ 2)⁻¹ •
      ∑ i : Fin 4,
        ⟪S4StereographicMetric.ambientDerivative c x (S4StereographicMetric.basis i),
          S4NativeProjectedConnection.ambientField V (S4StereographicMetric.sphereMap c x)⟫_ℝ •
            S4StereographicMetric.basis i) ∧
  (∀ x : S4StereographicMetric.E4,
    S4StereographicMetric.nativeTangent c x (roundChartVector c V x) =
      V (S4StereographicMetric.sphereMap c x)) ∧
  (ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun p : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 p (V p)) →
    ContDiff ℝ ∞ (roundChartVector c V)) := by
  intro c V
  exact ⟨fun _ => rfl, reconstruct_chart_vector c V, chart_vector_smooth c V⟩

run_cmd recordBoundary "WHOLE_EXACT_DONE"

end KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates

run_cmd recordBoundary "SOURCE_EOF"
