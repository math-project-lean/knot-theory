import KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section

open Manifold Module Bundle
open KnotHolonomy.ProofExecution20261113
open scoped Manifold ContDiff InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence

open S4StereographicMetric

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B214:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c9e47565d996_B214_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B214" then
    IO.FS.withFile "B214_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p
private abbrev Field := (p : S4) → Tangent p

private def projectedBasis (p : S4) (j : Fin 5) : Tangent p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single j (1 : ℝ))

def roundDivergence :
  ∀ (V : (p : S4StereographicMetric.S4) → TangentSpace (𝓡 4) p),
    S4StereographicMetric.S4 → ℝ :=
  fun V p => ∑ j : Fin 5,
    roundInner p (S4NativeProjectedConnection.projectedConnection V p (projectedBasis p j)) (projectedBasis p j)

private def roundRow (p : S4) (u : Tangent p) : Tangent p →ₗ[ℝ] ℝ :=
  (innerSL ℝ (S4OutwardNativeOrientation.ambientColumn p u)).toLinearMap.comp
    (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap

private theorem roundRow_apply (p : S4) (u v : Tangent p) :
    roundRow p u v = roundInner p u v := rfl

private theorem roundInner_swap (p : S4) (u v : Tangent p) :
    roundInner p u v = roundInner p v u :=
  real_inner_comm _ _

private theorem basis_inner (i j : Fin 4) :
    ⟪basis i, basis j⟫_ℝ = if i = j then 1 else 0 := by
  simpa only [basis, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j

private theorem chart_coordinates (c : Bool) (x : E4)
    (v : Tangent (sphereMap c x)) (i : Fin 4) :
    (S4OutwardNativeOrientation.chartTangentBasis c x).repr v i =
      (conformalFactor x ^ 2)⁻¹ *
        roundInner (sphereMap c x) (S4OutwardNativeOrientation.chartTangentBasis c x i) v := by
  let p := sphereMap c x
  let b := S4OutwardNativeOrientation.chartTangentBasis c x
  let L := roundRow p (b i)
  let s := conformalFactor x ^ 2
  have hGram (j : Fin 4) : L (b j) = s * (if i = j then 1 else 0) := by
    change roundInner p (b i) (b j) = _
    rw [show b i = nativeTangent c x (basis i) from S4OutwardNativeOrientation.chartTangentBasis_apply c x i,
      show b j = nativeTangent c x (basis j) from S4OutwardNativeOrientation.chartTangentBasis_apply c x j,
      (native_metric c x (basis i) (basis j)).2.2, basis_inner]
  have hL : L v = s * b.repr v i := by
    calc
      L v = ∑ j : Fin 4, b.repr v j • L (b j) := by
        simpa only [map_sum, map_smul] using (congrArg (fun w => L w) (b.sum_repr v)).symm
      _ = _ := by
        simp only [hGram, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
  change b.repr v i = s⁻¹ * L v
  rw [hL, inv_mul_cancel_left₀ (pow_ne_zero 2 (ne_of_gt (conformalFactor_positive x)))]

private theorem divergence_chart_trace (V : Field) (c : Bool) (x : E4) :
    roundDivergence V (sphereMap c x) =
      (conformalFactor x ^ 2)⁻¹ *
        ∑ i : Fin 4, roundInner (sphereMap c x)
          (S4NativeProjectedConnection.projectedConnection V (sphereMap c x) (S4OutwardNativeOrientation.chartTangentBasis c x i))
          (S4OutwardNativeOrientation.chartTangentBasis c x i) := by
  let p := sphereMap c x
  let b := S4OutwardNativeOrientation.chartTangentBasis c x
  let T := S4NativeProjectedConnection.projectedConnection V p
  let X := projectedBasis p
  let q := (conformalFactor x ^ 2)⁻¹
  have hExpand (j : Fin 5) :
      roundInner p (T (X j)) (X j) =
        q * ∑ i : Fin 4, roundInner p (b i) (X j) * roundInner p (T (b i)) (X j) := by
    let L := (roundRow p (X j)).comp T.toLinearMap
    calc
      roundInner p (T (X j)) (X j) = L (X j) := roundInner_swap p _ _
      _ = ∑ i : Fin 4, b.repr (X j) i * L (b i) := by
        simpa only [map_sum, map_smul, smul_eq_mul] using
          (congrArg (fun v => L v) (b.sum_repr (X j))).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hCoeff : b.repr (X j) i = q * roundInner p (b i) (X j) :=
          chart_coordinates c x (X j) i
        have hValue : L (b i) = roundInner p (T (b i)) (X j) := roundInner_swap p _ _
        rw [hCoeff, hValue, mul_assoc]
  have hResolve (i : Fin 4) :
      (∑ j : Fin 5, roundInner p (b i) (X j) • X j) = b i := by
    simp_rw [roundInner_swap p (b i)]
    exact (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 (b i)
  change (∑ j : Fin 5, roundInner p (T (X j)) (X j)) =
    q * ∑ i : Fin 4, roundInner p (T (b i)) (b i)
  calc
    _ = q * ∑ j : Fin 5, ∑ i : Fin 4, roundInner p (b i) (X j) * roundInner p (T (b i)) (X j) := by
      simp only [hExpand, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply congrArg (fun z : ℝ => q * z)
      apply Finset.sum_congr rfl
      intro i _
      simpa only [map_sum, map_smul, smul_eq_mul, roundRow_apply] using
        congrArg (fun v => roundRow p (T (b i)) v) (hResolve i)

run_cmd recordBoundary "PROJECTED_AND_CHART_TRACE_END"

private theorem ambient_field_smooth (V : Field)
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

private theorem chart_ambientColumn (c : Bool) (x v : E4) :
    S4OutwardNativeOrientation.ambientColumn (sphereMap c x) (nativeTangent c x v) = ambientDerivative c x v :=
  congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((sphereMap c x : S4) : E5))
    (native_metric c x v v).1

private theorem chart_ambient_metric (c : Bool) (x v w : E4) :
    ⟪ambientDerivative c x v, ambientDerivative c x w⟫_ℝ =
      conformalFactor x ^ 2 * ⟪v, w⟫_ℝ := by
  have h := (native_metric c x v w).2.2
  change ⟪S4OutwardNativeOrientation.ambientColumn (sphereMap c x) (nativeTangent c x v),
    S4OutwardNativeOrientation.ambientColumn (sphereMap c x) (nativeTangent c x w)⟫_ℝ = _ at h
  simpa only [chart_ambientColumn] using h

private theorem ambient_pullback_derivative (V : Field)
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p)))
    (c : Bool) (x v : E4) :
    fderiv ℝ (fun y => S4NativeProjectedConnection.ambientField V (sphereMap c y)) x v =
      mvfderiv (𝓡 4) (S4NativeProjectedConnection.ambientField V) (sphereMap c x) (nativeTangent c x v) := by
  have hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) (S4NativeProjectedConnection.ambientField V) (sphereMap c x) :=
    (ambient_field_smooth V hV).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x :=
    (sphereMap_smooth c ∞).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply x hg hf ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [mvfderiv_eq_fderiv] at h
  change fderiv ℝ (fun y => S4NativeProjectedConnection.ambientField V (sphereMap c y)) x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) =
    mvfderiv (𝓡 4) (S4NativeProjectedConnection.ambientField V) (sphereMap c x)
      (nativeTangent c x v) at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

private theorem ambient_field_readback (V : Field) (c : Bool) :
    (fun y => S4NativeProjectedConnection.ambientField V (sphereMap c y)) =
      (fun y => ambientDerivative c y (S4NativeStereographicVectorCoordinates.roundChartVector c V y)) := by
  funext y
  change S4OutwardNativeOrientation.ambientColumn (sphereMap c y) (V (sphereMap c y)) =
    ambientDerivative c y (S4NativeStereographicVectorCoordinates.roundChartVector c V y)
  rw [← (S4NativeStereographicVectorCoordinates.roundChartVector_exact c V).2.1 y, chart_ambientColumn]

private theorem round_connection_diagonal (V : Field)
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p)))
    (c : Bool) (x v : E4) :
    roundInner (sphereMap c x) (S4NativeProjectedConnection.projectedConnection V (sphereMap c x) (nativeTangent c x v))
      (nativeTangent c x v) =
      ⟪fderiv ℝ (fun y => ambientDerivative c y (S4NativeStereographicVectorCoordinates.roundChartVector c V y)) x v,
        ambientDerivative c x v⟫_ℝ := by
  let p := sphereMap c x
  let Y := nativeTangent c x v
  have hNormal : ⟪(p : E5), ambientDerivative c x v⟫_ℝ = 0 :=
    (native_metric c x v v).2.1
  rw [← ambient_field_readback V c, ambient_pullback_derivative V hV c x v,
    S4NativeProjectedConnection.round_gauss_formula V p (hV.mdifferentiableAt (by simp)) Y]
  change ⟪S4OutwardNativeOrientation.ambientColumn p (S4NativeProjectedConnection.projectedConnection V p Y), S4OutwardNativeOrientation.ambientColumn p Y⟫_ℝ =
    ⟪S4OutwardNativeOrientation.ambientColumn p (S4NativeProjectedConnection.projectedConnection V p Y) - roundInner p Y (V p) • (p : E5),
      ambientDerivative c x v⟫_ℝ
  rw [show S4OutwardNativeOrientation.ambientColumn p Y = ambientDerivative c x v from chart_ambientColumn c x v]
  simp only [inner_sub_left, real_inner_smul_left, hNormal, mul_zero, sub_zero]

run_cmd recordBoundary "AMBIENT_CHAIN_AND_GAUSS_END"

private theorem sigma_smooth (c : Bool) : ContDiff ℝ ∞ (sigma c) := by
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  exact (hi.comp (sphereMap_smooth c ∞)).contDiff

private theorem ambientDerivative_smooth (c : Bool) : ContDiff ℝ ∞ (ambientDerivative c) :=
  (sigma_smooth c).fderiv_right (m := ∞) (by simp)

private theorem conformalFactor_smooth : ContDiff ℝ ∞ conformalFactor := by
  have hd : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  exact contDiff_const.div hd (fun x => ne_of_gt (denominator_positive x))

private theorem conformal_power_derivative (n : ℕ) (x v : E4) :
    fderiv ℝ (fun y => conformalFactor y ^ n) x v =
      (n : ℝ) * conformalFactor x ^ (n - 1) * fderiv ℝ conformalFactor x v := by
  rw [((conformalFactor_smooth.differentiable (by simp) x).hasFDerivAt.pow n).fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]

private theorem ambient_derivative_product (c : Bool) (w : E4 → E4) (x u : E4)
    (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (fun y => ambientDerivative c y (w y)) x u =
      ambientDerivative c x (fderiv ℝ w x u) +
      fderiv ℝ (ambientDerivative c) x u (w x) := by
  have hJ := (ambientDerivative_smooth c).differentiable (by simp) x
  have h := congrArg (fun D : E4 →L[ℝ] E5 => D u)
    (hJ.hasFDerivAt.clm_apply hw.hasFDerivAt).fderiv
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] using h

private theorem ambient_derivative_column (c : Bool) (x u v : E4) :
    fderiv ℝ (fun y => ambientDerivative c y v) x u =
      fderiv ℝ (ambientDerivative c) x u v := by
  simpa only [fderiv_const_apply, zero_apply, map_zero, zero_add] using
    ambient_derivative_product c (fun _ => v) x u (differentiableAt_const v)

private theorem ambient_hessian_diagonal (c : Bool) (x v : E4) (i : Fin 4) :
    ⟪fderiv ℝ (ambientDerivative c) x v (basis i), ambientDerivative c x (basis i)⟫_ℝ =
      conformalFactor x * fderiv ℝ conformalFactor x v := by
  have hk : DifferentiableAt ℝ (fun y => ambientDerivative c y (basis i)) x :=
    ((ambientDerivative_smooth c).differentiable (by simp) x).clm_apply
      (differentiableAt_const (basis i))
  have hnorm : (fun y => ⟪ambientDerivative c y (basis i), ambientDerivative c y (basis i)⟫_ℝ) =
      (fun y => conformalFactor y ^ 2) := by
    funext y
    rw [chart_ambient_metric, basis_inner]
    simp
  have h := fderiv_inner_apply ℝ hk hk v
  rw [hnorm, conformal_power_derivative] at h
  simp only [ambient_derivative_column, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
  rw [← real_inner_comm (ambientDerivative c x (basis i))] at h
  linarith

private theorem chart_field_derivative_diagonal (c : Bool) (w : E4 → E4) (x : E4)
    (hw : DifferentiableAt ℝ w x) (i : Fin 4) :
    ⟪fderiv ℝ (fun y => ambientDerivative c y (w y)) x (basis i), ambientDerivative c x (basis i)⟫_ℝ =
      conformalFactor x ^ 2 * ⟪fderiv ℝ w x (basis i), basis i⟫_ℝ +
      conformalFactor x * fderiv ℝ conformalFactor x (w x) := by
  have hSym : IsSymmSndFDerivAt ℝ (sigma c) x :=
    ((sigma_smooth c).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hSwap : fderiv ℝ (ambientDerivative c) x (basis i) (w x) =
      fderiv ℝ (ambientDerivative c) x (w x) (basis i) := hSym _ _
  rw [ambient_derivative_product c w x (basis i) hw, inner_add_left, chart_ambient_metric,
    hSwap, ambient_hessian_diagonal]

run_cmd recordBoundary "ACTUAL_HESSIAN_END"

private theorem density_derivative_diagonal (w : E4 → E4) (x : E4)
    (hw : DifferentiableAt ℝ w x) (i : Fin 4) :
    ⟪fderiv ℝ (fun y => conformalFactor y ^ 4 • w y) x (basis i), basis i⟫_ℝ =
      conformalFactor x ^ 4 * ⟪fderiv ℝ w x (basis i), basis i⟫_ℝ +
        (4 * conformalFactor x ^ 3) *
          (fderiv ℝ conformalFactor x (basis i) * ⟪w x, basis i⟫_ℝ) := by
  let ρ := fun y : E4 => conformalFactor y ^ 4
  have hρ : DifferentiableAt ℝ ρ x :=
    (conformalFactor_smooth.pow 4).differentiable (by simp) x
  have h := (hρ.hasFDerivAt.smul hw.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => ρ y • w y) x = _ at h
  change ⟪fderiv ℝ (fun y => ρ y • w y) x (basis i), basis i⟫_ℝ = _
  rw [h]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left]
  change conformalFactor x ^ 4 * ⟪fderiv ℝ w x (basis i), basis i⟫_ℝ +
    fderiv ℝ (fun y => conformalFactor y ^ 4) x (basis i) * ⟪w x, basis i⟫_ℝ = _
  rw [conformal_power_derivative]
  norm_num
  ring

private theorem conformal_direction_sum (x v : E4) :
    (∑ i : Fin 4, fderiv ℝ conformalFactor x (basis i) * ⟪v, basis i⟫_ℝ) =
      fderiv ℝ conformalFactor x v := by
  have hBasis : (∑ i : Fin 4, ⟪v, basis i⟫_ℝ • basis i) = v := by
    simp_rw [← real_inner_comm v]
    simpa only [basis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' v
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
    congrArg (fun u => fderiv ℝ conformalFactor x u) hBasis

theorem roundDivergence_exact :
  ∀ (V : (p : S4StereographicMetric.S4) → TangentSpace (𝓡 4) p),
    (∀ p : S4StereographicMetric.S4,
      let X := fun j : Fin 5 => S4NativeProjectedConnection.tangentProjection p
        (EuclideanSpace.single j (1 : ℝ));
      roundDivergence V p = ∑ j : Fin 5,
        S4StereographicMetric.roundInner p
          (S4NativeProjectedConnection.projectedConnection V p (X j)) (X j)) ∧
    (ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 p (V p)) →
      ∀ (c : Bool) (x : S4StereographicMetric.E4),
        let ρ := fun y : S4StereographicMetric.E4 => S4StereographicMetric.conformalFactor y ^ 4;
        ρ x * roundDivergence V (S4StereographicMetric.sphereMap c x) =
          ∑ i : Fin 4, inner ℝ
            (fderiv ℝ (fun y : S4StereographicMetric.E4 =>
              ρ y • S4NativeStereographicVectorCoordinates.roundChartVector c V y) x
                (S4StereographicMetric.basis i)) (S4StereographicMetric.basis i)) := by
  intro V
  refine ⟨fun _ => rfl, ?_⟩
  intro hV c x
  let w := S4NativeStereographicVectorCoordinates.roundChartVector c V
  let ρ := fun y : E4 => conformalFactor y ^ 4
  let Q (i : Fin 4) := ⟪fderiv ℝ w x (basis i), basis i⟫_ℝ
  let d := fderiv ℝ conformalFactor x
  have hw : DifferentiableAt ℝ w x :=
    ((S4NativeStereographicVectorCoordinates.roundChartVector_exact c V).2.2 hV).differentiable (by simp) x
  have hSlot (i : Fin 4) :
      roundInner (sphereMap c x)
          (S4NativeProjectedConnection.projectedConnection V (sphereMap c x) (S4OutwardNativeOrientation.chartTangentBasis c x i))
          (S4OutwardNativeOrientation.chartTangentBasis c x i) =
        conformalFactor x ^ 2 * Q i + conformalFactor x * d (w x) := by
    rw [S4OutwardNativeOrientation.chartTangentBasis_apply, round_connection_diagonal V hV c x (basis i)]
    exact chart_field_derivative_diagonal c w x hw i
  have hTrace :
      roundDivergence V (sphereMap c x) = (conformalFactor x ^ 2)⁻¹ *
        (conformalFactor x ^ 2 * (∑ i : Fin 4, Q i) + 4 * (conformalFactor x * d (w x))) := by
    rw [divergence_chart_trace V c x]
    apply congrArg (fun z : ℝ => (conformalFactor x ^ 2)⁻¹ * z)
    simp only [hSlot, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hDensity :
      (∑ i : Fin 4, ⟪fderiv ℝ (fun y => ρ y • w y) x (basis i), basis i⟫_ℝ) =
        conformalFactor x ^ 4 * (∑ i : Fin 4, Q i) +
          (4 * conformalFactor x ^ 3) * d (w x) := by
    simp only [ρ, density_derivative_diagonal w x hw, Finset.sum_add_distrib, ← Finset.mul_sum]
    change conformalFactor x ^ 4 * (∑ i : Fin 4, Q i) +
      (4 * conformalFactor x ^ 3) *
        (∑ i : Fin 4, d (basis i) * ⟪w x, basis i⟫_ℝ) = _
    rw [conformal_direction_sum]
  change conformalFactor x ^ 4 * roundDivergence V (sphereMap c x) =
    ∑ i : Fin 4, ⟪fderiv ℝ (fun y => ρ y • w y) x (basis i), basis i⟫_ℝ
  rw [hTrace, hDensity]
  field_simp [ne_of_gt (conformalFactor_positive x)]

run_cmd recordBoundary "WEIGHTED_DIVERGENCE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
