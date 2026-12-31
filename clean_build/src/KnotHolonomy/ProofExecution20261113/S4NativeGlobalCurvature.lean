import KnotHolonomy.ProofExecution20261113.S4NativeChartCurvature
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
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

namespace KnotHolonomy.ProofExecution20261113.S4NativeGlobalCurvature

abbrev E4 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.E4
abbrev E5 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.E5
abbrev S4 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.S4
abbrev H2 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H2
abbrev H4 := KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.H4
abbrev Mat4 := KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.M
abbrev NativeVectorField := (p : S4) → TangentSpace (𝓡 4) p
abbrev SmoothField := ContMDiffSection (𝓡 4) E4 ∞ (TangentSpace (𝓡 4) : S4 → Type)
abbrev SecPlus := ContMDiffSection (𝓡 4) H2 ∞ KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.NativePlus
abbrev SecMinus := ContMDiffSection (𝓡 4) H2 ∞ KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.NativeMinus
abbrev chartOPH (c : Bool) : OpenPartialHomeomorph S4 E4 :=
 if c then KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinityOPH else KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZeroOPH

local instance : ChartedSpace Mat4 Mat4 := chartedSpaceSelf Mat4

def coordinateField : Bool → NativeVectorField → E4 → E4 :=
  fun (c : Bool) (U : NativeVectorField) (x : E4) =>
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (VectorField.mpullback 𝓘(ℝ, E4) (𝓡 4) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c) U x)

def nativeCovariantAlong : NativeVectorField → (S4 → H4) → S4 → H4 :=
  fun (U : NativeVectorField) (ψ : S4 → H4) (p : S4) =>
    KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p (U p) ψ

def nativeCurvature : NativeVectorField → NativeVectorField → (S4 → H4) → S4 → H4 :=
  fun (U V : NativeVectorField) (ψ : S4 → H4) (p : S4) =>
    nativeCovariantAlong U (nativeCovariantAlong V ψ) p -
      nativeCovariantAlong V (nativeCovariantAlong U ψ) p -
      nativeCovariantAlong (VectorField.mlieBracket (𝓡 4) U V) ψ p

theorem native_global_data_values :
coordinateField = (fun (c : Bool) (U : NativeVectorField) (x : E4) =>
  NormedSpace.fromTangentSpace (𝕜 := ℝ) x
    (VectorField.mpullback 𝓘(ℝ, E4) (𝓡 4) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c) U x)) ∧
nativeCovariantAlong = (fun (U : NativeVectorField) (ψ : S4 → H4) (p : S4) =>
  KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p (U p) ψ) ∧
nativeCurvature = (fun (U V : NativeVectorField) (ψ : S4 → H4) (p : S4) =>
  nativeCovariantAlong U (nativeCovariantAlong V ψ) p -
    nativeCovariantAlong V (nativeCovariantAlong U ψ) p -
    nativeCovariantAlong (VectorField.mlieBracket (𝓡 4) U V) ψ p) := by
  exact ⟨rfl, rfl, rfl⟩

private theorem coordinateField_eq_mpullback (c : Bool) (U : NativeVectorField) :
    coordinateField c U =
      (fun x : E4 => VectorField.mpullback 𝓘(ℝ, E4) (𝓡 4)
        (S4StereographicMetric.sphereMap c) U x) := by
  funext x
  rfl

private theorem chart_symm_sphereMap (c : Bool) :
    (chartOPH c).symm = KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c := by
  funext x
  cases c with
  | false =>
    simpa only [chartOPH, Bool.false_eq_true, ↓reduceIte,
      RoundS4CyclicGeometry.chartZeroOPH_inverse_literal] using
      congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x
  | true =>
    simpa only [chartOPH, ↓reduceIte,
      RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal] using
      congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x

private theorem chart_target_univ (c : Bool) : (chartOPH c).target = Set.univ := by
  cases c <;> simp [chartOPH, RoundS4CyclicGeometry.chartZero_target,
    RoundS4CyclicGeometry.chartInfinity_target]

private theorem chart_sphereMap_right (c : Bool) (x : E4) :
    chartOPH c (S4StereographicMetric.sphereMap c x) = x := by
  rw [← chart_symm_sphereMap c]
  exact (chartOPH c).right_inv (by rw [chart_target_univ]; exact Set.mem_univ x)

private theorem sphereMap_mem_chart_source (c : Bool) (x : E4) :
    S4StereographicMetric.sphereMap c x ∈ (chartOPH c).source := by
  rw [← chart_symm_sphereMap c]
  exact (chartOPH c).map_target (by rw [chart_target_univ]; exact Set.mem_univ x)

private theorem chart_smooth_on (c : Bool) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (chartOPH c) (chartOPH c).source := by
  cases c with
  | false => simpa [chartOPH] using RoundS4CyclicGeometry.chartZeroOPH_smooth
  | true => simpa [chartOPH] using RoundS4CyclicGeometry.chartInfinityOPH_smooth

private theorem chart_mdifferentiable (c : Bool) :
    (chartOPH c).MDifferentiable (𝓡 4) 𝓘(ℝ, E4) := by
  constructor
  · exact (chart_smooth_on c).mdifferentiableOn (by simp)
  · rw [chart_symm_sphereMap c]
    exact ((S4StereographicMetric.sphereMap_smooth c ∞).mdifferentiable (by simp)).mdifferentiableOn

private theorem chart_left (c : Bool) (p : S4) (hp : p ∈ (chartOPH c).source) :
    S4StereographicMetric.sphereMap c (chartOPH c p) = p := by
  have h := (chartOPH c).left_inv hp
  rw [chart_symm_sphereMap c] at h
  exact h

private theorem chart_cover (p : S4) : ∃ c : Bool, p ∈ (chartOPH c).source := by
  by_cases hp : (p : E5) = -RoundS4CyclicGeometry.north
  · refine ⟨true, ?_⟩
    have hne : -RoundS4CyclicGeometry.north ≠ RoundS4CyclicGeometry.north := by
      intro h
      have h0 := congrArg (fun z : E5 => z 0) h
      norm_num [RoundS4CyclicGeometry.north] at h0
    have hpinfty : (p : E5) ≠ RoundS4CyclicGeometry.north := by
      intro h
      exact hne (hp.symm.trans h)
    simpa [chartOPH] using (RoundS4CyclicGeometry.chartInfinity_source p).2 hpinfty
  · refine ⟨false, ?_⟩
    simpa [chartOPH] using (RoundS4CyclicGeometry.chartZero_source p).2 hp

theorem actual_chart_derivative_inverse :
∀ (c : Bool) (x : E4),
  let p : S4 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x
  let A := mfderiv 𝓘(ℝ, E4) (𝓡 4) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c) x
  A.IsInvertible ∧
  (∀ (z : TangentSpace (𝓡 4) p),
    A.inverse z = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (mvfderiv (𝓡 4) (fun (q : S4) => chartOPH c q) p z)) := by
  intro c x
  have hx : x ∈ (chartOPH c).target := by
    rw [chart_target_univ]
    exact Set.mem_univ x
  have hp := sphereMap_mem_chart_source c x
  have hleft := (chart_mdifferentiable c).comp_symm_deriv hx
  have hright := (chart_mdifferentiable c).symm_comp_deriv hp
  rw [chart_symm_sphereMap c] at hleft hright
  rw [chart_sphereMap_right c x] at hright
  have hInv := ContinuousLinearMap.IsInvertible.of_inverse hright hleft
  have hEq := ContinuousLinearMap.inverse_eq hright hleft
  constructor
  · exact hInv
  · intro z
    simp only [mvfderiv, ContinuousLinearMap.comp_apply]
    rw [chart_sphereMap_right c x]
    change (mfderiv 𝓘(ℝ, E4) (𝓡 4) (S4StereographicMetric.sphereMap c) x).inverse z =
      (mfderiv (𝓡 4) 𝓘(ℝ, E4) (chartOPH c) (S4StereographicMetric.sphereMap c x)) z
    exact congrArg (fun f => f z) hEq

theorem coordinate_field_transport :
(∀ (c : Bool) (U : SmoothField), ContDiff ℝ ∞ (coordinateField c (fun (q : S4) => U q))) ∧
(∀ (c : Bool) (U : NativeVectorField) (x : E4),
 KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (coordinateField c U x) = U (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x)) := by
  constructor
  · intro c U
    have h := ContMDiff.mpullback_vectorField U.contMDiff
      (S4StereographicMetric.sphereMap_smooth c ∞)
      (fun x => (actual_chart_derivative_inverse c x).1) (by simp)
    have h' := contMDiff_vectorSpace_iff_contDiff.mp h
    rw [coordinateField_eq_mpullback]
    exact h'
  · intro c U x
    have h := (actual_chart_derivative_inverse c x).1.self_apply_inverse
      (U (S4StereographicMetric.sphereMap c x))
    simpa [S4StereographicMetric.nativeTangent, coordinateField,
      VectorField.mpullback] using h

theorem coordinate_bracket_transport :
∀ (c : Bool) (U V : SmoothField) (x : E4),
 coordinateField c (VectorField.mlieBracket (𝓡 4) (fun (q : S4) => U q) (fun (q : S4) => V q)) x = VectorField.lieBracket ℝ (coordinateField c (fun (q : S4) => U q)) (coordinateField c (fun (q : S4) => V q)) x ∧
 KnotHolonomy.ProofExecution20261113.S4StereographicMetric.nativeTangent c x (VectorField.lieBracket ℝ (coordinateField c (fun (q : S4) => U q)) (coordinateField c (fun (q : S4) => V q)) x) =
   (VectorField.mlieBracket (𝓡 4) (fun (q : S4) => U q) (fun (q : S4) => V q)) (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) := by
  intro c U V x
  have h := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E4)) (I' := 𝓡 4)
    (f := S4StereographicMetric.sphereMap c) (x₀ := x)
    U.mdifferentiableAt V.mdifferentiableAt
    (S4StereographicMetric.sphereMap_smooth c ∞).contMDiffAt (by simp)
  have h' : coordinateField c (VectorField.mlieBracket (𝓡 4)
      (fun (q : S4) => U q) (fun (q : S4) => V q)) x =
      VectorField.lieBracket ℝ (coordinateField c (fun (q : S4) => U q))
        (coordinateField c (fun (q : S4) => V q)) x := by
    simp only [coordinateField_eq_mpullback]
    simpa [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ] using h
  constructor
  · exact h'
  · rw [← h']
    exact coordinate_field_transport.2 c
      (VectorField.mlieBracket (𝓡 4) (fun q => U q) (fun q => V q)) x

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

private theorem chart_covariant_smooth (c : Bool) (V : E4 → E4) (ψ : E4 → H4)
    (hV : ContDiff ℝ ∞ V) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (S4NativeChartCurvature.chartCovariant c V ψ) := by
  have hd := (hψ.fderiv_right (by simp)).clm_apply hV
  have ha := (actionCLM.contDiff.comp (coefficient_smooth c V hV)).clm_apply hψ
  change ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x (V x) +
    S4GrassmannConnection.act
      (S4GrassmannConnection.connectionForm (S4StereographicMetric.sphereMap c x)
        (S4StereographicMetric.nativeTangent c x (V x))) (ψ x))
  simpa only [Function.comp_def, actionCLM_apply] using hd.add ha

theorem native_covariant_smooth :
∀ (U : SmoothField) (ψ : S4 → H4)
 (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ ψ),
 ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ (nativeCovariantAlong (fun (q : S4) => U q) ψ) := by
  intro U ψ hψ p
  obtain ⟨c, hp⟩ := chart_cover p
  let Vc := coordinateField c (fun q => U q)
  let ψc : E4 → H4 := fun y => ψ (S4StereographicMetric.sphereMap c y)
  have hV : ContDiff ℝ ∞ Vc := coordinate_field_transport.1 c U
  have hψc : ContDiff ℝ ∞ ψc :=
    (hψ.comp (S4StereographicMetric.sphereMap_smooth c ∞)).contDiff
  have hinv := (chart_smooth_on c).contMDiffAt ((chartOPH c).open_source.mem_nhds hp)
  have hc := (chart_covariant_smooth c Vc ψc hV hψc).contMDiff.contMDiffAt (x := chartOPH c p)
  have hcomp := hc.comp p hinv
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(chartOPH c).open_source.mem_nhds hp] with q hq
  have h := S4NativeChartCurvature.actual_connection_pullback c Vc ψ hψ (chartOPH c q)
  have ht := coordinate_field_transport.2 c (fun q => U q) (chartOPH c q)
  rw [ht, chart_left c q hq] at h
  simpa [Function.comp_def, Vc, ψc, nativeCovariantAlong] using h.symm

theorem native_curvature_transport :
∀ (c : Bool) (U V : SmoothField) (ψ : S4 → H4)
 (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ ψ) (x : E4),
 nativeCurvature (fun (q : S4) => U q) (fun (q : S4) => V q) ψ (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c x) =
 KnotHolonomy.ProofExecution20261113.S4NativeChartCurvature.chartCurvature c (coordinateField c (fun (q : S4) => U q)) (coordinateField c (fun (q : S4) => V q))
   (fun (y : E4) => ψ (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.sphereMap c y)) x := by
  intro c U V ψ hψ x
  let Uc := coordinateField c (fun q => U q)
  let Vc := coordinateField c (fun q => V q)
  let ψc : E4 → H4 := fun y => ψ (S4StereographicMetric.sphereMap c y)
  have hpull (W : SmoothField) :
      S4NativeChartCurvature.chartCovariant c (coordinateField c (fun q => W q)) ψc =
        (fun y => nativeCovariantAlong (fun q => W q) ψ (S4StereographicMetric.sphereMap c y)) := by
    funext y
    have h := S4NativeChartCurvature.actual_connection_pullback c
      (coordinateField c (fun q => W q)) ψ hψ y
    rw [coordinate_field_transport.2 c (fun q => W q) y] at h
    exact h
  have hVU : S4NativeChartCurvature.chartCovariant c Uc
      (S4NativeChartCurvature.chartCovariant c Vc ψc) x =
      nativeCovariantAlong (fun q => U q) (nativeCovariantAlong (fun q => V q) ψ)
        (S4StereographicMetric.sphereMap c x) := by
    rw [show S4NativeChartCurvature.chartCovariant c Vc ψc = _ from hpull V]
    have h := S4NativeChartCurvature.actual_connection_pullback c Uc
      (nativeCovariantAlong (fun q => V q) ψ) (native_covariant_smooth V ψ hψ) x
    rw [coordinate_field_transport.2 c (fun q => U q) x] at h
    exact h
  have hUV : S4NativeChartCurvature.chartCovariant c Vc
      (S4NativeChartCurvature.chartCovariant c Uc ψc) x =
      nativeCovariantAlong (fun q => V q) (nativeCovariantAlong (fun q => U q) ψ)
        (S4StereographicMetric.sphereMap c x) := by
    rw [show S4NativeChartCurvature.chartCovariant c Uc ψc = _ from hpull U]
    have h := S4NativeChartCurvature.actual_connection_pullback c Vc
      (nativeCovariantAlong (fun q => U q) ψ) (native_covariant_smooth U ψ hψ) x
    rw [coordinate_field_transport.2 c (fun q => V q) x] at h
    exact h
  have hB : S4NativeChartCurvature.chartCovariant c (VectorField.lieBracket ℝ Uc Vc) ψc x =
      nativeCovariantAlong (VectorField.mlieBracket (𝓡 4) (fun q => U q) (fun q => V q))
        ψ (S4StereographicMetric.sphereMap c x) := by
    have h := S4NativeChartCurvature.actual_connection_pullback c
      (VectorField.lieBracket ℝ Uc Vc) ψ hψ x
    rw [(coordinate_bracket_transport c U V x).2] at h
    exact h
  change nativeCovariantAlong (fun q => U q) (nativeCovariantAlong (fun q => V q) ψ)
      (S4StereographicMetric.sphereMap c x) -
    nativeCovariantAlong (fun q => V q) (nativeCovariantAlong (fun q => U q) ψ)
      (S4StereographicMetric.sphereMap c x) -
    nativeCovariantAlong (VectorField.mlieBracket (𝓡 4) (fun q => U q) (fun q => V q)) ψ
      (S4StereographicMetric.sphereMap c x) = _
  rw [← hVU, ← hUV, ← hB]
  rfl

theorem native_curvature_identification :
∀ (U V : SmoothField) (ψ : S4 → H4)
 (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ ψ) (p : S4),
 nativeCurvature (fun (q : S4) => U q) (fun (q : S4) => V q) ψ p =
 KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act
   (KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector.finiteCurvature p (U p) (V p)) (ψ p) := by
  intro U V ψ hψ p
  obtain ⟨c, hp⟩ := chart_cover p
  let x := chartOPH c p
  have heq : S4StereographicMetric.sphereMap c x = p := chart_left c p hp
  have hψc : ContDiff ℝ ∞ (fun y : E4 => ψ (S4StereographicMetric.sphereMap c y)) := by
    exact (hψ.comp (S4StereographicMetric.sphereMap_smooth c ∞)).contDiff
  have h := S4NativeChartCurvature.chart_curvature_identification c
    (coordinateField c (fun q => U q)) (coordinateField c (fun q => V q))
    (fun y => ψ (S4StereographicMetric.sphereMap c y))
    (coordinate_field_transport.1 c U) (coordinate_field_transport.1 c V) hψc x
  rw [coordinate_field_transport.2 c (fun q => U q) x,
    coordinate_field_transport.2 c (fun q => V q) x] at h
  rw [← heq, native_curvature_transport c U V ψ hψ x]
  exact h

theorem native_curvature_point_values :
∀ (U V U' V' : SmoothField) (ψ ψ' : S4 → H4)
 (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ ψ)
 (hψ' : ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ ψ') (p : S4)
 (hU : U p = U' p) (hV : V p = V' p) (hval : ψ p = ψ' p),
 nativeCurvature (fun (q : S4) => U q) (fun (q : S4) => V q) ψ p =
 nativeCurvature (fun (q : S4) => U' q) (fun (q : S4) => V' q) ψ' p := by
  intro U V U' V' ψ ψ' hψ hψ' p hU hV hval
  rw [native_curvature_identification U V ψ hψ p,
    native_curvature_identification U' V' ψ' hψ' p, hU, hV, hval]

private theorem act_vector_sub (m : Mat4) (z w : H4) :
    S4GrassmannConnection.act m (z - w) =
      S4GrassmannConnection.act m z - S4GrassmannConnection.act m w := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_sub]

theorem native_chiral_curvature :
(∀ (U V : SmoothField) (s : SecPlus) (p : S4),
 KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pplus p)
   (nativeCurvature (fun (q : S4) => U q) (fun (q : S4) => V q) (fun (q : S4) => (s q : H4)) p) =
   nativeCurvature (fun (q : S4) => U q) (fun (q : S4) => V q) (fun (q : S4) => (s q : H4)) p ∧
 nativeCurvature (fun (q : S4) => U q) (fun (q : S4) => V q) (fun (q : S4) => (s q : H4)) p =
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act
     (KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector.finiteCurvature p (U p) (V p)) (s p : H4)) ∧
(∀ (U V : SmoothField) (s : SecMinus) (p : S4),
 KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pminus p)
   (nativeCurvature (fun (q : S4) => U q) (fun (q : S4) => V q) (fun (q : S4) => (s q : H4)) p) =
   nativeCurvature (fun (q : S4) => U q) (fun (q : S4) => V q) (fun (q : S4) => (s q : H4)) p ∧
 nativeCurvature (fun (q : S4) => U q) (fun (q : S4) => V q) (fun (q : S4) => (s q : H4)) p =
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act
     (KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector.finiteCurvature p (U p) (V p)) (s p : H4)) := by
  constructor
  · intro U V s p
    let ψ : S4 → H4 := fun q => (s q : H4)
    have hψ : ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ ψ := by
      simpa only [ψ, S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using
        ((S4NativeSpinBundles.nativePlus_embedding_smooth.comp s.contMDiff).snd)
    have hfirst (W : NativeVectorField) (q : S4) :
        S4GrassmannConnection.act (S4AmbientClifford.Pplus q)
          (nativeCovariantAlong W ψ q) = nativeCovariantAlong W ψ q := by
      exact (S4GrassmannConnection.projector_preservation q (W q) ψ
        (hψ.mdifferentiableAt (by simp))).1 (fun r => (s r).property)
    have hVU : S4GrassmannConnection.act (S4AmbientClifford.Pplus p)
        (nativeCovariantAlong (fun q => U q) (nativeCovariantAlong (fun q => V q) ψ) p) =
        nativeCovariantAlong (fun q => U q) (nativeCovariantAlong (fun q => V q) ψ) p := by
      exact (S4GrassmannConnection.projector_preservation p (U p)
        (nativeCovariantAlong (fun q => V q) ψ)
        ((native_covariant_smooth V ψ hψ).mdifferentiableAt (by simp))).1
        (fun q => hfirst (fun r => V r) q)
    have hUV : S4GrassmannConnection.act (S4AmbientClifford.Pplus p)
        (nativeCovariantAlong (fun q => V q) (nativeCovariantAlong (fun q => U q) ψ) p) =
        nativeCovariantAlong (fun q => V q) (nativeCovariantAlong (fun q => U q) ψ) p := by
      exact (S4GrassmannConnection.projector_preservation p (V p)
        (nativeCovariantAlong (fun q => U q) ψ)
        ((native_covariant_smooth U ψ hψ).mdifferentiableAt (by simp))).1
        (fun q => hfirst (fun r => U r) q)
    have hB := hfirst (VectorField.mlieBracket (𝓡 4) (fun q => U q) (fun q => V q)) p
    constructor
    · change S4GrassmannConnection.act (S4AmbientClifford.Pplus p)
        (nativeCurvature (fun q => U q) (fun q => V q) ψ p) = _
      simp only [nativeCurvature, act_vector_sub, hVU, hUV, hB]
      rfl
    · exact native_curvature_identification U V ψ hψ p
  · intro U V s p
    let ψ : S4 → H4 := fun q => (s q : H4)
    have hψ : ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ ψ := by
      simpa only [ψ, S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using
        ((S4NativeSpinBundles.nativeMinus_embedding_smooth.comp s.contMDiff).snd)
    have hfirst (W : NativeVectorField) (q : S4) :
        S4GrassmannConnection.act (S4AmbientClifford.Pminus q)
          (nativeCovariantAlong W ψ q) = nativeCovariantAlong W ψ q := by
      exact (S4GrassmannConnection.projector_preservation q (W q) ψ
        (hψ.mdifferentiableAt (by simp))).2 (fun r => (s r).property)
    have hVU : S4GrassmannConnection.act (S4AmbientClifford.Pminus p)
        (nativeCovariantAlong (fun q => U q) (nativeCovariantAlong (fun q => V q) ψ) p) =
        nativeCovariantAlong (fun q => U q) (nativeCovariantAlong (fun q => V q) ψ) p := by
      exact (S4GrassmannConnection.projector_preservation p (U p)
        (nativeCovariantAlong (fun q => V q) ψ)
        ((native_covariant_smooth V ψ hψ).mdifferentiableAt (by simp))).2
        (fun q => hfirst (fun r => V r) q)
    have hUV : S4GrassmannConnection.act (S4AmbientClifford.Pminus p)
        (nativeCovariantAlong (fun q => V q) (nativeCovariantAlong (fun q => U q) ψ) p) =
        nativeCovariantAlong (fun q => V q) (nativeCovariantAlong (fun q => U q) ψ) p := by
      exact (S4GrassmannConnection.projector_preservation p (V p)
        (nativeCovariantAlong (fun q => U q) ψ)
        ((native_covariant_smooth U ψ hψ).mdifferentiableAt (by simp))).2
        (fun q => hfirst (fun r => U r) q)
    have hB := hfirst (VectorField.mlieBracket (𝓡 4) (fun q => U q) (fun q => V q)) p
    constructor
    · change S4GrassmannConnection.act (S4AmbientClifford.Pminus p)
        (nativeCurvature (fun q => U q) (fun q => V q) ψ p) = _
      simp only [nativeCurvature, act_vector_sub, hVU, hUV, hB]
      rfl
    · exact native_curvature_identification U V ψ hψ p

end KnotHolonomy.ProofExecution20261113.S4NativeGlobalCurvature
