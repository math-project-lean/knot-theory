import KnotHolonomy.ProofExecution20261113.S4NativeGaugeCurvatureBivector
import KnotHolonomy.ProofExecution20261113.S4ExtendingCoordinateVectorTests
import KnotHolonomy.ProofExecution20261113.S4StereographicCotangentFrame
import KnotHolonomy.ProofExecution20261113.S4FundamentalConnectionCoordinates
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4NativeStereographicGaugeCurvature

open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B555:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

open S4StereographicMetric

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

set_option backward.isDefEq.respectTransparency false in
private theorem sphere_derivative_invertible (c : Bool) (x : E4) :
    (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x).IsInvertible := by
  classical
  let D := mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hKernel (w : TangentSpace 𝓘(ℝ, E4) x) (hw : D w = 0) : w = 0 := by
    let z : E4 := e w
    have hTangent : nativeTangent c x z = 0 := by
      change D (e.symm (e w)) = 0
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
    have hRoundZero : roundInner (sphereMap c x) 0 0 = 0 := by
      simp [roundInner]
    have hMetric := (native_metric c x z z).2.2
    rw [hTangent, hRoundZero, real_inner_self_eq_norm_sq] at hMetric
    by_contra hne
    have hz : z ≠ 0 := by
      intro hz
      apply hne
      exact e.injective (hz.trans (map_zero e).symm)
    exact (ne_of_gt (mul_pos (sq_pos_of_pos (conformalFactor_positive x))
      (sq_pos_of_pos (norm_pos_iff.mpr hz)))) hMetric.symm
  have hInj : Function.Injective D := by
    intro v w hvw
    apply sub_eq_zero.mp
    exact hKernel (v - w) (by rw [map_sub, hvw, sub_self])
  have hSurj : Function.Surjective D := by
    intro v
    let q : ℝ := (conformalFactor x ^ 2)⁻¹
    let Y (i : Fin 4) := nativeTangent c x (basis i)
    refine ⟨∑ i : Fin 4, (q * roundInner (sphereMap c x) (Y i) v) • e.symm (basis i), ?_⟩
    rw [map_sum]
    simp only [map_smul]
    exact (S4StereographicCotangentFrame.actual_stereographic_tangent_reconstruction_and_cotangent_energy c x).1 v
  let D0 : E4 →L[ℝ] E4 := D
  let eqv : E4 ≃ₗ[ℝ] E4 := LinearEquiv.ofBijective D0.toLinearMap ⟨hInj, hSurj⟩
  exact ⟨eqv.toContinuousLinearEquiv, rfl⟩

private abbrev sourceDirection (i : Fin 4) (x : E4) : TangentSpace 𝓘(ℝ, E4) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (basis i)

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_coordinate_germ (c : Bool) (x : E4) (i : Fin 4)
    (V : ∀ p : S4, TangentSpace (𝓡 4) p)
    (h : ∀ᶠ y in 𝓝 x, V (sphereMap c y) = nativeTangent c y (basis i)) :
    _root_.VectorField.mpullback 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) V =ᶠ[𝓝 x] sourceDirection i :=
  h.mono fun y hy => by
    rw [_root_.VectorField.mpullback_apply, hy]
    exact (sphere_derivative_invertible c y).inverse_apply_self (sourceDirection i y)

set_option backward.isDefEq.respectTransparency false in
private theorem native_bracket_zero (c : Bool) (x : E4) (i j : Fin 4)
    (V W : ∀ p : S4, TangentSpace (𝓡 4) p)
    (hV : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4)) (sphereMap c x))
    (hW : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => (⟨q, W q⟩ : TangentBundle (𝓡 4) S4)) (sphereMap c x))
    (hVi : ∀ᶠ y in 𝓝 x, V (sphereMap c y) = nativeTangent c y (basis i))
    (hWj : ∀ᶠ y in 𝓝 x, W (sphereMap c y) = nativeTangent c y (basis j)) :
    _root_.VectorField.mlieBracket (𝓡 4) V W (sphereMap c x) = 0 := by
  have hConst : _root_.VectorField.mlieBracket 𝓘(ℝ, E4) (sourceDirection i) (sourceDirection j) x = 0 := by
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin,
      _root_.VectorField.lieBracketWithin_univ]
    change _root_.VectorField.lieBracket ℝ (fun _ : E4 => basis i) (fun _ : E4 => basis j) x = 0
    simp [_root_.VectorField.lieBracket]
  have hPB := _root_.VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E4)) (I' := 𝓡 4)
    (f := sphereMap c) (x₀ := x) hV hW (sphereMap_smooth c 2).contMDiffAt (by simp)
  have hGermEq := (pullback_coordinate_germ c x i V hVi).mlieBracket_vectorField_eq
    (I := 𝓘(ℝ, E4)) (pullback_coordinate_germ c x j W hWj)
  let D := mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x
  have hZero : D.inverse (_root_.VectorField.mlieBracket (𝓡 4) V W (sphereMap c x)) = 0 :=
    hPB.trans (hGermEq.trans hConst)
  have hInv : D.IsInvertible := sphere_derivative_invertible c x
  have hResult := congrArg (fun w : TangentSpace 𝓘(ℝ, E4) x => D w) hZero
  simpa only [hInv.self_apply_inverse, map_zero] using hResult

private theorem gamma_zero (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (a p : S4) :
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a p 0 = 0 := by
  apply Matrix.ext
  intro i j
  simp [S4FundamentalConnectionCoordinates.fundamentalGamma]

set_option backward.isDefEq.respectTransparency false in
private theorem gamma_field_differentiable (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (V : ∀ q : S4, TangentSpace (𝓡 4) q)
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4))) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, M2) (fun q : S4 => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (V q)) p := by
  let chart := S4LocalTwistedCharts.fundamentalChart E a
  let U : Set (TangentBundle (𝓡 4) S4) := (fun t => t.proj) ⁻¹' chart.baseSet
  have hU : IsOpen U :=
    chart.open_baseSet.preimage (FiberBundle.continuous_proj E4 (TangentSpace (𝓡 4)))
  let vp : TangentBundle (𝓡 4) S4 := ⟨p, V p⟩
  have hvp : vp ∈ U := hp
  have hΓ := ((S4FundamentalConnectionCoordinates.fundamental_gamma_smooth E A hA a) vp hvp).contMDiffAt (hU.mem_nhds hvp)
  exact (hΓ.comp p hV.contMDiffAt).mdifferentiableAt (by simp)

run_cmd recordBoundary "SAME_NATIVE_STEREOGRAPHIC_CURVATURE"

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem original_native_gauge_curvature_in_stereographic_coordinates :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
        A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
    (a : S4StereographicMetric.S4) (c : Bool) (x : S4StereographicMetric.E4)
    (hx : S4StereographicMetric.sphereMap c x ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
    let p := S4StereographicMetric.sphereMap c x;
    let Y := fun (i : Fin 4) (y : S4StereographicMetric.E4) =>
      S4StereographicMetric.nativeTangent c y (S4StereographicMetric.basis i);
    let γ := fun (i : Fin 4) (y : S4StereographicMetric.E4) =>
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a (S4StereographicMetric.sphereMap c y)
        (Y i y);
    let K := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hx;
    ∀ i j : Fin 4,
      K (exteriorPower.ιMulti ℝ 2 ![Y i x, Y j x]) =
        fderiv ℝ (γ j) x (S4StereographicMetric.basis i) -
          fderiv ℝ (γ i) x (S4StereographicMetric.basis j) +
            γ i x * γ j x - γ j x * γ i x := by
  intro E A hA hC a c x hx p Y γ K i j
  let chart := S4LocalTwistedCharts.fundamentalChart E a
  let O : Set E4 := sphereMap c ⁻¹' chart.baseSet
  have hO : IsOpen O := chart.open_baseSet.preimage (sphereMap_smooth c ∞).continuous
  have hxO : ({x} : Set E4) ⊆ O := singleton_subset_iff.mpr hx
  obtain ⟨V, U, hV, hU, hKU, _, _, hVValues⟩ :=
    S4ExtendingCoordinateVectorTests.exists_global_coordinate_direction_near_compact
      c {x} O isCompact_singleton hO hxO i
  obtain ⟨W, U', hW, hU', hKU', _, _, hWValues⟩ :=
    S4ExtendingCoordinateVectorTests.exists_global_coordinate_direction_near_compact
      c {x} O isCompact_singleton hO hxO j
  have hxU : x ∈ U := hKU (mem_singleton x)
  have hxU' : x ∈ U' := hKU' (mem_singleton x)
  have hVi : ∀ᶠ y in 𝓝 x, V (sphereMap c y) = nativeTangent c y (basis i) :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy => (hVValues y hy).1
  have hWj : ∀ᶠ y in 𝓝 x, W (sphereMap c y) = nativeTangent c y (basis j) :=
    Filter.eventually_of_mem (hU'.mem_nhds hxU') fun y hy => (hWValues y hy).1
  have hVx : V p = Y i x := (hVValues x hxU).1
  have hWx : W p = Y j x := (hWValues x hxU').1
  have hVD := hV.contMDiffAt (x := p) |>.mdifferentiableAt (by simp)
  have hWD := hW.contMDiffAt (x := p) |>.mdifferentiableAt (by simp)
  have hBracket : _root_.VectorField.mlieBracket (𝓡 4) V W p = 0 :=
    native_bracket_zero c x i j V W hVD hWD hVi hWj
  let g (Z : ∀ q : S4, TangentSpace (𝓡 4) q) (q : S4) : M2 := S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (Z q)
  have hMap : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x :=
    (sphereMap_smooth c ∞).contMDiffAt.mdifferentiableAt (by simp)
  have derivative_value
      (Z : ∀ q : S4, TangentSpace (𝓡 4) q) (r d : Fin 4)
      (hZ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => (⟨q, Z q⟩ : TangentBundle (𝓡 4) S4)))
      (hZr : ∀ᶠ y in 𝓝 x, Z (sphereMap c y) = nativeTangent c y (basis r)) :
      mvfderiv (𝓡 4) (g Z) p (Y d x) = fderiv ℝ (γ r) x (basis d) := by
    have hG : MDifferentiableAt (𝓡 4) 𝓘(ℝ, M2) (g Z) p :=
      gamma_field_differentiable E A hA a p hx Z hZ
    have hChain := mvfderiv_comp_apply x hG hMap (sourceDirection d x)
    have hSame : g Z ∘ sphereMap c =ᶠ[𝓝 x] γ r :=
      hZr.mono fun y hy => congrArg (S4FundamentalConnectionCoordinates.fundamentalGamma E A a (sphereMap c y)) hy
    have hDeriv := hSame.mfderiv_eq (I := 𝓘(ℝ, E4)) (I' := 𝓘(ℝ, M2))
    calc
      _ = mvfderiv 𝓘(ℝ, E4) (g Z ∘ sphereMap c) x (sourceDirection d x) := hChain.symm
      _ = mvfderiv 𝓘(ℝ, E4) (γ r) x (sourceDirection d x) :=
        congrArg (fun L : TangentSpace 𝓘(ℝ, E4) x →L[ℝ] M2 => L (sourceDirection d x)) hDeriv
      _ = _ := by
        rw [mvfderiv_eq_fderiv]
        rfl
  have hDRight := derivative_value W j i hW hWj
  have hDLeft := derivative_value V i j hV hVi
  have hGi : g V p = γ i x := congrArg (S4FundamentalConnectionCoordinates.fundamentalGamma E A a p) hVx
  have hGj : g W p = γ j x := congrArg (S4FundamentalConnectionCoordinates.fundamentalGamma E A a p) hWx
  have hCurv := (S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors_exact
    E A hA hC a p hx).2.2.1 V W hVD hWD
  change K (exteriorPower.ιMulti ℝ 2 ![V p, W p]) =
    mvfderiv (𝓡 4) (g W) p (V p) - mvfderiv (𝓡 4) (g V) p (W p) -
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a p (_root_.VectorField.mlieBracket (𝓡 4) V W p) +
        g V p * g W p - g W p * g V p at hCurv
  simpa only [hBracket, gamma_zero, sub_zero, hVx, hWx, hDRight, hDLeft, hGi, hGj] using hCurv

run_cmd recordBoundary "SAME_NATIVE_STEREOGRAPHIC_CURVATURE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeStereographicGaugeCurvature
