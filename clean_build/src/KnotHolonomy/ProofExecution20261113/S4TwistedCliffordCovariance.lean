import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4TwistedCliffordCovariance

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford
open S4NativeProjectedConnection (projectedConnection)
open S4NativeSpinCovariantDerivative (spinConnectionPlus spinConnectionMinus
  native_spin_data_values native_spin_local_agreement)

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:NATIVE_BEGIN:NOT_PASS"; e.flush

private theorem projector_add (a : S4GrassmannConnection.M) (x y : H4) :
    S4GrassmannConnection.act a (x + y) =
      S4GrassmannConnection.act a x + S4GrassmannConnection.act a y := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_add]

theorem native_spin_clifford_covariance :
(∀ (V : (q : S4) → TangentSpace (𝓡 4) q) (σ : (q : S4) → NativePlus q) (p : S4),
MDifferentiableAt (𝓡 4) (𝓡 4).tangent (fun q : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 q (V q)) p →
MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p →
∀ (u : TangentSpace (𝓡 4) p),
S4NativeSpinCovariantDerivative.spinConnectionMinus (fun q => S4NativeSpinBundles.nativeCliffordPlus q (V q) (σ q)) p u =
S4NativeSpinBundles.nativeCliffordPlus p (S4NativeProjectedConnection.projectedConnection V p u) (σ p) +
S4NativeSpinBundles.nativeCliffordPlus p (V p) (S4NativeSpinCovariantDerivative.spinConnectionPlus σ p u)) ∧
(∀ (V : (q : S4) → TangentSpace (𝓡 4) q) (σ : (q : S4) → NativeMinus q) (p : S4),
MDifferentiableAt (𝓡 4) (𝓡 4).tangent (fun q : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 q (V q)) p →
MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p →
∀ (u : TangentSpace (𝓡 4) p),
S4NativeSpinCovariantDerivative.spinConnectionPlus (fun q => S4NativeSpinBundles.nativeCliffordMinus q (V q) (σ q)) p u =
S4NativeSpinBundles.nativeCliffordMinus p (S4NativeProjectedConnection.projectedConnection V p u) (σ p) +
S4NativeSpinBundles.nativeCliffordMinus p (V p) (S4NativeSpinCovariantDerivative.spinConnectionMinus σ p u)) := by
  constructor
  · intro V σ p hV hσ u
    have he : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H4))
        (nativeEmbedding S4AmbientClifford.Pplus ∘
          (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q))) p := by
      exact (nativePlus_embedding_smooth.mdifferentiableAt
        (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
    have hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) (fun q : S4 => (σ q : H4)) p := by
      simpa only [nativeEmbedding, Function.comp_def] using he.snd
    have hc := S4NativeProjectedConnection.clifford_product_compatibility V
      (fun q : S4 => (σ q : H4)) p hV hψ u
    have hinput : (fun q : S4 => (nativeCliffordPlus q (V q) (σ q) : H4)) =
        (fun q : S4 => S4GrassmannConnection.act
          (S4NativeClifford.nativeClifford q (V q)) (σ q : H4)) :=
      funext fun q => (nativeClifford_action_values q (V q)).1 (σ q)
    let a := nativeCliffordPlus p (projectedConnection V p u) (σ p)
    let b := nativeCliffordPlus p (V p) (spinConnectionPlus σ p u)
    have ha : (a : H4) = S4GrassmannConnection.act
        (S4NativeClifford.nativeClifford p (projectedConnection V p u)) (σ p : H4) :=
      (nativeClifford_action_values p (projectedConnection V p u)).1 (σ p)
    have hb : (b : H4) = S4GrassmannConnection.act
        (S4NativeClifford.nativeClifford p (V p)) (spinConnectionPlus σ p u : H4) :=
      (nativeClifford_action_values p (V p)).1 (spinConnectionPlus σ p u)
    rw [← native_spin_local_agreement.1 σ p hσ u, ← hinput, ← ha, ← hb] at hc
    apply Subtype.ext
    change (spinConnectionMinus (fun q => nativeCliffordPlus q (V q) (σ q)) p u : H4) =
      (a : H4) + (b : H4)
    have hprojection := congrFun (congrFun (congrFun native_spin_data_values.2
      (fun q => nativeCliffordPlus q (V q) (σ q))) p) u
    have hPa : S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (a : H4) = a :=
      a.property
    have hPb : S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (b : H4) = b :=
      b.property
    rw [hprojection, hc, projector_add, hPa, hPb]
  · intro V σ p hV hσ u
    have he : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H4))
        (nativeEmbedding S4AmbientClifford.Pminus ∘
          (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q))) p := by
      exact (nativeMinus_embedding_smooth.mdifferentiableAt
        (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
    have hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) (fun q : S4 => (σ q : H4)) p := by
      simpa only [nativeEmbedding, Function.comp_def] using he.snd
    have hc := S4NativeProjectedConnection.clifford_product_compatibility V
      (fun q : S4 => (σ q : H4)) p hV hψ u
    have hinput : (fun q : S4 => (nativeCliffordMinus q (V q) (σ q) : H4)) =
        (fun q : S4 => S4GrassmannConnection.act
          (S4NativeClifford.nativeClifford q (V q)) (σ q : H4)) :=
      funext fun q => (nativeClifford_action_values q (V q)).2 (σ q)
    let a := nativeCliffordMinus p (projectedConnection V p u) (σ p)
    let b := nativeCliffordMinus p (V p) (spinConnectionMinus σ p u)
    have ha : (a : H4) = S4GrassmannConnection.act
        (S4NativeClifford.nativeClifford p (projectedConnection V p u)) (σ p : H4) :=
      (nativeClifford_action_values p (projectedConnection V p u)).2 (σ p)
    have hb : (b : H4) = S4GrassmannConnection.act
        (S4NativeClifford.nativeClifford p (V p)) (spinConnectionMinus σ p u : H4) :=
      (nativeClifford_action_values p (V p)).2 (spinConnectionMinus σ p u)
    rw [← native_spin_local_agreement.2 σ p hσ u, ← hinput, ← ha, ← hb] at hc
    apply Subtype.ext
    change (spinConnectionPlus (fun q => nativeCliffordMinus q (V q) (σ q)) p u : H4) =
      (a : H4) + (b : H4)
    have hprojection := congrFun (congrFun (congrFun native_spin_data_values.1
      (fun q => nativeCliffordMinus q (V q) (σ q))) p) u
    have hPa : S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (a : H4) = a :=
      a.property
    have hPb : S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (b : H4) = b :=
      b.property
    rw [hprojection, hc, projector_add, hPa, hPb]

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:NATIVE_END:NOT_PASS"; e.flush

set_option maxHeartbeats 250000

private abbrev T4 := TangentBundle (𝓡 4) S4

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:NATIVE_SMOOTH_BEGIN:NOT_PASS"; e.flush

-- Real linear operator descriptions keep the original entrywise model norms.
private theorem ambient_tangent_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, S4OutwardNativeOrientation.E5) ∞
      (fun t : T4 => S4OutwardNativeOrientation.ambientColumn t.proj t.snd) := by
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ, S4OutwardNativeOrientation.E5) ∞
      ((↑) : S4 → S4OutwardNativeOrientation.E5) := contMDiff_coe_sphere
  have ht : ContMDiff (𝓡 4).tangent (𝓘(ℝ, S4OutwardNativeOrientation.E5)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, S4OutwardNativeOrientation.E5)
        ((↑) : S4 → S4OutwardNativeOrientation.E5)) :=
    hi.contMDiff_tangentMap (by simp)
  have hs : ContMDiff (𝓘(ℝ, S4OutwardNativeOrientation.E5)).tangent
      𝓘(ℝ, S4OutwardNativeOrientation.E5) ∞
      (fun z : TangentBundle 𝓘(ℝ, S4OutwardNativeOrientation.E5)
        S4OutwardNativeOrientation.E5 => z.2) :=
    contMDiff_snd_tangentBundle_modelSpace _ _
  have heq : (fun t : T4 =>
      (tangentMap (𝓡 4) 𝓘(ℝ, S4OutwardNativeOrientation.E5)
        ((↑) : S4 → S4OutwardNativeOrientation.E5) t).2) =
      (fun t : T4 => S4OutwardNativeOrientation.ambientColumn t.proj t.snd) := by
    funext t
    cases t
    rfl
  simpa only [Function.comp_def, heq] using hs.comp ht

private def gammaLinearLocal : S4OutwardNativeOrientation.E5 →ₗ[ℝ] Mat4 where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

private def gammaContinuousLocal : S4OutwardNativeOrientation.E5 →L[ℝ] Mat4 :=
  gammaLinearLocal.toContinuousLinearMap

private theorem gamma_ambient_tangent_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, Mat4) ∞
      (fun t : T4 => S4AmbientClifford.G
        (S4OutwardNativeOrientation.ambientColumn t.proj t.snd)) := by
  simpa [gammaContinuousLocal, gammaLinearLocal, Function.comp_def] using
    gammaContinuousLocal.contMDiff.comp ambient_tangent_smooth

private def frameBackwardLinear (F : Mat42) : H4 →ₗ[ℝ] H2 where
  toFun := frameBackward F
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    simp [frameBackward, Matrix.mulVec_add]
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [frameBackward, Matrix.mulVec, Finset.mul_sum]

private def frameBackwardOperatorLinear : Mat42 →ₗ[ℝ] (H4 →L[ℝ] H2) where
  toFun F := (frameBackwardLinear F).toContinuousLinearMap
  map_add' F G := by
    ext z i
    simp [frameBackwardLinear, frameBackward, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_mul]
  map_smul' a F := by
    ext z i
    simp [frameBackwardLinear, frameBackward, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private def frameBackwardOperator : Mat42 →L[ℝ] (H4 →L[ℝ] H2) :=
  frameBackwardOperatorLinear.toContinuousLinearMap

private theorem frameBackwardOperator_apply (F : Mat42) (z : H4) :
    frameBackwardOperator F z = frameBackward F z := by
  rfl

private def ambientActionLinear (C : Mat4) : H4 →ₗ[ℝ] H4 where
  toFun := act C
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    simp [act, S4ProjectorFrames.pact, Matrix.mulVec_add]
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [act, S4ProjectorFrames.pact, Matrix.mulVec, Finset.mul_sum]

private def ambientActionOperatorLinear : Mat4 →ₗ[ℝ] (H4 →L[ℝ] H4) where
  toFun C := (ambientActionLinear C).toContinuousLinearMap
  map_add' C D := by
    ext z i
    simp [ambientActionLinear, act, S4ProjectorFrames.pact, Matrix.mulVec,
      dotProduct, Finset.sum_add_distrib, add_mul]
  map_smul' a C := by
    ext z i
    simp [ambientActionLinear, act, S4ProjectorFrames.pact, Matrix.mulVec,
      dotProduct, Finset.mul_sum, mul_assoc]

private def ambientActionOperator : Mat4 →L[ℝ] (H4 →L[ℝ] H4) :=
  ambientActionOperatorLinear.toContinuousLinearMap

private def matrixMulRightLinear (A : Mat4) : Mat4 →ₗ[ℝ] Mat4 where
  toFun := fun B => A * B
  map_add' B C := Matrix.mul_add A B C
  map_smul' r B := by simp [Matrix.mul_smul]

private def matrixMulOperatorLinear : Mat4 →ₗ[ℝ] (Mat4 →L[ℝ] Mat4) where
  toFun A := (matrixMulRightLinear A).toContinuousLinearMap
  map_add' A B := by
    ext C i j
    simp [matrixMulRightLinear, Matrix.add_mul]
  map_smul' r A := by
    ext C i j
    simp [matrixMulRightLinear, Matrix.smul_mul]

private def matrixMulOperator : Mat4 →L[ℝ] (Mat4 →L[ℝ] Mat4) :=
  matrixMulOperatorLinear.toContinuousLinearMap

private theorem native_matrix_tangent_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, Mat4) ∞
      (fun t : T4 => S4NativeClifford.nativeClifford t.proj t.snd) := by
  have hp : ContMDiff (𝓡 4).tangent 𝓘(ℝ, S4OutwardNativeOrientation.E5) ∞
      (fun t : T4 => (t.proj : S4OutwardNativeOrientation.E5)) := by
    exact contMDiff_coe_sphere.comp (contMDiff_proj (TangentSpace (𝓡 4)))
  have hg := gammaContinuousLocal.contMDiff.comp hp
  have hm := matrixMulOperator.contMDiff.comp hg
  have ha := hm.clm_apply gamma_ambient_tangent_smooth
  simpa [matrixMulOperator, matrixMulOperatorLinear, matrixMulRightLinear,
    gammaContinuousLocal, gammaLinearLocal, S4NativeClifford.nativeClifford,
    Function.comp_def] using ha

private theorem frameBackward_smooth_at {F : S4 → Mat42} {ζ : S4 → H4} {p : S4}
    (hF : ContMDiffAt (𝓡 4) 𝓘(ℝ, Mat42) ∞ F p)
    (hζ : ContMDiffAt (𝓡 4) 𝓘(ℝ, H4) ∞ ζ p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ (fun q => frameBackward (F q) (ζ q)) p := by
  have h := (frameBackwardOperator.contDiff.contMDiff.contMDiffAt.comp p hF).clm_apply hζ
  simpa only [Function.comp_def, frameBackwardOperator_apply] using h

private theorem north_hemisphere_open : IsOpen S4ProjectorFrames.UN := by
  apply isOpen_lt continuous_const
  exact (PiLp.continuous_apply 2 _ (0 : Fin 5)).comp continuous_subtype_val

private theorem south_hemisphere_open : IsOpen S4ProjectorFrames.US := by
  apply isOpen_lt _ continuous_const
  exact (PiLp.continuous_apply 2 _ (0 : Fin 5)).comp continuous_subtype_val

private theorem nativePlus_smooth_of_ambient_at (ζ : (q : S4) → NativePlus q) (p : S4)
    (hζ : ContMDiffAt (𝓡 4) 𝓘(ℝ, H4) ∞ (fun q : S4 => (ζ q : H4)) p) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (ζ q)) p := by
  classical
  rw [Bundle.contMDiffAt_section]
  by_cases hN : p ∈ S4ProjectorFrames.UN
  · have he : FiberBundle.trivializationAt H2 NativePlus p =
        nativeNorth S4AmbientClifford.Pplus actualPlusAtlas := by
      change (if p ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hN, plusAtlasInstance, minusAtlasInstance]
    rw [he]
    exact frameBackward_smooth_at
      (S4ProjectorFrames.frame_transition_smoothness.1.contMDiffAt
        (north_hemisphere_open.mem_nhds hN)) hζ
  · have hS : p ∈ S4ProjectorFrames.US := by
      have h : p ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by
        rw [hemisphere_cover]
        trivial
      exact h.resolve_left hN
    have he : FiberBundle.trivializationAt H2 NativePlus p =
        nativeSouth S4AmbientClifford.Pplus actualPlusAtlas := by
      change (if p ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hN, plusAtlasInstance, minusAtlasInstance]
    rw [he]
    exact frameBackward_smooth_at
      (S4ProjectorFrames.frame_transition_smoothness.2.2.1.contMDiffAt
        (south_hemisphere_open.mem_nhds hS)) hζ

private theorem nativeMinus_smooth_of_ambient_at (ζ : (q : S4) → NativeMinus q) (p : S4)
    (hζ : ContMDiffAt (𝓡 4) 𝓘(ℝ, H4) ∞ (fun q : S4 => (ζ q : H4)) p) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (ζ q)) p := by
  classical
  rw [Bundle.contMDiffAt_section]
  by_cases hN : p ∈ S4ProjectorFrames.UN
  · have he : FiberBundle.trivializationAt H2 NativeMinus p =
        nativeNorth S4AmbientClifford.Pminus actualMinusAtlas := by
      change (if p ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hN, plusAtlasInstance, minusAtlasInstance]
    rw [he]
    exact frameBackward_smooth_at
      (S4ProjectorFrames.frame_transition_smoothness.2.1.contMDiffAt
        (north_hemisphere_open.mem_nhds hN)) hζ
  · have hS : p ∈ S4ProjectorFrames.US := by
      have h : p ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by
        rw [hemisphere_cover]
        trivial
      exact h.resolve_left hN
    have he : FiberBundle.trivializationAt H2 NativeMinus p =
        nativeSouth S4AmbientClifford.Pminus actualMinusAtlas := by
      change (if p ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hN, plusAtlasInstance, minusAtlasInstance]
    rw [he]
    exact frameBackward_smooth_at
      (S4ProjectorFrames.frame_transition_smoothness.2.2.2.1.contMDiffAt
        (south_hemisphere_open.mem_nhds hS)) hζ

private theorem native_clifford_plus_smooth_on {U : Set S4} (hU : IsOpen U)
    (V : (q : S4) → TangentSpace (𝓡 4) q) (s : (q : S4) → NativePlus q)
    (hV : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q)) U)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 (E := NativePlus) q (s q)) U) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 (E := NativeMinus) q
        (nativeCliffordPlus q (V q) (s q))) U := by
  intro p hp
  have hmem := hU.mem_nhds hp
  have hC : ContMDiffAt (𝓡 4) 𝓘(ℝ, Mat4) ∞
      ((fun t : T4 => S4NativeClifford.nativeClifford t.proj t.snd) ∘
        (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q))) p :=
    native_matrix_tangent_smooth.contMDiffAt.comp p (hV.contMDiffAt hmem)
  have he : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H4)) ∞
      (nativeEmbedding S4AmbientClifford.Pplus ∘
        (fun q : S4 => Bundle.TotalSpace.mk' H2 (E := NativePlus) q (s q))) p :=
    nativePlus_embedding_smooth.contMDiffAt.comp p (hs.contMDiffAt hmem)
  have hψ : ContMDiffAt (𝓡 4) 𝓘(ℝ, H4) ∞ (fun q : S4 => (s q : H4)) p := by
    simpa only [nativeEmbedding, Function.comp_def] using he.snd
  have hop : ContMDiffAt (𝓡 4) 𝓘(ℝ, H4 →L[ℝ] H4) ∞
      (fun q : S4 => ambientActionOperator (S4NativeClifford.nativeClifford q (V q))) p :=
    ambientActionOperator.contMDiff.contMDiffAt.comp p hC
  have hζ := hop.clm_apply hψ
  have hvalue : (fun q : S4 => (nativeCliffordPlus q (V q) (s q) : H4)) =
      (fun q : S4 => ambientActionOperator (S4NativeClifford.nativeClifford q (V q)) (s q : H4)) :=
    funext fun q => (nativeClifford_action_values q (V q)).1 (s q)
  refine (nativeMinus_smooth_of_ambient_at (fun q => nativeCliffordPlus q (V q) (s q)) p ?_).contMDiffWithinAt
  rw [hvalue]
  exact hζ

private theorem native_clifford_minus_smooth_on {U : Set S4} (hU : IsOpen U)
    (V : (q : S4) → TangentSpace (𝓡 4) q) (s : (q : S4) → NativeMinus q)
    (hV : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q)) U)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 (E := NativeMinus) q (s q)) U) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 (E := NativePlus) q
        (nativeCliffordMinus q (V q) (s q))) U := by
  intro p hp
  have hmem := hU.mem_nhds hp
  have hC : ContMDiffAt (𝓡 4) 𝓘(ℝ, Mat4) ∞
      ((fun t : T4 => S4NativeClifford.nativeClifford t.proj t.snd) ∘
        (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q))) p :=
    native_matrix_tangent_smooth.contMDiffAt.comp p (hV.contMDiffAt hmem)
  have he : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H4)) ∞
      (nativeEmbedding S4AmbientClifford.Pminus ∘
        (fun q : S4 => Bundle.TotalSpace.mk' H2 (E := NativeMinus) q (s q))) p :=
    nativeMinus_embedding_smooth.contMDiffAt.comp p (hs.contMDiffAt hmem)
  have hψ : ContMDiffAt (𝓡 4) 𝓘(ℝ, H4) ∞ (fun q : S4 => (s q : H4)) p := by
    simpa only [nativeEmbedding, Function.comp_def] using he.snd
  have hop : ContMDiffAt (𝓡 4) 𝓘(ℝ, H4 →L[ℝ] H4) ∞
      (fun q : S4 => ambientActionOperator (S4NativeClifford.nativeClifford q (V q))) p :=
    ambientActionOperator.contMDiff.contMDiffAt.comp p hC
  have hζ := hop.clm_apply hψ
  have hvalue : (fun q : S4 => (nativeCliffordMinus q (V q) (s q) : H4)) =
      (fun q : S4 => ambientActionOperator (S4NativeClifford.nativeClifford q (V q)) (s q : H4)) :=
    funext fun q => (nativeClifford_action_values q (V q)).2 (s q)
  refine (nativePlus_smooth_of_ambient_at (fun q => nativeCliffordMinus q (V q) (s q)) p ?_).contMDiffWithinAt
  rw [hvalue]
  exact hζ

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:NATIVE_SMOOTH_END:NOT_PASS"; e.flush

universe u

open S4TwistedCovariantDerivative (tensorConnectionPlus tensorConnectionMinus
  tensor_connection_actual_decomposable)
open S4TwistedCliffordSmooth (twisted_bundle_smooth twisted_clifford_hom_smooth)

local instance : InnerProductSpace ℂ H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)

attribute [local instance] S4TwistedClifford.importSafePlusNormedSpaceReal
  S4TwistedClifford.importSafeMinusNormedSpaceReal
  S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:COMPARATOR_BEGIN:NOT_PASS"; e.flush

private def tensorCoordinateBasis : Basis (Fin 2 × Fin 2) ℂ TensorModel :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

private theorem tensorCoordinateBasis_value : tensorCoordinateBasis =
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis := rfl

private theorem tensor_coordinate_basis_sum (z : TensorModel) :
    (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij z) •
      ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
       (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) = z := by
  simpa only [Basis.coord_apply, tensorCoordinateBasis, Basis.tensorProduct_apply', OrthonormalBasis.coe_toBasis] using
    (tensorCoordinateBasis.sum_repr z)

private theorem plus_native_coordinate_smooth_at (a p : S4)
    (hp : p ∈ (plusChart a).baseSet) (σ : (q : S4) → NativePlus q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun q => (plusChart a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := plusChart a
  have hpoint : (⟨p, σ p⟩ : TotalSpace H2 NativePlus) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

private theorem minus_native_coordinate_smooth_at (a p : S4)
    (hp : p ∈ (minusChart a).baseSet) (σ : (q : S4) → NativeMinus q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun q => (minusChart a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := minusChart a
  have hpoint : (⟨p, σ p⟩ : TotalSpace H2 NativeMinus) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

private theorem fundamental_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (σ : (q : S4) → E.Fiber q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hpoint : (⟨p, σ p⟩ : TotalSpace ASDSectors.SU2Model E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

private theorem plus_tensor_coordinate_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (s : NativePlus p) (t : E.Fiber p) :
    ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel p (s ⊗ₜ[ℂ] t))).2 =
    ((plusChart a) (Bundle.TotalSpace.mk' H2 p s)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p t)).2 := by
  classical
  simpa only [plusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hp] using
    plus_equiv_tmul E a b p hp s t

private theorem minus_tensor_coordinate_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (s : NativeMinus p) (t : E.Fiber p) :
    ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel p (s ⊗ₜ[ℂ] t))).2 =
    ((minusChart a) (Bundle.TotalSpace.mk' H2 p s)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p t)).2 := by
  classical
  simpa only [minusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hp] using
    minus_equiv_tmul E a b p hp s t

private theorem plus_tensor_coordinate_tmul_eventually (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q) :
    (fun q => ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) =ᶠ[𝓝 p]
    (fun q => ((plusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) := by
  filter_upwards [(plus_base_open E a b).mem_nhds hp] with q hq
  rw [plus_tensor_coordinate_tmul E a b q hq]
  rw [(plusChart a).continuousLinearMapAt_apply_of_mem ℂ hq.1 (s q),
    (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hq.2 (t q)]

private theorem minus_tensor_coordinate_tmul_eventually (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q) :
    (fun q => ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) =ᶠ[𝓝 p]
    (fun q => ((minusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) := by
  filter_upwards [(minus_base_open E a b).mem_nhds hp] with q hq
  rw [minus_tensor_coordinate_tmul E a b q hq]
  rw [(minusChart a).continuousLinearMapAt_apply_of_mem ℂ hq.1 (s q),
    (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hq.2 (t q)]

set_option maxSynthPendingDepth 4 in
private theorem plus_tensor_section_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) p) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q)) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  have he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hf := plus_native_coordinate_smooth_at a p hp.1 s hs
  have hg := fundamental_coordinate_smooth_at E b p hp.2 t ht
  letI : NormedSpace ℝ TensorModel := NormedSpace.restrictScalars ℝ ℂ TensorModel
  letI : IsScalarTower ℝ ℂ TensorModel := IsScalarTower.restrictScalars ℝ ℂ TensorModel
  let B : H2 →L[ℝ] ASDSectors.SU2Model →L[ℝ] TensorModel :=
    (TensorProduct.mkL ℂ H2 ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  have hop : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℝ] TensorModel) ∞
      (fun q => B ((plusChart a).continuousLinearMapAt ℂ q (s q))) p :=
    B.contMDiff.contMDiffAt.comp p hf
  have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => ((plusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p :=
    hop.clm_apply hg
  apply hprod.congr_of_eventuallyEq
  filter_upwards [plus_tensor_coordinate_tmul_eventually E a b p hp s t] with q hq
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using hq

set_option maxSynthPendingDepth 4 in
private theorem minus_tensor_section_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) p) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q)) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hf := minus_native_coordinate_smooth_at a p hp.1 s hs
  have hg := fundamental_coordinate_smooth_at E b p hp.2 t ht
  letI : NormedSpace ℝ TensorModel := NormedSpace.restrictScalars ℝ ℂ TensorModel
  letI : IsScalarTower ℝ ℂ TensorModel := IsScalarTower.restrictScalars ℝ ℂ TensorModel
  let B : H2 →L[ℝ] ASDSectors.SU2Model →L[ℝ] TensorModel :=
    (TensorProduct.mkL ℂ H2 ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  have hop : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℝ] TensorModel) ∞
      (fun q => B ((minusChart a).continuousLinearMapAt ℂ q (s q))) p :=
    B.contMDiff.contMDiffAt.comp p hf
  have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => ((minusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p :=
    hop.clm_apply hg
  apply hprod.congr_of_eventuallyEq
  filter_upwards [minus_tensor_coordinate_tmul_eventually E a b p hp s t] with q hq
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using hq

private theorem plus_constant_frame_smooth (a : S4) (w : H2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q ((plusChart a).symmL ℂ q w))
      (plusChart a).baseSet := by
  let e := plusChart a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' H2 x w) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := w) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem minus_constant_frame_smooth (a : S4) (w : H2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q ((minusChart a).symmL ℂ q w))
      (minusChart a).baseSet := by
  let e := minusChart a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' H2 x w) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := w) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem fundamental_constant_frame_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4) (a : S4) (w : ASDSectors.SU2Model) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q ((fundamentalChart E a).symmL ℂ q w))
      (fundamentalChart E a).baseSet := by
  let e := fundamentalChart E a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model x w) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := w) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem plus_tensor_frame_expansion (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (z : TwistedPlus E p) :
    z = ∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (plusEquiv E a b p hp z)) •
      ((plusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
       (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
  let e := plusEquiv E a b p hp
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (e z)) •
       ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
        (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
      rw [tensor_coordinate_basis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, e, plus_equiv_symm_tmul,
        (plusChart a).symmL_apply hp.1, (fundamentalChart E b).symmL_apply hp.2]

private theorem minus_tensor_frame_expansion (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (z : TwistedMinus E p) :
    z = ∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (minusEquiv E a b p hp z)) •
      ((minusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
       (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
  let e := minusEquiv E a b p hp
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (e z)) •
       ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
        (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
      rw [tensor_coordinate_basis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, e, minus_equiv_symm_tmul,
        (minusChart a).symmL_apply hp.1, (fundamentalChart E b).symmL_apply hp.2]

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:COMPARATOR_END:NOT_PASS"; e.flush

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:DEFECT_BEGIN:NOT_PASS"; e.flush

private abbrev ComplexLeibniz (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) : Prop :=
  ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4) (u : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p u =
        f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p

private def plusDefect :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (V : (q : S4) → TangentSpace (𝓡 4) q) (p : S4) (u : TangentSpace (𝓡 4) p),
((q : S4) → TwistedPlus E q) → TwistedMinus E p := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  exact fun V p u σ =>
    tensorConnectionMinus E A (fun q=>twistedCliffordPlus E q (V q) (σ q)) p u - twistedCliffordPlus E p (projectedConnection V p u) (σ p) - twistedCliffordPlus E p (V p) (tensorConnectionPlus E A σ p u)

private theorem plusDefect_value :
    plusDefect =
      (fun E A =>
        letI := (plusRealPrebundle E).totalSpaceTopology
        letI := (minusRealPrebundle E).totalSpaceTopology
        letI := (plusRealPrebundle E).toFiberBundle
        letI := (minusRealPrebundle E).toFiberBundle
        letI := (plusRealPrebundle E).toVectorBundle
        letI := (minusRealPrebundle E).toVectorBundle
        letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
        letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
        fun V p u σ => tensorConnectionMinus E A (fun q=>twistedCliffordPlus E q (V q) (σ q)) p u - twistedCliffordPlus E p (projectedConnection V p u) (σ p) - twistedCliffordPlus E p (V p) (tensorConnectionPlus E A σ p u)) := by
  rfl

private def minusDefect :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (V : (q : S4) → TangentSpace (𝓡 4) q) (p : S4) (u : TangentSpace (𝓡 4) p),
((q : S4) → TwistedMinus E q) → TwistedPlus E p := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  exact fun V p u σ =>
    tensorConnectionPlus E A (fun q=>twistedCliffordMinus E q (V q) (σ q)) p u - twistedCliffordMinus E p (projectedConnection V p u) (σ p) - twistedCliffordMinus E p (V p) (tensorConnectionMinus E A σ p u)

private theorem minusDefect_value :
    minusDefect =
      (fun E A =>
        letI := (plusRealPrebundle E).totalSpaceTopology
        letI := (minusRealPrebundle E).totalSpaceTopology
        letI := (plusRealPrebundle E).toFiberBundle
        letI := (minusRealPrebundle E).toFiberBundle
        letI := (plusRealPrebundle E).toVectorBundle
        letI := (minusRealPrebundle E).toVectorBundle
        letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
        letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
        fun V p u σ => tensorConnectionPlus E A (fun q=>twistedCliffordMinus E q (V q) (σ q)) p u - twistedCliffordMinus E p (projectedConnection V p u) (σ p) - twistedCliffordMinus E p (V p) (tensorConnectionMinus E A σ p u)) := by
  rfl

private theorem covariance_smul_cancel {W : Type*} [AddCommGroup W] [Module ℝ W]
    (r : ℝ) (x y z t : W) :
    (r • x + t) - r • y - (r • z + t) = r • (x - y - z) := by
  simp only [smul_sub]
  abel

private theorem covariance_add_cancel {W : Type*} [AddCommGroup W] (x₁ x₂ y₁ y₂ z₁ z₂ : W) :
    (x₁ + x₂) - (y₁ + y₂) - (z₁ + z₂) =
      (x₁ - y₁ - z₁) + (x₂ - y₂ - z₂) := by
  abel

private theorem covariance_product_cancel {W : Type*} [AddCommGroup W] (a b c : W) :
    (a + b + c) - a - (b + c) = 0 := by
  abel

private theorem twisted_clifford_plus_mdiff_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (V : (q : S4) → TangentSpace (𝓡 4) q) (p : S4),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q)) p →
      ∀ (σ : (q : S4) → TwistedPlus E q),
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q
            (twistedCliffordPlus E q (V q) (σ q))) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (twisted_bundle_smooth E).1
  letI := (twisted_bundle_smooth E).2
  intro V p hV σ hσ
  have hHom : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel →L[ℝ] TensorModel))
      (fun q : S4 => Bundle.TotalSpace.mk' (TensorModel →L[ℝ] TensorModel)
        (E := fun x : S4 => TwistedPlus E x →L[ℝ] TwistedMinus E x) q
        ((twistedCliffordPlus E q (V q)).restrictScalars ℝ)) p :=
    ((twisted_clifford_hom_smooth.1 E).mdifferentiableAt
      (x := Bundle.TotalSpace.mk' E4 p (V p)) (by simp)).comp p hV
  exact hHom.clm_bundle_apply hσ

private theorem plus_defect_tensorial (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (V : (q : S4) → TangentSpace (𝓡 4) q) (p : S4) (u : TangentSpace (𝓡 4) p),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q)) p →
      TensorialAt (𝓡 4) TensorModel (V := TwistedPlus E) (A := TwistedMinus E p)
        (plusDefect E A V p u) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro V p u hV
  constructor
  · intro f σ hf hσ
    have hCσ := twisted_clifford_plus_mdiff_at E V p hV σ hσ
    have hpoint : (fun q : S4 => twistedCliffordPlus E q (V q) ((f • σ) q)) =
        f • (fun q : S4 => twistedCliffordPlus E q (V q) (σ q)) := by
      funext q
      exact (twistedCliffordPlus E q (V q)).map_smul_of_tower (f q) (σ q)
    have htarget := congrArg (fun D : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p => D u)
      ((tensorConnectionMinus E A).isCovariantDerivativeOnUniv.leibniz hCσ hf (Set.mem_univ p))
    have hsource := congrArg (fun D : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p => D u)
      ((tensorConnectionPlus E A).isCovariantDerivativeOnUniv.leibniz hσ hf (Set.mem_univ p))
    have hpc : (f • σ) p = f p • σ p := rfl
    unfold plusDefect
    rw [hpoint, htarget, hsource, hpc,
      (twistedCliffordPlus E p (projectedConnection V p u)).map_smul_of_tower (f p) (σ p)]
    simp only [Pi.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.map_smul_of_tower, map_add]
    exact covariance_smul_cancel (f p)
      (tensorConnectionMinus E A (fun q => twistedCliffordPlus E q (V q) (σ q)) p u)
      (twistedCliffordPlus E p (projectedConnection V p u) (σ p))
      (twistedCliffordPlus E p (V p) (tensorConnectionPlus E A σ p u))
      ((mvfderiv (𝓡 4) f p u) • twistedCliffordPlus E p (V p) (σ p))
  · intro σ τ hσ hτ
    have hCσ := twisted_clifford_plus_mdiff_at E V p hV σ hσ
    have hCτ := twisted_clifford_plus_mdiff_at E V p hV τ hτ
    have hpoint : (fun q : S4 => twistedCliffordPlus E q (V q) ((σ + τ) q)) =
        (fun q : S4 => twistedCliffordPlus E q (V q) (σ q)) +
        (fun q : S4 => twistedCliffordPlus E q (V q) (τ q)) := by
      funext q
      exact map_add (twistedCliffordPlus E q (V q)) (σ q) (τ q)
    have htarget := congrArg (fun D : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p => D u)
      ((tensorConnectionMinus E A).isCovariantDerivativeOnUniv.add hCσ hCτ (Set.mem_univ p))
    have hsource := congrArg (fun D : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p => D u)
      ((tensorConnectionPlus E A).isCovariantDerivativeOnUniv.add hσ hτ (Set.mem_univ p))
    unfold plusDefect
    rw [hpoint, htarget, hsource]
    simp only [Pi.add_apply, ContinuousLinearMap.add_apply, map_add]
    exact covariance_add_cancel
      (tensorConnectionMinus E A (fun q => twistedCliffordPlus E q (V q) (σ q)) p u)
      (tensorConnectionMinus E A (fun q => twistedCliffordPlus E q (V q) (τ q)) p u)
      (twistedCliffordPlus E p (projectedConnection V p u) (σ p))
      (twistedCliffordPlus E p (projectedConnection V p u) (τ p))
      (twistedCliffordPlus E p (V p) (tensorConnectionPlus E A σ p u))
      (twistedCliffordPlus E p (V p) (tensorConnectionPlus E A τ p u))

private theorem twisted_clifford_minus_mdiff_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (V : (q : S4) → TangentSpace (𝓡 4) q) (p : S4),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q)) p →
      ∀ (σ : (q : S4) → TwistedMinus E q),
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q
            (twistedCliffordMinus E q (V q) (σ q))) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (twisted_bundle_smooth E).1
  letI := (twisted_bundle_smooth E).2
  intro V p hV σ hσ
  have hHom : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel →L[ℝ] TensorModel))
      (fun q : S4 => Bundle.TotalSpace.mk' (TensorModel →L[ℝ] TensorModel)
        (E := fun x : S4 => TwistedMinus E x →L[ℝ] TwistedPlus E x) q
        ((twistedCliffordMinus E q (V q)).restrictScalars ℝ)) p :=
    ((twisted_clifford_hom_smooth.2 E).mdifferentiableAt
      (x := Bundle.TotalSpace.mk' E4 p (V p)) (by simp)).comp p hV
  exact hHom.clm_bundle_apply hσ

private theorem minus_defect_tensorial (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (V : (q : S4) → TangentSpace (𝓡 4) q) (p : S4) (u : TangentSpace (𝓡 4) p),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q)) p →
      TensorialAt (𝓡 4) TensorModel (V := TwistedMinus E) (A := TwistedPlus E p)
        (minusDefect E A V p u) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro V p u hV
  constructor
  · intro f σ hf hσ
    have hCσ := twisted_clifford_minus_mdiff_at E V p hV σ hσ
    have hpoint : (fun q : S4 => twistedCliffordMinus E q (V q) ((f • σ) q)) =
        f • (fun q : S4 => twistedCliffordMinus E q (V q) (σ q)) := by
      funext q
      exact (twistedCliffordMinus E q (V q)).map_smul_of_tower (f q) (σ q)
    have htarget := congrArg (fun D : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p => D u)
      ((tensorConnectionPlus E A).isCovariantDerivativeOnUniv.leibniz hCσ hf (Set.mem_univ p))
    have hsource := congrArg (fun D : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p => D u)
      ((tensorConnectionMinus E A).isCovariantDerivativeOnUniv.leibniz hσ hf (Set.mem_univ p))
    have hpc : (f • σ) p = f p • σ p := rfl
    unfold minusDefect
    rw [hpoint, htarget, hsource, hpc,
      (twistedCliffordMinus E p (projectedConnection V p u)).map_smul_of_tower (f p) (σ p)]
    simp only [Pi.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.map_smul_of_tower, map_add]
    exact covariance_smul_cancel (f p)
      (tensorConnectionPlus E A (fun q => twistedCliffordMinus E q (V q) (σ q)) p u)
      (twistedCliffordMinus E p (projectedConnection V p u) (σ p))
      (twistedCliffordMinus E p (V p) (tensorConnectionMinus E A σ p u))
      ((mvfderiv (𝓡 4) f p u) • twistedCliffordMinus E p (V p) (σ p))
  · intro σ τ hσ hτ
    have hCσ := twisted_clifford_minus_mdiff_at E V p hV σ hσ
    have hCτ := twisted_clifford_minus_mdiff_at E V p hV τ hτ
    have hpoint : (fun q : S4 => twistedCliffordMinus E q (V q) ((σ + τ) q)) =
        (fun q : S4 => twistedCliffordMinus E q (V q) (σ q)) +
        (fun q : S4 => twistedCliffordMinus E q (V q) (τ q)) := by
      funext q
      exact map_add (twistedCliffordMinus E q (V q)) (σ q) (τ q)
    have htarget := congrArg (fun D : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p => D u)
      ((tensorConnectionPlus E A).isCovariantDerivativeOnUniv.add hCσ hCτ (Set.mem_univ p))
    have hsource := congrArg (fun D : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p => D u)
      ((tensorConnectionMinus E A).isCovariantDerivativeOnUniv.add hσ hτ (Set.mem_univ p))
    unfold minusDefect
    rw [hpoint, htarget, hsource]
    simp only [Pi.add_apply, ContinuousLinearMap.add_apply, map_add]
    exact covariance_add_cancel
      (tensorConnectionPlus E A (fun q => twistedCliffordMinus E q (V q) (σ q)) p u)
      (tensorConnectionPlus E A (fun q => twistedCliffordMinus E q (V q) (τ q)) p u)
      (twistedCliffordMinus E p (projectedConnection V p u) (σ p))
      (twistedCliffordMinus E p (projectedConnection V p u) (τ p))
      (twistedCliffordMinus E p (V p) (tensorConnectionMinus E A σ p u))
      (twistedCliffordMinus E p (V p) (tensorConnectionMinus E A τ p u))

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:PURE_PRODUCT_BEGIN:NOT_PASS"; e.flush

private theorem plus_defect_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ComplexLeibniz E A →
    ∀ (U : Set S4), IsOpen U →
    ∀ (V : (q : S4) → TangentSpace (𝓡 4) q),
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q)) U →
    ∀ (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q)) U →
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) U →
    ∀ (p : S4), p ∈ U → ∀ (u : TangentSpace (𝓡 4) p),
      plusDefect E A V p u (fun q => s q ⊗ₜ[ℂ] t q) = 0 := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hC U hU V hV s t hs ht p hp u
  have hpoint :
      (fun q : S4 => twistedCliffordPlus E q (V q) (s q ⊗ₜ[ℂ] t q)) =
      (fun q : S4 => nativeCliffordPlus q (V q) (s q) ⊗ₜ[ℂ] t q) :=
    funext fun q => twisted_clifford_tmul.1 E q (V q) (s q) (t q)
  have hsClifford := native_clifford_plus_smooth_on hU V s hV hs
  have htarget := tensor_connection_actual_decomposable.2 E A hC U hU
    (fun q => nativeCliffordPlus q (V q) (s q)) t hsClifford ht p hp u
  have hsource := tensor_connection_actual_decomposable.1 E A hC U hU s t hs ht p hp u
  have hnative := native_spin_clifford_covariance.1 V s p
    ((hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) u
  unfold plusDefect
  rw [hpoint, htarget, hsource, hnative, TensorProduct.add_tmul, map_add]
  simp only [twisted_clifford_tmul.1]
  exact covariance_product_cancel
    (nativeCliffordPlus p (projectedConnection V p u) (s p) ⊗ₜ[ℂ] t p)
    (nativeCliffordPlus p (V p) (spinConnectionPlus s p u) ⊗ₜ[ℂ] t p)
    (nativeCliffordPlus p (V p) (s p) ⊗ₜ[ℂ] A t p u)

private theorem minus_defect_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ComplexLeibniz E A →
    ∀ (U : Set S4), IsOpen U →
    ∀ (V : (q : S4) → TangentSpace (𝓡 4) q),
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q)) U →
    ∀ (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q)) U →
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) U →
    ∀ (p : S4), p ∈ U → ∀ (u : TangentSpace (𝓡 4) p),
      minusDefect E A V p u (fun q => s q ⊗ₜ[ℂ] t q) = 0 := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hC U hU V hV s t hs ht p hp u
  have hpoint :
      (fun q : S4 => twistedCliffordMinus E q (V q) (s q ⊗ₜ[ℂ] t q)) =
      (fun q : S4 => nativeCliffordMinus q (V q) (s q) ⊗ₜ[ℂ] t q) :=
    funext fun q => twisted_clifford_tmul.2 E q (V q) (s q) (t q)
  have hsClifford := native_clifford_minus_smooth_on hU V s hV hs
  have htarget := tensor_connection_actual_decomposable.1 E A hC U hU
    (fun q => nativeCliffordMinus q (V q) (s q)) t hsClifford ht p hp u
  have hsource := tensor_connection_actual_decomposable.2 E A hC U hU s t hs ht p hp u
  have hnative := native_spin_clifford_covariance.2 V s p
    ((hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) u
  unfold minusDefect
  rw [hpoint, htarget, hsource, hnative, TensorProduct.add_tmul, map_add]
  simp only [twisted_clifford_tmul.2]
  exact covariance_product_cancel
    (nativeCliffordMinus p (projectedConnection V p u) (s p) ⊗ₜ[ℂ] t p)
    (nativeCliffordMinus p (V p) (spinConnectionMinus s p u) ⊗ₜ[ℂ] t p)
    (nativeCliffordMinus p (V p) (s p) ⊗ₜ[ℂ] A t p u)

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:WHOLE_TENSOR_BEGIN:NOT_PASS"; e.flush

set_option maxHeartbeats 500000 in
theorem twisted_connection_clifford_covariance :
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) →
∀ (U : Set S4), IsOpen U →
∀ (V : (q : S4) → TangentSpace (𝓡 4) q), ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun q : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 q (V q)) U →
∀ (p : S4), p ∈ U →
∀ (σ : (q : S4) → TwistedPlus E q),
MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
∀ (u : TangentSpace (𝓡 4) p),
S4TwistedCovariantDerivative.tensorConnectionMinus E A
 (fun q => S4TwistedClifford.twistedCliffordPlus E q (V q) (σ q)) p u =
S4TwistedClifford.twistedCliffordPlus E p (S4NativeProjectedConnection.projectedConnection V p u) (σ p) +
S4TwistedClifford.twistedCliffordPlus E p (V p) (S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p u)) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) →
∀ (U : Set S4), IsOpen U →
∀ (V : (q : S4) → TangentSpace (𝓡 4) q), ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun q : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 q (V q)) U →
∀ (p : S4), p ∈ U →
∀ (σ : (q : S4) → TwistedMinus E q),
MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
∀ (u : TangentSpace (𝓡 4) p),
S4TwistedCovariantDerivative.tensorConnectionPlus E A
 (fun q => S4TwistedClifford.twistedCliffordMinus E q (V q) (σ q)) p u =
S4TwistedClifford.twistedCliffordMinus E p (S4NativeProjectedConnection.projectedConnection V p u) (σ p) +
S4TwistedClifford.twistedCliffordMinus E p (V p) (S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p u)) := by
  constructor
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    letI := (twisted_bundle_smooth E).1
    letI := (twisted_bundle_smooth E).2
    letI : FiniteDimensional ℂ TensorModel := tensorCoordinateBasis.finiteDimensional_of_finite
    letI : FiniteDimensional ℝ TensorModel := FiniteDimensional.trans ℝ ℂ TensorModel
    intro hC U hU V hV p hp σ hσ u
    have hVAt := (hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hΦ := plus_defect_tensorial E A V p u hVAt
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ)
    let e := plusEquiv E p p p (plus_base_cover E p)
    let s (i : Fin 2 × Fin 2) (q : S4) : NativePlus q :=
      (plusChart p).symmL ℂ q ((tensorCoordinateBasis.coord i (e (σ p))) • b i.1)
    let t (i : Fin 2 × Fin 2) (q : S4) : E.Fiber q :=
      (fundamentalChart E p).symmL ℂ q (b i.2)
    let τ (i : Fin 2 × Fin 2) (q : S4) : TwistedPlus E q := s i q ⊗ₜ[ℂ] t i q
    let W := U ∩ plusBase E p p
    have hW : IsOpen W := hU.inter (plus_base_open E p p)
    have hpW : p ∈ W := ⟨hp, plus_base_cover E p⟩
    have hs (i : Fin 2 × Fin 2) :
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s i q)) W :=
      (plus_constant_frame_smooth p _).mono (fun _ hx => hx.2.1)
    have ht (i : Fin 2 × Fin 2) :
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t i q)) W :=
      (fundamental_constant_frame_smooth E p _).mono (fun _ hx => hx.2.2)
    have hτ (i : Fin 2 × Fin 2) :
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ i q)) p :=
      (plus_tensor_section_smooth_at E p p p (plus_base_cover E p) (s i) (t i)
        ((hs i).contMDiffAt (hW.mem_nhds hpW))
        ((ht i).contMDiffAt (hW.mem_nhds hpW))).mdifferentiableAt (by simp)
    have hsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (∑ i, τ i q)) p :=
      MDifferentiableAt.sum_section (s := Finset.univ) (fun i _ => hτ i)
    have hval : σ p = ∑ i, τ i p := by
      simpa only [τ, s, t, b, e, map_smul, ← TensorProduct.smul_tmul'] using
        plus_tensor_frame_expansion E p p p (plus_base_cover E p) (σ p)
    have hzero (i : Fin 2 × Fin 2) : plusDefect E A V p u (τ i) = 0 :=
      plus_defect_tmul E A hC W hW V (hV.mono (fun _ hx => hx.1))
        (s i) (t i) (hs i) (ht i) p hpW u
    have hh : plusDefect E A V p u σ = 0 := calc
      _ = plusDefect E A V p u (fun q => ∑ i, τ i q) := hΦ.pointwise hσ hsum hval
      _ = ∑ i, plusDefect E A V p u (τ i) :=
        hΦ.sum (s := Finset.univ) τ (fun i _ => hτ i)
      _ = 0 := by simp only [hzero, Finset.sum_const_zero]
    unfold plusDefect at hh
    exact sub_eq_zero.mp (by simpa only [sub_sub] using hh)

  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    letI := (twisted_bundle_smooth E).1
    letI := (twisted_bundle_smooth E).2
    letI : FiniteDimensional ℂ TensorModel := tensorCoordinateBasis.finiteDimensional_of_finite
    letI : FiniteDimensional ℝ TensorModel := FiniteDimensional.trans ℝ ℂ TensorModel
    intro hC U hU V hV p hp σ hσ u
    have hVAt := (hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hΦ := minus_defect_tensorial E A V p u hVAt
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ)
    let e := minusEquiv E p p p (minus_base_cover E p)
    let s (i : Fin 2 × Fin 2) (q : S4) : NativeMinus q :=
      (minusChart p).symmL ℂ q ((tensorCoordinateBasis.coord i (e (σ p))) • b i.1)
    let t (i : Fin 2 × Fin 2) (q : S4) : E.Fiber q :=
      (fundamentalChart E p).symmL ℂ q (b i.2)
    let τ (i : Fin 2 × Fin 2) (q : S4) : TwistedMinus E q := s i q ⊗ₜ[ℂ] t i q
    let W := U ∩ minusBase E p p
    have hW : IsOpen W := hU.inter (minus_base_open E p p)
    have hpW : p ∈ W := ⟨hp, minus_base_cover E p⟩
    have hs (i : Fin 2 × Fin 2) :
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s i q)) W :=
      (minus_constant_frame_smooth p _).mono (fun _ hx => hx.2.1)
    have ht (i : Fin 2 × Fin 2) :
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t i q)) W :=
      (fundamental_constant_frame_smooth E p _).mono (fun _ hx => hx.2.2)
    have hτ (i : Fin 2 × Fin 2) :
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ i q)) p :=
      (minus_tensor_section_smooth_at E p p p (minus_base_cover E p) (s i) (t i)
        ((hs i).contMDiffAt (hW.mem_nhds hpW))
        ((ht i).contMDiffAt (hW.mem_nhds hpW))).mdifferentiableAt (by simp)
    have hsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (∑ i, τ i q)) p :=
      MDifferentiableAt.sum_section (s := Finset.univ) (fun i _ => hτ i)
    have hval : σ p = ∑ i, τ i p := by
      simpa only [τ, s, t, b, e, map_smul, ← TensorProduct.smul_tmul'] using
        minus_tensor_frame_expansion E p p p (minus_base_cover E p) (σ p)
    have hzero (i : Fin 2 × Fin 2) : minusDefect E A V p u (τ i) = 0 :=
      minus_defect_tmul E A hC W hW V (hV.mono (fun _ hx => hx.1))
        (s i) (t i) (hs i) (ht i) p hpW u
    have hh : minusDefect E A V p u σ = 0 := calc
      _ = minusDefect E A V p u (fun q => ∑ i, τ i q) := hΦ.pointwise hσ hsum hval
      _ = ∑ i, minusDefect E A V p u (τ i) :=
        hΦ.sum (s := Finset.univ) τ (fun i _ => hτ i)
      _ = 0 := by simp only [hzero, Finset.sum_const_zero]
    unfold minusDefect at hh
    exact sub_eq_zero.mp (by simpa only [sub_sub] using hh)

set_option maxHeartbeats 2000000

run_cmd do let e ← IO.getStderr; e.putStrLn "B167:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.S4TwistedCliffordCovariance

-- The independently written expected types use these same instances after this namespace ends.
local instance : InnerProductSpace ℂ KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal
