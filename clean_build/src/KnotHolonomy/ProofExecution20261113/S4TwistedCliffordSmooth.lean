import KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordNamespaced
import KnotHolonomy.ProofExecution20261113.S4TwistedTransitionSmoothness
import KnotHolonomy.ProofExecution20261113.S4ProjectorFrames
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford
universe u
abbrev T4 := TangentBundle (𝓡 4) S4

local instance : InnerProductSpace ℂ H4 := PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) : NormedSpace ℝ (TwistedPlus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) : IsScalarTower ℝ ℂ (TwistedPlus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) : SMulCommClass ℂ ℝ (TwistedPlus E p) := IsScalarTower.to_smulCommClass'
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) : NormedSpace ℝ (TwistedMinus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) : IsScalarTower ℝ ℂ (TwistedMinus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) : SMulCommClass ℂ ℝ (TwistedMinus E p) := IsScalarTower.to_smulCommClass'

run_cmd do let e ← IO.getStderr; e.putStrLn "B147:SOURCE_BEGIN:NOT_PASS"; e.flush

def twistedCoefficientPlus : S4 → S4 → T4 → (TensorModel →L[ℂ] TensorModel) :=
  fun (a c : S4) (t : T4) => TensorProduct.mapL (((minusChart c).continuousLinearMapAt ℂ t.proj) ∘L
 (LinearMap.toContinuousLinearMap (S4NativeSpinBundles.nativeCliffordPlus t.proj t.snd)) ∘L
 ((plusChart a).symmL ℂ t.proj)) (ContinuousLinearMap.id ℂ ASDSectors.SU2Model)

def twistedCoefficientMinus : S4 → S4 → T4 → (TensorModel →L[ℂ] TensorModel) :=
  fun (a c : S4) (t : T4) => TensorProduct.mapL (((plusChart c).continuousLinearMapAt ℂ t.proj) ∘L
 (LinearMap.toContinuousLinearMap (S4NativeSpinBundles.nativeCliffordMinus t.proj t.snd)) ∘L
 ((minusChart a).symmL ℂ t.proj)) (ContinuousLinearMap.id ℂ ASDSectors.SU2Model)

theorem twisted_coefficient_data_values :
  (twistedCoefficientPlus = (fun (a c : S4) (t : T4) => TensorProduct.mapL (((minusChart c).continuousLinearMapAt ℂ t.proj) ∘L
 (LinearMap.toContinuousLinearMap (S4NativeSpinBundles.nativeCliffordPlus t.proj t.snd)) ∘L
 ((plusChart a).symmL ℂ t.proj)) (ContinuousLinearMap.id ℂ ASDSectors.SU2Model))) ∧
(twistedCoefficientMinus = (fun (a c : S4) (t : T4) => TensorProduct.mapL (((plusChart c).continuousLinearMapAt ℂ t.proj) ∘L
 (LinearMap.toContinuousLinearMap (S4NativeSpinBundles.nativeCliffordMinus t.proj t.snd)) ∘L
 ((minusChart a).symmL ℂ t.proj)) (ContinuousLinearMap.id ℂ ASDSectors.SU2Model))) := by
  exact ⟨rfl, rfl⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B147:BUNDLE_CERTIFICATES:NOT_PASS"; e.flush

theorem twisted_bundle_smooth :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) ∧
ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : (plusRealPrebundle E).IsContMDiff (𝓡 4) ∞ := plus_realPrebundle_smooth E
  letI : (minusRealPrebundle E).IsContMDiff (𝓡 4) ∞ := minus_realPrebundle_smooth E
  exact ⟨(plusRealPrebundle E).contMDiffVectorBundle (n := ∞) (𝓡 4),
    (minusRealPrebundle E).contMDiffVectorBundle (n := ∞) (𝓡 4)⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B147:NATIVE_COEFFICIENT:NOT_PASS"; e.flush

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

private theorem plus_chart_north (p : S4) (hp : p ∈ S4ProjectorFrames.UN) :
    FiberBundle.trivializationAt H2 NativePlus p =
      nativeNorth S4AmbientClifford.Pplus actualPlusAtlas := by
  classical
  change (if p ∈ S4ProjectorFrames.UN then _ else _) = _
  simp [hp, plusAtlasInstance, minusAtlasInstance]

private theorem plus_chart_south (p : S4) (hp : p ∉ S4ProjectorFrames.UN) :
    FiberBundle.trivializationAt H2 NativePlus p =
      nativeSouth S4AmbientClifford.Pplus actualPlusAtlas := by
  classical
  change (if p ∈ S4ProjectorFrames.UN then _ else _) = _
  simp [hp, plusAtlasInstance, minusAtlasInstance]

private theorem minus_chart_north (p : S4) (hp : p ∈ S4ProjectorFrames.UN) :
    FiberBundle.trivializationAt H2 NativeMinus p =
      nativeNorth S4AmbientClifford.Pminus actualMinusAtlas := by
  classical
  change (if p ∈ S4ProjectorFrames.UN then _ else _) = _
  simp [hp, plusAtlasInstance, minusAtlasInstance]

private theorem minus_chart_south (p : S4) (hp : p ∉ S4ProjectorFrames.UN) :
    FiberBundle.trivializationAt H2 NativeMinus p =
      nativeSouth S4AmbientClifford.Pminus actualMinusAtlas := by
  classical
  change (if p ∈ S4ProjectorFrames.UN then _ else _) = _
  simp [hp, plusAtlasInstance, minusAtlasInstance]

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

private def frameForwardLinear (F : Mat42) : H2 →ₗ[ℝ] H4 where
  toFun := frameForward F
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    simp [frameForward, S4ProjectorFrames.act, Matrix.mulVec_add]
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [frameForward, S4ProjectorFrames.act, Matrix.mulVec, Finset.mul_sum]

private def frameForwardOperatorLinear : Mat42 →ₗ[ℝ] (H2 →L[ℝ] H4) where
  toFun F := (frameForwardLinear F).toContinuousLinearMap
  map_add' F G := by
    ext z i
    simp [frameForwardLinear, frameForward, S4ProjectorFrames.act, Matrix.mulVec,
      dotProduct, Finset.sum_add_distrib, add_mul]
  map_smul' a F := by
    ext z i
    simp [frameForwardLinear, frameForward, S4ProjectorFrames.act, Matrix.mulVec,
      dotProduct, Finset.mul_sum, mul_assoc]

private def frameForwardOperator : Mat42 →L[ℝ] (H2 →L[ℝ] H4) :=
  frameForwardOperatorLinear.toContinuousLinearMap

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

private theorem frame_coefficient_smooth
    (Ft Fs : T4 → Mat42) (C : T4 → Mat4) (s : Set T4)
    (hFt : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Mat42) ∞ Ft s)
    (hFs : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Mat42) ∞ Fs s)
    (hC : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Mat4) ∞ C s) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, H2 →L[ℂ] H2) ∞
      (fun t => S4TwistedTransitionSmoothness.columnRecovery
        ((frameBackwardOperator (Ft t)).comp
          ((ambientActionOperator (C t)).comp (frameForwardOperator (Fs t))))) s := by
  have ht := frameBackwardOperator.contMDiff.comp_contMDiffOn hFt
  have hs := frameForwardOperator.contMDiff.comp_contMDiffOn hFs
  have hc := ambientActionOperator.contMDiff.comp_contMDiffOn hC
  have hcomp := ht.clm_comp (hc.clm_comp hs)
  exact S4TwistedTransitionSmoothness.columnRecovery.contMDiff.comp_contMDiffOn hcomp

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

private def fixedPlusFrame (a p : S4) : Mat42 := by
  classical
  exact if a ∈ S4ProjectorFrames.UN then S4ProjectorFrames.FNplus p
    else S4ProjectorFrames.FSplus p

private def fixedMinusFrame (a p : S4) : Mat42 := by
  classical
  exact if a ∈ S4ProjectorFrames.UN then S4ProjectorFrames.FNminus p
    else S4ProjectorFrames.FSminus p

private theorem fixedPlusFrame_smooth (a : S4) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ (fixedPlusFrame a) (plusChart a).baseSet := by
  classical
  change ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ (fixedPlusFrame a) (FiberBundle.trivializationAt H2 NativePlus a).baseSet
  by_cases ha : a ∈ S4ProjectorFrames.UN
  · rw [plus_chart_north a ha]
    change ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ (fixedPlusFrame a) actualPlusAtlas.north.baseSet
    rw [actualPlusAtlas.north_base]
    have he : fixedPlusFrame a = S4ProjectorFrames.FNplus := by
      funext p
      simp [fixedPlusFrame, ha]
    rw [he]
    exact S4ProjectorFrames.frame_transition_smoothness.1
  · rw [plus_chart_south a ha]
    change ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ (fixedPlusFrame a) actualPlusAtlas.south.baseSet
    rw [actualPlusAtlas.south_base]
    have he : fixedPlusFrame a = S4ProjectorFrames.FSplus := by
      funext p
      simp [fixedPlusFrame, ha]
    rw [he]
    exact S4ProjectorFrames.frame_transition_smoothness.2.2.1

private theorem fixedMinusFrame_smooth (a : S4) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ (fixedMinusFrame a) (minusChart a).baseSet := by
  classical
  change ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ (fixedMinusFrame a) (FiberBundle.trivializationAt H2 NativeMinus a).baseSet
  by_cases ha : a ∈ S4ProjectorFrames.UN
  · rw [minus_chart_north a ha]
    change ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ (fixedMinusFrame a) actualMinusAtlas.north.baseSet
    rw [actualMinusAtlas.north_base]
    have he : fixedMinusFrame a = S4ProjectorFrames.FNminus := by
      funext p
      simp [fixedMinusFrame, ha]
    rw [he]
    exact S4ProjectorFrames.frame_transition_smoothness.2.1
  · rw [minus_chart_south a ha]
    change ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ (fixedMinusFrame a) actualMinusAtlas.south.baseSet
    rw [actualMinusAtlas.south_base]
    have he : fixedMinusFrame a = S4ProjectorFrames.FSminus := by
      funext p
      simp [fixedMinusFrame, ha]
    rw [he]
    exact S4ProjectorFrames.frame_transition_smoothness.2.2.2.1

private def frameNativeCoefficientPlus (a c : S4) (t : T4) : H2 →L[ℂ] H2 :=
  S4TwistedTransitionSmoothness.columnRecovery
    ((frameBackwardOperator (fixedMinusFrame c t.proj)).comp
      ((ambientActionOperator (S4NativeClifford.nativeClifford t.proj t.snd)).comp
        (frameForwardOperator (fixedPlusFrame a t.proj))))

private def frameNativeCoefficientMinus (a c : S4) (t : T4) : H2 →L[ℂ] H2 :=
  S4TwistedTransitionSmoothness.columnRecovery
    ((frameBackwardOperator (fixedPlusFrame c t.proj)).comp
      ((ambientActionOperator (S4NativeClifford.nativeClifford t.proj t.snd)).comp
        (frameForwardOperator (fixedMinusFrame a t.proj))))

private theorem frameNativeCoefficientPlus_smooth (a c : S4) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, H2 →L[ℂ] H2) ∞
      (frameNativeCoefficientPlus a c)
      ((fun t : T4 => t.proj) ⁻¹' ((plusChart a).baseSet ∩ (minusChart c).baseSet)) := by
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞ (fun t : T4 => t.proj) := contMDiff_proj (TangentSpace (𝓡 4))
  let U : Set T4 := (fun t : T4 => t.proj) ⁻¹' ((plusChart a).baseSet ∩ (minusChart c).baseSet)
  have hs : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Mat42) ∞ (fun t : T4 => fixedPlusFrame a t.proj) U :=
    (fixedPlusFrame_smooth a).comp hp.contMDiffOn (by intro t ht; exact ht.1)
  have ht : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Mat42) ∞ (fun t : T4 => fixedMinusFrame c t.proj) U :=
    (fixedMinusFrame_smooth c).comp hp.contMDiffOn (by intro t ht; exact ht.2)
  change ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, H2 →L[ℂ] H2) ∞ _ U
  exact frame_coefficient_smooth _ _ _ _ ht hs native_matrix_tangent_smooth.contMDiffOn

private theorem frameNativeCoefficientMinus_smooth (a c : S4) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, H2 →L[ℂ] H2) ∞
      (frameNativeCoefficientMinus a c)
      ((fun t : T4 => t.proj) ⁻¹' ((minusChart a).baseSet ∩ (plusChart c).baseSet)) := by
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞ (fun t : T4 => t.proj) := contMDiff_proj (TangentSpace (𝓡 4))
  let U : Set T4 := (fun t : T4 => t.proj) ⁻¹' ((minusChart a).baseSet ∩ (plusChart c).baseSet)
  have hs : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Mat42) ∞ (fun t : T4 => fixedMinusFrame a t.proj) U :=
    (fixedMinusFrame_smooth a).comp hp.contMDiffOn (by intro t ht; exact ht.1)
  have ht : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Mat42) ∞ (fun t : T4 => fixedPlusFrame c t.proj) U :=
    (fixedPlusFrame_smooth c).comp hp.contMDiffOn (by intro t ht; exact ht.2)
  change ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, H2 →L[ℂ] H2) ∞ _ U
  exact frame_coefficient_smooth _ _ _ _ ht hs native_matrix_tangent_smooth.contMDiffOn

private theorem inverse_from_frame
    (P : S4 → Mat4) (e : Bundle.Trivialization H2
      (Bundle.TotalSpace.proj : Bundle.TotalSpace H2 (NativeFiber P) → S4))
    (p : S4) (F : Mat42) (hp : p ∈ e.baseSet)
    (hl : Fᴴ * F = 1) (hr : F * Fᴴ = P p)
    (hf : ∀ w : NativeFiber P p, (e ⟨p, w⟩).2 = frameBackward F w.1)
    (z : H2) : ((e.symm p z : NativeFiber P p) : H4) = frameForward F z := by
  let w : NativeFiber P p := frameFiberEquiv F (P p) hl hr z
  have hw : (e ⟨p, w⟩).2 = z := by
    rw [hf]
    exact (frame_inverse F (P p) hl hr).1 z
  have hi := e.symm_proj_apply (⟨p, w⟩ : Bundle.TotalSpace H2 (NativeFiber P)) hp
  rw [hw] at hi
  exact congrArg (fun q : NativeFiber P p => (q : H4)) hi

private theorem fixedPlus_forward (a p : S4) (w : NativePlus p) :
    ((plusChart a) ⟨p, w⟩).2 = frameBackward (fixedPlusFrame a p) w.1 := by
  classical
  change (trivializationAt H2 NativePlus a ⟨p, w⟩).2 = _
  by_cases ha : a ∈ S4ProjectorFrames.UN
  · rw [plus_chart_north a ha]
    simp only [fixedPlusFrame, if_pos ha]
    rfl
  · rw [plus_chart_south a ha]
    simp only [fixedPlusFrame, if_neg ha]
    rfl

private theorem fixedMinus_forward (a p : S4) (w : NativeMinus p) :
    ((minusChart a) ⟨p, w⟩).2 = frameBackward (fixedMinusFrame a p) w.1 := by
  classical
  change (trivializationAt H2 NativeMinus a ⟨p, w⟩).2 = _
  by_cases ha : a ∈ S4ProjectorFrames.UN
  · rw [minus_chart_north a ha]
    simp only [fixedMinusFrame, if_pos ha]
    rfl
  · rw [minus_chart_south a ha]
    simp only [fixedMinusFrame, if_neg ha]
    rfl

private theorem fixedPlus_inverse (a p : S4) (hp : p ∈ (plusChart a).baseSet) (z : H2) :
    (((plusChart a).symm p z : NativePlus p) : H4) = frameForward (fixedPlusFrame a p) z := by
  classical
  by_cases ha : a ∈ S4ProjectorFrames.UN
  · have hn : p ∈ S4ProjectorFrames.UN := by
      have h := hp
      change p ∈ (trivializationAt H2 NativePlus a).baseSet at h
      rw [plus_chart_north a ha] at h
      exact h
    have hl := (S4ProjectorFrames.frame_identities.1 p hn).1
    have hr := (S4ProjectorFrames.frame_identities.1 p hn).2.1
    have hf : ∀ w : NativePlus p, ((plusChart a) ⟨p, w⟩).2 =
        frameBackward (S4ProjectorFrames.FNplus p) w.1 := by
      intro w
      simpa [fixedPlusFrame, ha] using fixedPlus_forward a p w
    have h := inverse_from_frame S4AmbientClifford.Pplus (plusChart a) p
      (S4ProjectorFrames.FNplus p) hp hl hr hf z
    simpa [fixedPlusFrame, ha] using h
  · have hs : p ∈ S4ProjectorFrames.US := by
      have h := hp
      change p ∈ (trivializationAt H2 NativePlus a).baseSet at h
      rw [plus_chart_south a ha] at h
      exact h
    have hl := (S4ProjectorFrames.frame_identities.2 p hs).1
    have hr := (S4ProjectorFrames.frame_identities.2 p hs).2.1
    have hf : ∀ w : NativePlus p, ((plusChart a) ⟨p, w⟩).2 =
        frameBackward (S4ProjectorFrames.FSplus p) w.1 := by
      intro w
      simpa [fixedPlusFrame, ha] using fixedPlus_forward a p w
    have h := inverse_from_frame S4AmbientClifford.Pplus (plusChart a) p
      (S4ProjectorFrames.FSplus p) hp hl hr hf z
    simpa [fixedPlusFrame, ha] using h

private theorem fixedMinus_inverse (a p : S4) (hp : p ∈ (minusChart a).baseSet) (z : H2) :
    (((minusChart a).symm p z : NativeMinus p) : H4) = frameForward (fixedMinusFrame a p) z := by
  classical
  by_cases ha : a ∈ S4ProjectorFrames.UN
  · have hn : p ∈ S4ProjectorFrames.UN := by
      have h := hp
      change p ∈ (trivializationAt H2 NativeMinus a).baseSet at h
      rw [minus_chart_north a ha] at h
      exact h
    have hl := (S4ProjectorFrames.frame_identities.1 p hn).2.2.2.1
    have hr := (S4ProjectorFrames.frame_identities.1 p hn).2.2.2.2.1
    have hf : ∀ w : NativeMinus p, ((minusChart a) ⟨p, w⟩).2 =
        frameBackward (S4ProjectorFrames.FNminus p) w.1 := by
      intro w
      simpa [fixedMinusFrame, ha] using fixedMinus_forward a p w
    have h := inverse_from_frame S4AmbientClifford.Pminus (minusChart a) p
      (S4ProjectorFrames.FNminus p) hp hl hr hf z
    simpa [fixedMinusFrame, ha] using h
  · have hs : p ∈ S4ProjectorFrames.US := by
      have h := hp
      change p ∈ (trivializationAt H2 NativeMinus a).baseSet at h
      rw [minus_chart_south a ha] at h
      exact h
    have hl := (S4ProjectorFrames.frame_identities.2 p hs).2.2.2.1
    have hr := (S4ProjectorFrames.frame_identities.2 p hs).2.2.2.2.1
    have hf : ∀ w : NativeMinus p, ((minusChart a) ⟨p, w⟩).2 =
        frameBackward (S4ProjectorFrames.FSminus p) w.1 := by
      intro w
      simpa [fixedMinusFrame, ha] using fixedMinus_forward a p w
    have h := inverse_from_frame S4AmbientClifford.Pminus (minusChart a) p
      (S4ProjectorFrames.FSminus p) hp hl hr hf z
    simpa [fixedMinusFrame, ha] using h

private theorem frameNativeCoefficientPlus_eq (a c : S4) (t : T4)
    (ha : t.proj ∈ (plusChart a).baseSet) (hc : t.proj ∈ (minusChart c).baseSet) :
    frameNativeCoefficientPlus a c t =
      ((minusChart c).continuousLinearMapAt ℂ t.proj) ∘L
        (LinearMap.toContinuousLinearMap (nativeCliffordPlus t.proj t.snd)) ∘L
        ((plusChart a).symmL ℂ t.proj) := by
  let f := ((minusChart c).continuousLinearMapAt ℂ t.proj) ∘L
    (LinearMap.toContinuousLinearMap (nativeCliffordPlus t.proj t.snd)) ∘L
    ((plusChart a).symmL ℂ t.proj)
  have hr : (frameBackwardOperator (fixedMinusFrame c t.proj)).comp
      ((ambientActionOperator (S4NativeClifford.nativeClifford t.proj t.snd)).comp
        (frameForwardOperator (fixedPlusFrame a t.proj))) = f.restrictScalars ℝ := by
    apply ContinuousLinearMap.ext
    intro z
    dsimp only [f]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Bundle.Trivialization.symmL_apply _ ha,
      (minusChart c).continuousLinearMapAt_apply_of_mem ℂ hc]
    change frameBackward (fixedMinusFrame c t.proj)
      (act (S4NativeClifford.nativeClifford t.proj t.snd)
        (frameForward (fixedPlusFrame a t.proj) z)) = _
    rw [fixedMinus_forward]
    change frameBackward (fixedMinusFrame c t.proj)
      (act (S4NativeClifford.nativeClifford t.proj t.snd)
        (frameForward (fixedPlusFrame a t.proj) z)) =
      frameBackward (fixedMinusFrame c t.proj)
        (act (S4NativeClifford.nativeClifford t.proj t.snd)
          (((plusChart a).symm t.proj z : NativePlus t.proj) : H4))
    rw [fixedPlus_inverse a t.proj ha z]
  change S4TwistedTransitionSmoothness.columnRecovery _ = f
  rw [hr, S4TwistedTransitionSmoothness.columnRecovery_restrictScalars]

private theorem frameNativeCoefficientMinus_eq (a c : S4) (t : T4)
    (ha : t.proj ∈ (minusChart a).baseSet) (hc : t.proj ∈ (plusChart c).baseSet) :
    frameNativeCoefficientMinus a c t =
      ((plusChart c).continuousLinearMapAt ℂ t.proj) ∘L
        (LinearMap.toContinuousLinearMap (nativeCliffordMinus t.proj t.snd)) ∘L
        ((minusChart a).symmL ℂ t.proj) := by
  let f := ((plusChart c).continuousLinearMapAt ℂ t.proj) ∘L
    (LinearMap.toContinuousLinearMap (nativeCliffordMinus t.proj t.snd)) ∘L
    ((minusChart a).symmL ℂ t.proj)
  have hr : (frameBackwardOperator (fixedPlusFrame c t.proj)).comp
      ((ambientActionOperator (S4NativeClifford.nativeClifford t.proj t.snd)).comp
        (frameForwardOperator (fixedMinusFrame a t.proj))) = f.restrictScalars ℝ := by
    apply ContinuousLinearMap.ext
    intro z
    dsimp only [f]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Bundle.Trivialization.symmL_apply _ ha,
      (plusChart c).continuousLinearMapAt_apply_of_mem ℂ hc]
    change frameBackward (fixedPlusFrame c t.proj)
      (act (S4NativeClifford.nativeClifford t.proj t.snd)
        (frameForward (fixedMinusFrame a t.proj) z)) = _
    rw [fixedPlus_forward]
    change frameBackward (fixedPlusFrame c t.proj)
      (act (S4NativeClifford.nativeClifford t.proj t.snd)
        (frameForward (fixedMinusFrame a t.proj) z)) =
      frameBackward (fixedPlusFrame c t.proj)
        (act (S4NativeClifford.nativeClifford t.proj t.snd)
          (((minusChart a).symm t.proj z : NativeMinus t.proj) : H4))
    rw [fixedMinus_inverse a t.proj ha z]
  change S4TwistedTransitionSmoothness.columnRecovery _ = f
  rw [hr, S4TwistedTransitionSmoothness.columnRecovery_restrictScalars]

run_cmd do let e ← IO.getStderr; e.putStrLn "B147:TENSOR_COEFFICIENT:NOT_PASS"; e.flush

set_option maxSynthPendingDepth 4 in
theorem twisted_coefficients_smooth :
  (∀ (a c : S4), ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, TensorModel →L[ℂ] TensorModel) ∞
 (twistedCoefficientPlus a c) ((fun t : T4 => t.proj) ⁻¹' ((plusChart a).baseSet ∩ (minusChart c).baseSet))) ∧
(∀ (a c : S4), ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, TensorModel →L[ℂ] TensorModel) ∞
 (twistedCoefficientMinus a c) ((fun t : T4 => t.proj) ⁻¹' ((minusChart a).baseSet ∩ (plusChart c).baseSet))) := by
  constructor <;> intro a c
  · have h := (ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := H2 →L[ℂ] H2)
      (F := (H2 →L[ℂ] H2) →L[ℝ] (TensorModel →L[ℂ] TensorModel)) (n := ∞)
      S4TwistedTransitionSmoothness.tensorMapBilinearReal).comp_contMDiffOn
      (frameNativeCoefficientPlus_smooth a c)
    have h' := h.clm_apply (contMDiffOn_const : ContMDiffOn (𝓡 4).tangent
      𝓘(ℝ, H2 →L[ℂ] H2) ∞ (fun _ : T4 => ContinuousLinearMap.id ℂ ASDSectors.SU2Model) _)
    apply h'.congr
    intro t ht
    simp only [Function.comp_apply]
    rw [frameNativeCoefficientPlus_eq a c t ht.1 ht.2]
    rfl
  · have h := (ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := H2 →L[ℂ] H2)
      (F := (H2 →L[ℂ] H2) →L[ℝ] (TensorModel →L[ℂ] TensorModel)) (n := ∞)
      S4TwistedTransitionSmoothness.tensorMapBilinearReal).comp_contMDiffOn
      (frameNativeCoefficientMinus_smooth a c)
    have h' := h.clm_apply (contMDiffOn_const : ContMDiffOn (𝓡 4).tangent
      𝓘(ℝ, H2 →L[ℂ] H2) ∞ (fun _ : T4 => ContinuousLinearMap.id ℂ ASDSectors.SU2Model) _)
    apply h'.congr
    intro t ht
    simp only [Function.comp_apply]
    rw [frameNativeCoefficientMinus_eq a c t ht.1 ht.2]
    rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B147:ACTUAL_HOM_COORDINATES:NOT_PASS"; e.flush

theorem twisted_clifford_actual_hom_coordinates :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (p₀ p : S4) (v : TangentSpace (𝓡 4) p)
 (hp : p ∈ plusBase E p₀ p₀) (hq : p ∈ minusBase E p₀ p₀),
 ContinuousLinearMap.inCoordinates TensorModel (TwistedPlus E) TensorModel (TwistedMinus E)
  p₀ p p₀ p ((twistedCliffordPlus E p v).restrictScalars ℝ) =
 (twistedCoefficientPlus p₀ p₀ (Bundle.TotalSpace.mk' S4StereographicMetric.E4 p v)).restrictScalars ℝ) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (p₀ p : S4) (v : TangentSpace (𝓡 4) p)
 (hp : p ∈ minusBase E p₀ p₀) (hq : p ∈ plusBase E p₀ p₀),
 ContinuousLinearMap.inCoordinates TensorModel (TwistedMinus E) TensorModel (TwistedPlus E)
  p₀ p p₀ p ((twistedCliffordMinus E p v).restrictScalars ℝ) =
 (twistedCoefficientMinus p₀ p₀ (Bundle.TotalSpace.mk' S4StereographicMetric.E4 p v)).restrictScalars ℝ) := by
  constructor <;> intro E
  all_goals
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  · intro p₀ p v hp hq
    have hp' : p ∈ (trivializationAt TensorModel (TwistedPlus E) p₀).baseSet := hp
    have hq' : p ∈ (trivializationAt TensorModel (TwistedMinus E) p₀).baseSet := hq
    rw [ContinuousLinearMap.inCoordinates_eq hp' hq']
    ext z
    have h := twisted_clifford_actual_chart_values.1 E p₀ p₀ p₀ p v hp hq
    rw [(minusChart p₀).coe_continuousLinearEquivAt_eq' (R := ℂ) hq.1,
      (plusChart p₀).symm_continuousLinearEquivAt_eq' (R := ℂ) hp.1] at h
    have hf (w : TwistedMinus E p) :
        (trivializationAt TensorModel (TwistedMinus E) p₀ ⟨p, w⟩).2 =
          minusEquiv E p₀ p₀ p hq w := by
      change (minusPretrivialization E p₀ p₀ ⟨p, w⟩).2 = _
      rw [congrFun (minus_pretrivialization_values E p₀ p₀).1 ⟨p, w⟩]
      simp only [dif_pos hq]
    have hb : (trivializationAt TensorModel (TwistedPlus E) p₀).symm p z =
        (plusEquiv E p₀ p₀ p hp).symm z := by
      change (plusPretrivialization E p₀ p₀).symm p z = _
      apply Bundle.TotalSpace.mk_injective p
      rw [Bundle.Pretrivialization.mk_symm _ hp]
      rw [congrFun (plus_pretrivialization_values E p₀ p₀).2.1 (p, z)]
      simp only [dif_pos hp]
    have hz := congrArg (fun f : TensorModel →L[ℂ] TensorModel => f z) h
    simpa [twistedCoefficientPlus, ContinuousLinearMap.comp_apply,
      Bundle.Trivialization.coe_continuousLinearEquivAt_eq,
      Bundle.Trivialization.symm_continuousLinearEquivAt_eq, hf, hb] using hz
  · intro p₀ p v hp hq
    have hp' : p ∈ (trivializationAt TensorModel (TwistedMinus E) p₀).baseSet := hp
    have hq' : p ∈ (trivializationAt TensorModel (TwistedPlus E) p₀).baseSet := hq
    rw [ContinuousLinearMap.inCoordinates_eq hp' hq']
    ext z
    have h := twisted_clifford_actual_chart_values.2 E p₀ p₀ p₀ p v hp hq
    rw [(plusChart p₀).coe_continuousLinearEquivAt_eq' (R := ℂ) hq.1,
      (minusChart p₀).symm_continuousLinearEquivAt_eq' (R := ℂ) hp.1] at h
    have hf (w : TwistedPlus E p) :
        (trivializationAt TensorModel (TwistedPlus E) p₀ ⟨p, w⟩).2 =
          plusEquiv E p₀ p₀ p hq w := by
      change (plusPretrivialization E p₀ p₀ ⟨p, w⟩).2 = _
      rw [congrFun (plus_pretrivialization_values E p₀ p₀).1 ⟨p, w⟩]
      simp only [dif_pos hq]
    have hb : (trivializationAt TensorModel (TwistedMinus E) p₀).symm p z =
        (minusEquiv E p₀ p₀ p hp).symm z := by
      change (minusPretrivialization E p₀ p₀).symm p z = _
      apply Bundle.TotalSpace.mk_injective p
      rw [Bundle.Pretrivialization.mk_symm _ hp]
      rw [congrFun (minus_pretrivialization_values E p₀ p₀).2.1 (p, z)]
      simp only [dif_pos hp]
    have hz := congrArg (fun f : TensorModel →L[ℂ] TensorModel => f z) h
    simpa [twistedCoefficientMinus, ContinuousLinearMap.comp_apply,
      Bundle.Trivialization.coe_continuousLinearEquivAt_eq,
      Bundle.Trivialization.symm_continuousLinearEquivAt_eq, hf, hb] using hz

run_cmd do let e ← IO.getStderr; e.putStrLn "B147:GLOBAL_HOM:NOT_PASS"; e.flush

set_option maxSynthPendingDepth 4 in
theorem twisted_clifford_hom_smooth :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
ContMDiff (𝓡 4).tangent ((𝓡 4).prod 𝓘(ℝ, TensorModel →L[ℝ] TensorModel)) ∞
 (fun t : T4 => Bundle.TotalSpace.mk' (TensorModel →L[ℝ] TensorModel)
  (E := fun p : S4 => TwistedPlus E p →L[ℝ] TwistedMinus E p)
  t.proj ((twistedCliffordPlus E t.proj t.snd).restrictScalars ℝ))) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
ContMDiff (𝓡 4).tangent ((𝓡 4).prod 𝓘(ℝ, TensorModel →L[ℝ] TensorModel)) ∞
 (fun t : T4 => Bundle.TotalSpace.mk' (TensorModel →L[ℝ] TensorModel)
  (E := fun p : S4 => TwistedMinus E p →L[ℝ] TwistedPlus E p)
  t.proj ((twistedCliffordMinus E t.proj t.snd).restrictScalars ℝ))) := by
  constructor <;> intro E
  all_goals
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
  · intro t₀
    let U : Set T4 := (fun t : T4 => t.proj) ⁻¹' (plusBase E t₀.proj t₀.proj ∩ minusBase E t₀.proj t₀.proj)
    have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞ (fun t : T4 => t.proj) :=
      contMDiff_proj (TangentSpace (𝓡 4))
    have hU : IsOpen U := ((plus_base_open E t₀.proj t₀.proj).inter
      (minus_base_open E t₀.proj t₀.proj)).preimage hp.continuous
    have ht₀ : t₀ ∈ U := ⟨plus_base_cover E t₀.proj, minus_base_cover E t₀.proj⟩
    have hsub : U ⊆ (fun t : T4 => t.proj) ⁻¹'
        ((plusChart t₀.proj).baseSet ∩ (minusChart t₀.proj).baseSet) := by
      intro t ht
      exact ⟨ht.1.1, ht.2.1⟩
    have hs := (twisted_coefficients_smooth.1 t₀.proj t₀.proj).mono hsub
    have hs' := (ContinuousLinearMap.restrictScalarsIsometry ℂ TensorModel TensorModel ℝ ℝ).toContinuousLinearMap.contMDiff.comp_contMDiffOn hs
    have hrhs := hs'.contMDiffAt (hU.mem_nhds ht₀)
    have heq : (fun t : T4 => ContinuousLinearMap.inCoordinates TensorModel (TwistedPlus E)
        TensorModel (TwistedMinus E) t₀.proj t.proj t₀.proj t.proj
        ((twistedCliffordPlus E t.proj t.snd).restrictScalars ℝ)) =ᶠ[𝓝 t₀]
        (fun t => (twistedCoefficientPlus t₀.proj t₀.proj t).restrictScalars ℝ) := by
      filter_upwards [hU.mem_nhds ht₀] with t ht
      exact twisted_clifford_actual_hom_coordinates.1 E t₀.proj t.proj t.snd ht.1 ht.2
    apply (contMDiffAt_hom_bundle (fun t : T4 => Bundle.TotalSpace.mk'
      (TensorModel →L[ℝ] TensorModel) t.proj
      ((twistedCliffordPlus E t.proj t.snd).restrictScalars ℝ))).mpr
    exact ⟨contMDiffAt_proj (TangentSpace (𝓡 4)), hrhs.congr_of_eventuallyEq heq⟩
  · intro t₀
    let U : Set T4 := (fun t : T4 => t.proj) ⁻¹' (minusBase E t₀.proj t₀.proj ∩ plusBase E t₀.proj t₀.proj)
    have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞ (fun t : T4 => t.proj) :=
      contMDiff_proj (TangentSpace (𝓡 4))
    have hU : IsOpen U := ((minus_base_open E t₀.proj t₀.proj).inter
      (plus_base_open E t₀.proj t₀.proj)).preimage hp.continuous
    have ht₀ : t₀ ∈ U := ⟨minus_base_cover E t₀.proj, plus_base_cover E t₀.proj⟩
    have hsub : U ⊆ (fun t : T4 => t.proj) ⁻¹'
        ((minusChart t₀.proj).baseSet ∩ (plusChart t₀.proj).baseSet) := by
      intro t ht
      exact ⟨ht.1.1, ht.2.1⟩
    have hs := (twisted_coefficients_smooth.2 t₀.proj t₀.proj).mono hsub
    have hs' := (ContinuousLinearMap.restrictScalarsIsometry ℂ TensorModel TensorModel ℝ ℝ).toContinuousLinearMap.contMDiff.comp_contMDiffOn hs
    have hrhs := hs'.contMDiffAt (hU.mem_nhds ht₀)
    have heq : (fun t : T4 => ContinuousLinearMap.inCoordinates TensorModel (TwistedMinus E)
        TensorModel (TwistedPlus E) t₀.proj t.proj t₀.proj t.proj
        ((twistedCliffordMinus E t.proj t.snd).restrictScalars ℝ)) =ᶠ[𝓝 t₀]
        (fun t => (twistedCoefficientMinus t₀.proj t₀.proj t).restrictScalars ℝ) := by
      filter_upwards [hU.mem_nhds ht₀] with t ht
      exact twisted_clifford_actual_hom_coordinates.2 E t₀.proj t.proj t.snd ht.1 ht.2
    apply (contMDiffAt_hom_bundle (fun t : T4 => Bundle.TotalSpace.mk'
      (TensorModel →L[ℝ] TensorModel) t.proj
      ((twistedCliffordMinus E t.proj t.snd).restrictScalars ℝ))).mpr
    exact ⟨contMDiffAt_proj (TangentSpace (𝓡 4)), hrhs.congr_of_eventuallyEq heq⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B147:SECTION_APPLICATION:NOT_PASS"; e.flush

theorem twisted_clifford_smooth_section_apply :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (V : (p : S4) → TangentSpace (𝓡 4) p) (σ : (p : S4) → TwistedPlus E p),
 ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 p (V p)) →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
 (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (twistedCliffordPlus E p (V p) (σ p)))) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (V : (p : S4) → TangentSpace (𝓡 4) p) (σ : (p : S4) → TwistedMinus E p),
 ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 p (V p)) →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
 (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (twistedCliffordMinus E p (V p) (σ p)))) := by
  constructor <;> intro E
  all_goals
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
  · intro V σ hV hσ
    have h := (twisted_clifford_hom_smooth.1 E).comp hV
    simpa [Function.comp_def] using h.clm_bundle_apply hσ
  · intro V σ hV hσ
    have h := (twisted_clifford_hom_smooth.2 E).comp hV
    simpa [Function.comp_def] using h.clm_bundle_apply hσ

-- All proof bodies are unverified candidates.

run_cmd do let e ← IO.getStderr; e.putStrLn "B147:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth

local instance KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace : InnerProductSpace ℂ KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
universe v
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts
local instance KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) : NormedSpace ℝ (TwistedPlus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) : IsScalarTower ℝ ℂ (TwistedPlus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) : SMulCommClass ℂ ℝ (TwistedPlus E p) := IsScalarTower.to_smulCommClass'
local instance KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) : NormedSpace ℝ (TwistedMinus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) : IsScalarTower ℝ ℂ (TwistedMinus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) : SMulCommClass ℂ ℝ (TwistedMinus E p) := IsScalarTower.to_smulCommClass'
