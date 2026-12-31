import KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
open Set Function Bundle Manifold Topology Filter Module
open scoped Manifold Matrix ComplexConjugate ContDiff Matrix.Norms.Elementwise InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivativeSmooth
abbrev E4 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.E4
abbrev S4 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.S4
abbrev H2 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H2
abbrev H4 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H4
abbrev Mat42 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.Mat42
local instance : ChartedSpace Mat42 Mat42 := chartedSpaceSelf Mat42

open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles

-- Candidate only: the real scalar structure is inherited from the complex fibers.
#eval IO.eprintln "NOT_PASS B139 BF_BEGIN"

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

#eval IO.eprintln "NOT_PASS B139 BF_END_AMBIENT_BEGIN"

private theorem ambient_smooth_plus (σ : (q : S4) → NativePlus q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (∞+1)
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) Set.univ) :
    ContMDiff (𝓡 4) 𝓘(ℝ,H4) ∞ (fun q : S4 => (σ q : H4)) := by
  have hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) := by
    apply contMDiffOn_univ.mp
    simpa using hσ
  have he := S4NativeSpinBundles.nativePlus_embedding_smooth.comp hs
  simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using he.snd

private theorem ambient_smooth_minus (σ : (q : S4) → NativeMinus q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (∞+1)
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) Set.univ) :
    ContMDiff (𝓡 4) 𝓘(ℝ,H4) ∞ (fun q : S4 => (σ q : H4)) := by
  have hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) := by
    apply contMDiffOn_univ.mp
    simpa using hσ
  have he := S4NativeSpinBundles.nativeMinus_embedding_smooth.comp hs
  simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using he.snd

-- The chart is chosen once at the fixed base point, not separately at q.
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

private theorem act_mul_local (A B : S4GrassmannConnection.M) (z : H4) :
    S4GrassmannConnection.act (A * B) z =
      S4GrassmannConnection.act A (S4GrassmannConnection.act B z) := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_mulVec]

private theorem act_zero_local (A : S4GrassmannConnection.M) :
    S4GrassmannConnection.act A 0 = 0 := by
  ext i
  simp [S4GrassmannConnection.act]

private theorem covariant_plus_of_section (σ : (q : S4) → NativePlus q)
    (p : S4) (u : TangentSpace (𝓡 4) p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q => (σ q : H4)) p) :
    S4GrassmannConnection.covariant p u (fun q => (σ q : H4)) =
      S4GrassmannConnection.act (S4AmbientClifford.Pplus p)
        (mvfderiv (𝓡 4) (fun q => (σ q : H4)) p u) := by
  let ψ : S4 → H4 := fun q => (σ q : H4)
  have hs : (fun q : S4 => S4GrassmannConnection.act (S4AmbientClifford.Pplus q) (ψ q)) = ψ := by
    funext q
    exact (σ q).property
  have hz : (fun q : S4 => S4GrassmannConnection.act (S4AmbientClifford.Pminus q) (ψ q)) = 0 := by
    funext q
    have h := congrArg (S4GrassmannConnection.act (S4AmbientClifford.Pminus q)) (congrFun hs q)
    have hp := S4AmbientClifford.chirality_projectors q
    simpa [← act_mul_local, hp.2.2.2.2.2.2.1, S4GrassmannConnection.act] using h.symm
  have hzval : S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (ψ p) = 0 := congrFun hz p
  have hdz : NormedSpace.fromTangentSpace (S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (ψ p))
      ((mfderiv (𝓡 4) 𝓘(ℝ,H4) (fun q => S4GrassmannConnection.act (S4AmbientClifford.Pminus q) (ψ q)) p) u) = 0 := by
    rw [hzval, hz]
    change (mfderiv (𝓡 4) 𝓘(ℝ,H4) (fun _ : S4 => (0 : H4)) p) u = 0
    rw [mfderiv_const]
    rfl
  change S4GrassmannConnection.covariant p u ψ = _
  rw [S4GrassmannConnection.grassmann_splitting p u ψ hψ, hdz]
  simp only [act_zero_local, add_zero]
  rw [show S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (ψ p) = ψ p from congrFun hs p, hs]
  rfl

private theorem covariant_minus_of_section (σ : (q : S4) → NativeMinus q)
    (p : S4) (u : TangentSpace (𝓡 4) p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q => (σ q : H4)) p) :
    S4GrassmannConnection.covariant p u (fun q => (σ q : H4)) =
      S4GrassmannConnection.act (S4AmbientClifford.Pminus p)
        (mvfderiv (𝓡 4) (fun q => (σ q : H4)) p u) := by
  let ψ : S4 → H4 := fun q => (σ q : H4)
  have hs : (fun q : S4 => S4GrassmannConnection.act (S4AmbientClifford.Pminus q) (ψ q)) = ψ := by
    funext q
    exact (σ q).property
  have hz : (fun q : S4 => S4GrassmannConnection.act (S4AmbientClifford.Pplus q) (ψ q)) = 0 := by
    funext q
    have h := congrArg (S4GrassmannConnection.act (S4AmbientClifford.Pplus q)) (congrFun hs q)
    have hp := S4AmbientClifford.chirality_projectors q
    simpa [← act_mul_local, hp.2.2.2.2.2.1, S4GrassmannConnection.act] using h.symm
  have hzval : S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (ψ p) = 0 := congrFun hz p
  have hdz : NormedSpace.fromTangentSpace (S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (ψ p))
      ((mfderiv (𝓡 4) 𝓘(ℝ,H4) (fun q => S4GrassmannConnection.act (S4AmbientClifford.Pplus q) (ψ q)) p) u) = 0 := by
    rw [hzval, hz]
    change (mfderiv (𝓡 4) 𝓘(ℝ,H4) (fun _ : S4 => (0 : H4)) p) u = 0
    rw [mfderiv_const]
    rfl
  change S4GrassmannConnection.covariant p u ψ = _
  rw [S4GrassmannConnection.grassmann_splitting p u ψ hψ, hdz]
  simp only [act_zero_local, zero_add]
  rw [show S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (ψ p) = ψ p from congrFun hs p, hs]
  rfl

private theorem frameBackward_projector (F : Mat42) (z : H4)
    (hF : Fᴴ * F = 1) :
    frameBackward F (S4GrassmannConnection.act (F * Fᴴ) z) = frameBackward F z := by
  apply WithLp.ofLp_injective 2
  simp [frameBackward, S4GrassmannConnection.act, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, hF]

private theorem spin_plus_ambient_derivative (σ : (q : S4) → NativePlus q)
    (p : S4) (u : TangentSpace (𝓡 4) p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q => (σ q : H4)) p) :
    (S4NativeSpinCovariantDerivative.spinConnectionPlus σ p u : H4) =
      S4GrassmannConnection.act (S4AmbientClifford.Pplus p)
        (mvfderiv (𝓡 4) (fun q => (σ q : H4)) p u) := by
  have hv := congrFun (congrFun (congrFun S4NativeSpinCovariantDerivative.native_spin_data_values.1 σ) p) u
  rw [hv, covariant_plus_of_section σ p u hψ, ← act_mul_local,
    (S4AmbientClifford.chirality_projectors p).1]

private theorem spin_minus_ambient_derivative (σ : (q : S4) → NativeMinus q)
    (p : S4) (u : TangentSpace (𝓡 4) p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q => (σ q : H4)) p) :
    (S4NativeSpinCovariantDerivative.spinConnectionMinus σ p u : H4) =
      S4GrassmannConnection.act (S4AmbientClifford.Pminus p)
        (mvfderiv (𝓡 4) (fun q => (σ q : H4)) p u) := by
  have hv := congrFun (congrFun (congrFun S4NativeSpinCovariantDerivative.native_spin_data_values.2 σ) p) u
  rw [hv, covariant_minus_of_section σ p u hψ, ← act_mul_local,
    (S4AmbientClifford.chirality_projectors p).2.1]

private def ambientDerivativeCoords (ψ : S4 → H4) (p₀ q : S4) : E4 →L[ℝ] H4 :=
  inTangentCoordinates (𝓡 4) 𝓘(ℝ,H4) id ψ
    (mfderiv (𝓡 4) 𝓘(ℝ,H4) ψ) p₀ q

#eval IO.eprintln "NOT_PASS B139 COEFFICIENT_BEGIN"

private theorem coefficient_plus (σ : (q : S4) → NativePlus q) (p₀ q : S4)
    (F : Mat42) (hq : q ∈ (chartAt E4 p₀).source)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q => (σ q : H4)) q)
    (hF : Fᴴ * F = 1) (hP : F * Fᴴ = S4AmbientClifford.Pplus q)
    (hchart : ∀ z : NativePlus q,
      (trivializationAt H2 NativePlus p₀).continuousLinearMapAt ℝ q z = frameBackward F (z : H4)) :
    ContinuousLinearMap.inCoordinates E4 (TangentSpace (𝓡 4)) H2 NativePlus p₀ q p₀ q
      (S4NativeSpinCovariantDerivative.spinConnectionPlus σ q) =
      (frameBackwardOperator F).comp (ambientDerivativeCoords (fun q => (σ q : H4)) p₀ q) := by
  unfold ContinuousLinearMap.inCoordinates ambientDerivativeCoords
  rw [inTangentCoordinates_eq (I := 𝓡 4) (I' := 𝓘(ℝ,H4)) (id : S4 → S4)
    (fun q => (σ q : H4)) (mfderiv (𝓡 4) 𝓘(ℝ,H4) (fun q => (σ q : H4))) hq (by simp)]
  simp only [id_eq]
  rw [← TangentBundle.symmL_trivializationAt_eq_core hq]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, id_eq]
  have hcancel (z : H4) : frameBackward F (S4GrassmannConnection.act (S4AmbientClifford.Pplus q) z) = frameBackward F z := by
    rw [← hP]
    exact frameBackward_projector F z hF
  rw [hchart, spin_plus_ambient_derivative σ q _ hψ, hcancel]
  simp [frameBackwardOperator_apply, mvfderiv, TangentBundle.coordChange_model_space]
  rfl

private theorem coefficient_minus (σ : (q : S4) → NativeMinus q) (p₀ q : S4)
    (F : Mat42) (hq : q ∈ (chartAt E4 p₀).source)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q => (σ q : H4)) q)
    (hF : Fᴴ * F = 1) (hP : F * Fᴴ = S4AmbientClifford.Pminus q)
    (hchart : ∀ z : NativeMinus q,
      (trivializationAt H2 NativeMinus p₀).continuousLinearMapAt ℝ q z = frameBackward F (z : H4)) :
    ContinuousLinearMap.inCoordinates E4 (TangentSpace (𝓡 4)) H2 NativeMinus p₀ q p₀ q
      (S4NativeSpinCovariantDerivative.spinConnectionMinus σ q) =
      (frameBackwardOperator F).comp (ambientDerivativeCoords (fun q => (σ q : H4)) p₀ q) := by
  unfold ContinuousLinearMap.inCoordinates ambientDerivativeCoords
  rw [inTangentCoordinates_eq (I := 𝓡 4) (I' := 𝓘(ℝ,H4)) (id : S4 → S4)
    (fun q => (σ q : H4)) (mfderiv (𝓡 4) 𝓘(ℝ,H4) (fun q => (σ q : H4))) hq (by simp)]
  simp only [id_eq]
  rw [← TangentBundle.symmL_trivializationAt_eq_core hq]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, id_eq]
  have hcancel (z : H4) : frameBackward F (S4GrassmannConnection.act (S4AmbientClifford.Pminus q) z) = frameBackward F z := by
    rw [← hP]
    exact frameBackward_projector F z hF
  rw [hchart, spin_minus_ambient_derivative σ q _ hψ, hcancel]
  simp [frameBackwardOperator_apply, mvfderiv, TangentBundle.coordChange_model_space]
  rfl

private theorem UN_open_local : IsOpen S4ProjectorFrames.UN := by
  apply isOpen_lt continuous_const
  exact (PiLp.continuous_apply 2 _ (0 : Fin 5)).comp continuous_subtype_val

private theorem US_open_local : IsOpen S4ProjectorFrames.US := by
  apply isOpen_lt _ continuous_const
  exact (PiLp.continuous_apply 2 _ (0 : Fin 5)).comp continuous_subtype_val

#eval IO.eprintln "NOT_PASS B139 HOM_BEGIN"

private theorem plus_hom_at_of_frame (σ : (q : S4) → NativePlus q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (∞+1)
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) Set.univ)
    (p₀ : S4) (U : Set S4) (F : S4 → Mat42) (hU : IsOpen U) (hp : p₀ ∈ U)
    (hF : ContMDiffOn (𝓡 4) 𝓘(ℝ,Mat42) ∞ F U)
    (hframe : ∀ q ∈ U, (F q)ᴴ * F q = 1 ∧ F q * (F q)ᴴ = S4AmbientClifford.Pplus q)
    (hchart : ∀ q ∈ U, ∀ z : NativePlus q,
      (trivializationAt H2 NativePlus p₀).continuousLinearMapAt ℝ q z = frameBackward (F q) (z : H4)) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4 →L[ℝ] H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' (E4 →L[ℝ] H2) q
        (S4NativeSpinCovariantDerivative.spinConnectionPlus σ q)) p₀ := by
  have ha := ambient_smooth_plus σ hσ
  have hD : ContMDiffAt (𝓡 4) 𝓘(ℝ,E4 →L[ℝ] H4) ∞
      (ambientDerivativeCoords (fun q => (σ q : H4)) p₀) p₀ := by
    exact ha.contMDiffAt.mfderiv_const (by simp)
  have hB : ContMDiffAt (𝓡 4) 𝓘(ℝ,H4 →L[ℝ] H2) ∞
      (fun q => frameBackwardOperator (F q)) p₀ := by
    exact frameBackwardOperator.contDiff.contMDiff.contMDiffAt.comp p₀
      (hF.contMDiffAt (hU.mem_nhds hp))
  have hrhs := hB.clm_comp hD
  have hp₀ : p₀ ∈ (chartAt E4 p₀).source := mem_chart_source E4 p₀
  have heq : (fun q : S4 => ContinuousLinearMap.inCoordinates E4 (TangentSpace (𝓡 4))
      H2 NativePlus p₀ q p₀ q (S4NativeSpinCovariantDerivative.spinConnectionPlus σ q)) =ᶠ[𝓝 p₀]
      (fun q => (frameBackwardOperator (F q)).comp (ambientDerivativeCoords (fun q => (σ q : H4)) p₀ q)) := by
    filter_upwards [(chartAt E4 p₀).open_source.mem_nhds hp₀, hU.mem_nhds hp] with q hq hqU
    exact coefficient_plus σ p₀ q (F q) hq (ha.mdifferentiableAt (x := q) (by simp))
      (hframe q hqU).1 (hframe q hqU).2 (hchart q hqU)
  have hc := hrhs.congr_of_eventuallyEq heq
  apply (contMDiffAt_hom_bundle
    (fun q : S4 => Bundle.TotalSpace.mk' (E4 →L[ℝ] H2) q
      (S4NativeSpinCovariantDerivative.spinConnectionPlus σ q))).mpr
  exact ⟨contMDiffAt_id, hc⟩

private theorem minus_hom_at_of_frame (σ : (q : S4) → NativeMinus q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (∞+1)
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) Set.univ)
    (p₀ : S4) (U : Set S4) (F : S4 → Mat42) (hU : IsOpen U) (hp : p₀ ∈ U)
    (hF : ContMDiffOn (𝓡 4) 𝓘(ℝ,Mat42) ∞ F U)
    (hframe : ∀ q ∈ U, (F q)ᴴ * F q = 1 ∧ F q * (F q)ᴴ = S4AmbientClifford.Pminus q)
    (hchart : ∀ q ∈ U, ∀ z : NativeMinus q,
      (trivializationAt H2 NativeMinus p₀).continuousLinearMapAt ℝ q z = frameBackward (F q) (z : H4)) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4 →L[ℝ] H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' (E4 →L[ℝ] H2) q
        (S4NativeSpinCovariantDerivative.spinConnectionMinus σ q)) p₀ := by
  have ha := ambient_smooth_minus σ hσ
  have hD : ContMDiffAt (𝓡 4) 𝓘(ℝ,E4 →L[ℝ] H4) ∞
      (ambientDerivativeCoords (fun q => (σ q : H4)) p₀) p₀ := by
    exact ha.contMDiffAt.mfderiv_const (by simp)
  have hB : ContMDiffAt (𝓡 4) 𝓘(ℝ,H4 →L[ℝ] H2) ∞
      (fun q => frameBackwardOperator (F q)) p₀ := by
    exact frameBackwardOperator.contDiff.contMDiff.contMDiffAt.comp p₀
      (hF.contMDiffAt (hU.mem_nhds hp))
  have hrhs := hB.clm_comp hD
  have hp₀ : p₀ ∈ (chartAt E4 p₀).source := mem_chart_source E4 p₀
  have heq : (fun q : S4 => ContinuousLinearMap.inCoordinates E4 (TangentSpace (𝓡 4))
      H2 NativeMinus p₀ q p₀ q (S4NativeSpinCovariantDerivative.spinConnectionMinus σ q)) =ᶠ[𝓝 p₀]
      (fun q => (frameBackwardOperator (F q)).comp (ambientDerivativeCoords (fun q => (σ q : H4)) p₀ q)) := by
    filter_upwards [(chartAt E4 p₀).open_source.mem_nhds hp₀, hU.mem_nhds hp] with q hq hqU
    exact coefficient_minus σ p₀ q (F q) hq (ha.mdifferentiableAt (x := q) (by simp))
      (hframe q hqU).1 (hframe q hqU).2 (hchart q hqU)
  have hc := hrhs.congr_of_eventuallyEq heq
  apply (contMDiffAt_hom_bundle
    (fun q : S4 => Bundle.TotalSpace.mk' (E4 →L[ℝ] H2) q
      (S4NativeSpinCovariantDerivative.spinConnectionMinus σ q))).mpr
  exact ⟨contMDiffAt_id, hc⟩

#eval IO.eprintln "NOT_PASS B139 PUBLIC_BEGIN"

theorem native_spin_hom_smooth :
(∀ (σ : (q:S4) → KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.NativePlus q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (∞+1) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) Set.univ →
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4→L[ℝ]H2)) ∞ (fun q:S4 => Bundle.TotalSpace.mk' (E4→L[ℝ]H2) q (KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative.spinConnectionPlus σ q)) Set.univ) ∧
(∀ (σ : (q:S4) → KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.NativeMinus q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (∞+1) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) Set.univ →
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4→L[ℝ]H2)) ∞ (fun q:S4 => Bundle.TotalSpace.mk' (E4→L[ℝ]H2) q (KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative.spinConnectionMinus σ q)) Set.univ) := by
  constructor
  · intro σ hσ
    apply contMDiffOn_univ.mpr
    intro p₀
    classical
    by_cases hn : p₀ ∈ S4ProjectorFrames.UN
    · apply plus_hom_at_of_frame σ hσ p₀ S4ProjectorFrames.UN S4ProjectorFrames.FNplus
        UN_open_local hn S4ProjectorFrames.frame_transition_smoothness.1
        (fun q hq => ⟨(S4ProjectorFrames.frame_identities.1 q hq).1,
          (S4ProjectorFrames.frame_identities.1 q hq).2.1⟩)
      intro q hq z
      have hb : q ∈ (trivializationAt H2 NativePlus p₀).baseSet := by
        rw [plus_chart_north p₀ hn]
        change q ∈ actualPlusAtlas.north.baseSet
        rw [actualPlusAtlas.north_base]
        exact hq
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb]
      rw [plus_chart_north p₀ hn]
      rfl
    · have hs : p₀ ∈ S4ProjectorFrames.US := by
        have h : p₀ ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by
          rw [hemisphere_cover]; trivial
        exact h.resolve_left hn
      apply plus_hom_at_of_frame σ hσ p₀ S4ProjectorFrames.US S4ProjectorFrames.FSplus
        US_open_local hs S4ProjectorFrames.frame_transition_smoothness.2.2.1
        (fun q hq => ⟨(S4ProjectorFrames.frame_identities.2 q hq).1,
          (S4ProjectorFrames.frame_identities.2 q hq).2.1⟩)
      intro q hq z
      have hb : q ∈ (trivializationAt H2 NativePlus p₀).baseSet := by
        rw [plus_chart_south p₀ hn]
        change q ∈ actualPlusAtlas.south.baseSet
        rw [actualPlusAtlas.south_base]
        exact hq
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb]
      rw [plus_chart_south p₀ hn]
      rfl
  · intro σ hσ
    apply contMDiffOn_univ.mpr
    intro p₀
    classical
    by_cases hn : p₀ ∈ S4ProjectorFrames.UN
    · apply minus_hom_at_of_frame σ hσ p₀ S4ProjectorFrames.UN S4ProjectorFrames.FNminus
        UN_open_local hn S4ProjectorFrames.frame_transition_smoothness.2.1
        (fun q hq => ⟨(S4ProjectorFrames.frame_identities.1 q hq).2.2.2.1,
          (S4ProjectorFrames.frame_identities.1 q hq).2.2.2.2.1⟩)
      intro q hq z
      have hb : q ∈ (trivializationAt H2 NativeMinus p₀).baseSet := by
        rw [minus_chart_north p₀ hn]
        change q ∈ actualMinusAtlas.north.baseSet
        rw [actualMinusAtlas.north_base]
        exact hq
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb]
      rw [minus_chart_north p₀ hn]
      rfl
    · have hs : p₀ ∈ S4ProjectorFrames.US := by
        have h : p₀ ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by
          rw [hemisphere_cover]; trivial
        exact h.resolve_left hn
      apply minus_hom_at_of_frame σ hσ p₀ S4ProjectorFrames.US S4ProjectorFrames.FSminus
        US_open_local hs S4ProjectorFrames.frame_transition_smoothness.2.2.2.1
        (fun q hq => ⟨(S4ProjectorFrames.frame_identities.2 q hq).2.2.2.1,
          (S4ProjectorFrames.frame_identities.2 q hq).2.2.2.2.1⟩)
      intro q hq z
      have hb : q ∈ (trivializationAt H2 NativeMinus p₀).baseSet := by
        rw [minus_chart_south p₀ hn]
        change q ∈ actualMinusAtlas.south.baseSet
        rw [actualMinusAtlas.south_base]
        exact hq
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb]
      rw [minus_chart_south p₀ hn]
      rfl

theorem native_spin_covariant_smooth :
CovariantDerivative.ContMDiffCovariantDerivative KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative.spinConnectionPlus ∞ ∧
 CovariantDerivative.ContMDiffCovariantDerivative KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative.spinConnectionMinus ∞ := by
  exact ⟨⟨⟨fun {σ} hσ => native_spin_hom_smooth.1 σ hσ⟩⟩,
    ⟨⟨fun {σ} hσ => native_spin_hom_smooth.2 σ hσ⟩⟩⟩

#eval IO.eprintln "NOT_PASS B139 SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivativeSmooth
