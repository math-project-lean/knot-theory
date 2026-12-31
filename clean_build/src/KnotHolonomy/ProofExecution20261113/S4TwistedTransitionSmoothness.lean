import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff TensorProduct InnerProductSpace BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4TwistedTransitionSmoothness
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
universe u

#eval (show IO Unit from do
  let h ← IO.getStderr
  h.putStrLn "B130 BEGIN NOT_PASS"
  h.flush)

def columnMatrixLinear : (H2 →L[ℝ] H2) →ₗ[ℝ] S4ProjectorFrames.M2 :=
  { toFun := fun f i j => (f (EuclideanSpace.single j (1 : ℂ))) i
    map_add' := by
      intro f g
      ext i j
      simp
    map_smul' := by
      intro r f
      ext i j
      simp }

def columnRecovery : (H2 →L[ℝ] H2) →L[ℝ] (H2 →L[ℂ] H2) :=
  (S4NativeSpinBundles.matrixActionComplex.restrictScalars ℝ).comp
    (LinearMap.toContinuousLinearMap columnMatrixLinear)

def tensorMapBilinearComplex : (H2 →L[ℂ] H2) →L[ℂ] (H2 →L[ℂ] H2) →L[ℂ] (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel) := by
  let B : (H2 →L[ℂ] H2) →ₗ[ℂ] (H2 →L[ℂ] H2) →ₗ[ℂ] (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel) :=
    LinearMap.mk₂ ℂ
      (fun (f : H2 →L[ℂ] H2) (g : H2 →L[ℂ] H2) => TensorProduct.mapL f g)
      (by intro f1 f2 g; exact TensorProduct.mapL_add_left f1 f2 g)
      (by intro r f g; exact TensorProduct.mapL_smul_left r f g)
      (by intro f g1 g2; exact TensorProduct.mapL_add_right f g1 g2)
      (by intro r f g; exact TensorProduct.mapL_smul_right r f g)
  have hB : ∀ f g, ‖B f g‖ ≤ 1 * ‖f‖ * ‖g‖ := by
    intro f g
    change ‖TensorProduct.mapL f g‖ ≤ 1 * ‖f‖ * ‖g‖
    simpa only [one_mul] using (TensorProduct.norm_mapL_le f g)
  exact LinearMap.mkContinuous₂ (𝕜 := ℂ) (𝕜₂ := ℂ) (𝕜₃ := ℂ)
    (E := H2 →L[ℂ] H2) (F := H2 →L[ℂ] H2)
    (G := S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel)
    (σ₁₃ := RingHom.id ℂ) (σ₂₃ := RingHom.id ℂ) B 1 hB

def tensorMapBilinearReal : (H2 →L[ℂ] H2) →L[ℝ] (H2 →L[ℂ] H2) →L[ℝ] (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel) :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ (H2 →L[ℂ] H2) (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel) ℝ ℝ).toContinuousLinearMap.comp
    (tensorMapBilinearComplex.restrictScalars ℝ)

#eval (show IO Unit from do
  let h ← IO.getStderr
  h.putStrLn "B130 DATA NOT_PASS"
  h.flush)

theorem columnMatrixLinear_values :
(fun (f : (H2 →L[ℝ] H2)) (i j : Fin 2) => columnMatrixLinear f i j) =
  (fun f i j => (f (EuclideanSpace.single j (1 : ℂ))) i) :=
by rfl

theorem columnRecovery_values :
(fun (f : (H2 →L[ℝ] H2)) => columnRecovery f) =
  (fun f => S4NativeSpinBundles.matrixActionComplex (fun i j => (f (EuclideanSpace.single j (1 : ℂ))) i)) :=
by rfl

theorem columnRecovery_restrictScalars :
∀ f : (H2 →L[ℂ] H2), columnRecovery (f.restrictScalars ℝ) = f :=
by
  intro f
  apply ContinuousLinearMap.ext
  intro x
  have h : (columnRecovery (f.restrictScalars ℝ)).toLinearMap = f.toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
    intro j
    change columnRecovery (f.restrictScalars ℝ) ((EuclideanSpace.basisFun (Fin 2) ℂ) j) = f ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
    rw [EuclideanSpace.basisFun_apply]
    change columnRecovery (f.restrictScalars ℝ) (EuclideanSpace.single j 1) = f (EuclideanSpace.single j 1)
    rw [show columnRecovery (f.restrictScalars ℝ) =
      S4NativeSpinBundles.matrixActionComplex (fun i k => f (EuclideanSpace.single k 1) i) by rfl]
    rw [(S4NativeSpinBundles.matrixActionCLM_values _ _).1]
    ext i
    simp [S4NativeSpinBundles.matrixAction]
  exact LinearMap.congr_fun h x

#eval (show IO Unit from do
  let h ← IO.getStderr
  h.putStrLn "B130 RECOVERY NOT_PASS"
  h.flush)

theorem tensorMapBilinear_values :
(fun (f g : (H2 →L[ℂ] H2)) => tensorMapBilinearComplex f g) =
    (fun f g => TensorProduct.mapL f g) ∧
  (fun (f g : (H2 →L[ℂ] H2)) => tensorMapBilinearReal f g) =
    (fun f g => TensorProduct.mapL f g) :=
by exact ⟨rfl, rfl⟩

set_option maxSynthPendingDepth 4 in
theorem mapL_contMDiffOn :
∀ (s : Set S4) (f g : S4 → (H2 →L[ℂ] H2)),
  ContMDiffOn (𝓡 4) 𝓘(ℝ, (H2 →L[ℂ] H2)) ∞ f s →
  ContMDiffOn (𝓡 4) 𝓘(ℝ, (H2 →L[ℂ] H2)) ∞ g s →
  ContMDiffOn (𝓡 4) 𝓘(ℝ, (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel)) ∞ (fun p => TensorProduct.mapL (f p) (g p)) s :=
by
  intro s f g hf hg
  have h : ContMDiff 𝓘(ℝ, H2 →L[ℂ] H2)
      𝓘(ℝ, (H2 →L[ℂ] H2) →L[ℝ] (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel)) ∞ tensorMapBilinearReal :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := H2 →L[ℂ] H2)
      (F := (H2 →L[ℂ] H2) →L[ℝ] (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel)) (n := ∞) tensorMapBilinearReal
  have hs := (h.comp_contMDiffOn hf).clm_apply hg
  convert hs using 1
  funext p
  exact (congrFun (congrFun tensorMapBilinear_values.2 (f p)) (g p)).symm

theorem plus_coordChange_restrictScalars :
∀ (a a2 p : S4),
  ((S4LocalTwistedCharts.plusChart a).coordChangeL ℂ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℂ] H2).restrictScalars ℝ = ((S4LocalTwistedCharts.plusChart a).coordChangeL ℝ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℝ] H2) :=
by
  intro a a2 p
  by_cases hp : p ∈ (S4LocalTwistedCharts.plusChart a).baseSet ∩ (S4LocalTwistedCharts.plusChart a2).baseSet
  · apply ContinuousLinearMap.ext
    intro x
    change (S4LocalTwistedCharts.plusChart a).coordChangeL ℂ (S4LocalTwistedCharts.plusChart a2) p x =
      (S4LocalTwistedCharts.plusChart a).coordChangeL ℝ (S4LocalTwistedCharts.plusChart a2) p x
    rw [Bundle.Trivialization.coordChangeL_apply _ _ hp,
      Bundle.Trivialization.coordChangeL_apply _ _ hp]
  · apply ContinuousLinearMap.ext
    intro x
    simp [Bundle.Trivialization.coordChangeL, hp]

theorem plus_coordChange_complex_smooth :
∀ (a a2 : S4),
  ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℂ] H2) ∞
    (fun p => ((S4LocalTwistedCharts.plusChart a).coordChangeL ℂ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℂ] H2)) ((S4LocalTwistedCharts.plusChart a).baseSet ∩ (S4LocalTwistedCharts.plusChart a2).baseSet) :=
by
  intro a a2
  have h : ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℝ] H2) ∞
      (fun p => ((S4LocalTwistedCharts.plusChart a).coordChangeL ℝ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℝ] H2))
      ((S4LocalTwistedCharts.plusChart a).baseSet ∩ (S4LocalTwistedCharts.plusChart a2).baseSet) :=
    contMDiffOn_coordChangeL (𝕜 := ℝ) (n := ∞) (S4LocalTwistedCharts.plusChart a) (S4LocalTwistedCharts.plusChart a2)
  have hc := columnRecovery.contMDiff.comp_contMDiffOn h
  apply hc.congr
  intro p hp
  symm
  change columnRecovery ((S4LocalTwistedCharts.plusChart a).coordChangeL ℝ (S4LocalTwistedCharts.plusChart a2) p : _ →L[ℝ] _) = _
  rw [← plus_coordChange_restrictScalars a a2 p]
  exact columnRecovery_restrictScalars _

theorem minus_coordChange_restrictScalars :
∀ (a a2 p : S4),
  ((S4LocalTwistedCharts.minusChart a).coordChangeL ℂ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℂ] H2).restrictScalars ℝ = ((S4LocalTwistedCharts.minusChart a).coordChangeL ℝ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℝ] H2) :=
by
  intro a a2 p
  by_cases hp : p ∈ (S4LocalTwistedCharts.minusChart a).baseSet ∩ (S4LocalTwistedCharts.minusChart a2).baseSet
  · apply ContinuousLinearMap.ext
    intro x
    change (S4LocalTwistedCharts.minusChart a).coordChangeL ℂ (S4LocalTwistedCharts.minusChart a2) p x =
      (S4LocalTwistedCharts.minusChart a).coordChangeL ℝ (S4LocalTwistedCharts.minusChart a2) p x
    rw [Bundle.Trivialization.coordChangeL_apply _ _ hp,
      Bundle.Trivialization.coordChangeL_apply _ _ hp]
  · apply ContinuousLinearMap.ext
    intro x
    simp [Bundle.Trivialization.coordChangeL, hp]

theorem minus_coordChange_complex_smooth :
∀ (a a2 : S4),
  ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℂ] H2) ∞
    (fun p => ((S4LocalTwistedCharts.minusChart a).coordChangeL ℂ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℂ] H2)) ((S4LocalTwistedCharts.minusChart a).baseSet ∩ (S4LocalTwistedCharts.minusChart a2).baseSet) :=
by
  intro a a2
  have h : ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℝ] H2) ∞
      (fun p => ((S4LocalTwistedCharts.minusChart a).coordChangeL ℝ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℝ] H2))
      ((S4LocalTwistedCharts.minusChart a).baseSet ∩ (S4LocalTwistedCharts.minusChart a2).baseSet) :=
    contMDiffOn_coordChangeL (𝕜 := ℝ) (n := ∞) (S4LocalTwistedCharts.minusChart a) (S4LocalTwistedCharts.minusChart a2)
  have hc := columnRecovery.contMDiff.comp_contMDiffOn h
  apply hc.congr
  intro p hp
  symm
  change columnRecovery ((S4LocalTwistedCharts.minusChart a).coordChangeL ℝ (S4LocalTwistedCharts.minusChart a2) p : _ →L[ℝ] _) = _
  rw [← minus_coordChange_restrictScalars a a2 p]
  exact columnRecovery_restrictScalars _

theorem fundamental_coordChange_restrictScalars :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a a2 p : S4),
  ((S4LocalTwistedCharts.fundamentalChart E a).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E a2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model).restrictScalars ℝ = ((S4LocalTwistedCharts.fundamentalChart E a).coordChangeL ℝ (S4LocalTwistedCharts.fundamentalChart E a2) p : ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) :=
by
  intro E a a2 p
  by_cases hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet ∩ (S4LocalTwistedCharts.fundamentalChart E a2).baseSet
  · apply ContinuousLinearMap.ext
    intro x
    change (S4LocalTwistedCharts.fundamentalChart E a).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E a2) p x =
      (S4LocalTwistedCharts.fundamentalChart E a).coordChangeL ℝ (S4LocalTwistedCharts.fundamentalChart E a2) p x
    rw [Bundle.Trivialization.coordChangeL_apply _ _ hp,
      Bundle.Trivialization.coordChangeL_apply _ _ hp]
  · apply ContinuousLinearMap.ext
    intro x
    simp [Bundle.Trivialization.coordChangeL, hp]

theorem fundamental_coordChange_complex_smooth :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a a2 : S4),
  ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model) ∞
    (fun p => ((S4LocalTwistedCharts.fundamentalChart E a).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E a2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)) ((S4LocalTwistedCharts.fundamentalChart E a).baseSet ∩ (S4LocalTwistedCharts.fundamentalChart E a2).baseSet) :=
by
  intro E a a2
  have h : ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) ∞
      (fun p => ((S4LocalTwistedCharts.fundamentalChart E a).coordChangeL ℝ (S4LocalTwistedCharts.fundamentalChart E a2) p : ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model))
      ((S4LocalTwistedCharts.fundamentalChart E a).baseSet ∩ (S4LocalTwistedCharts.fundamentalChart E a2).baseSet) :=
    contMDiffOn_coordChangeL (𝕜 := ℝ) (n := ∞) (S4LocalTwistedCharts.fundamentalChart E a) (S4LocalTwistedCharts.fundamentalChart E a2)
  have hc := columnRecovery.contMDiff.comp_contMDiffOn h
  apply hc.congr
  intro p hp
  symm
  change columnRecovery ((S4LocalTwistedCharts.fundamentalChart E a).coordChangeL ℝ (S4LocalTwistedCharts.fundamentalChart E a2) p : _ →L[ℝ] _) = _
  rw [← fundamental_coordChange_restrictScalars E a a2 p]
  exact columnRecovery_restrictScalars _

#eval (show IO Unit from do
  let h ← IO.getStderr
  h.putStrLn "B130 FACTOR_SMOOTH NOT_PASS"
  h.flush)

set_option maxSynthPendingDepth 4 in
theorem plus_tensorTransition_complex_smooth :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 : S4),
  ContMDiffOn (𝓡 4) 𝓘(ℝ, (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel)) ∞
    (fun p => TensorProduct.mapL
      ((S4LocalTwistedCharts.plusChart a).coordChangeL ℂ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℂ] H2)
      ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)) (S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.plusBase E a2 b2) :=
by
  intro E a b a2 b2
  apply mapL_contMDiffOn
  · apply (plus_coordChange_complex_smooth a a2).mono
    intro p hp
    exact ⟨hp.1.1, hp.2.1⟩
  · apply (fundamental_coordChange_complex_smooth E b b2).mono
    intro p hp
    exact ⟨hp.1.2, hp.2.2⟩

set_option maxSynthPendingDepth 4 in
theorem plus_tensorTransition_real_smooth :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 : S4),
  ContMDiffOn (𝓡 4) 𝓘(ℝ, S4LocalTwistedCharts.TensorModel →L[ℝ] S4LocalTwistedCharts.TensorModel) ∞
    (fun p => (TensorProduct.mapL
      ((S4LocalTwistedCharts.plusChart a).coordChangeL ℂ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℂ] H2)
      ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)).restrictScalars ℝ) (S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.plusBase E a2 b2) :=
by
  intro E a b a2 b2
  have hs := (ContinuousLinearMap.restrictScalarsIsometry ℂ S4LocalTwistedCharts.TensorModel
      S4LocalTwistedCharts.TensorModel ℝ ℝ).toContinuousLinearMap.contMDiff.comp_contMDiffOn
        (plus_tensorTransition_complex_smooth E a b a2 b2)
  convert hs using 1
  funext p
  rfl

set_option maxSynthPendingDepth 4 in
theorem plus_actualOverlap_smooth_receiver :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 : S4),
  (ContMDiffOn (𝓡 4) 𝓘(ℝ, (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel)) ∞ (fun p => TensorProduct.mapL
      ((S4LocalTwistedCharts.plusChart a).coordChangeL ℂ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℂ] H2)
      ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)) (S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.plusBase E a2 b2)) ∧
  (∀ (p : S4) (hp : p ∈ S4LocalTwistedCharts.plusBase E a b) (hp2 : p ∈ S4LocalTwistedCharts.plusBase E a2 b2),
    ((S4LocalTwistedCharts.plusEquiv E a b p hp).symm.trans (S4LocalTwistedCharts.plusEquiv E a2 b2 p hp2)).toContinuousLinearMap =
      TensorProduct.mapL
        ((S4LocalTwistedCharts.plusChart a).coordChangeL ℂ (S4LocalTwistedCharts.plusChart a2) p : H2 →L[ℂ] H2)
        ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)) :=
by
  intro E a b a2 b2
  exact ⟨plus_tensorTransition_complex_smooth E a b a2 b2,
    S4LocalTwistedCharts.plus_overlap_whole E a b a2 b2⟩

set_option maxSynthPendingDepth 4 in
theorem minus_tensorTransition_complex_smooth :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 : S4),
  ContMDiffOn (𝓡 4) 𝓘(ℝ, (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel)) ∞
    (fun p => TensorProduct.mapL
      ((S4LocalTwistedCharts.minusChart a).coordChangeL ℂ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℂ] H2)
      ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)) (S4LocalTwistedCharts.minusBase E a b ∩ S4LocalTwistedCharts.minusBase E a2 b2) :=
by
  intro E a b a2 b2
  apply mapL_contMDiffOn
  · apply (minus_coordChange_complex_smooth a a2).mono
    intro p hp
    exact ⟨hp.1.1, hp.2.1⟩
  · apply (fundamental_coordChange_complex_smooth E b b2).mono
    intro p hp
    exact ⟨hp.1.2, hp.2.2⟩

set_option maxSynthPendingDepth 4 in
theorem minus_tensorTransition_real_smooth :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 : S4),
  ContMDiffOn (𝓡 4) 𝓘(ℝ, S4LocalTwistedCharts.TensorModel →L[ℝ] S4LocalTwistedCharts.TensorModel) ∞
    (fun p => (TensorProduct.mapL
      ((S4LocalTwistedCharts.minusChart a).coordChangeL ℂ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℂ] H2)
      ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)).restrictScalars ℝ) (S4LocalTwistedCharts.minusBase E a b ∩ S4LocalTwistedCharts.minusBase E a2 b2) :=
by
  intro E a b a2 b2
  have hs := (ContinuousLinearMap.restrictScalarsIsometry ℂ S4LocalTwistedCharts.TensorModel
      S4LocalTwistedCharts.TensorModel ℝ ℝ).toContinuousLinearMap.contMDiff.comp_contMDiffOn
        (minus_tensorTransition_complex_smooth E a b a2 b2)
  convert hs using 1
  funext p
  rfl

set_option maxSynthPendingDepth 4 in
theorem minus_actualOverlap_smooth_receiver :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 : S4),
  (ContMDiffOn (𝓡 4) 𝓘(ℝ, (S4LocalTwistedCharts.TensorModel →L[ℂ] S4LocalTwistedCharts.TensorModel)) ∞ (fun p => TensorProduct.mapL
      ((S4LocalTwistedCharts.minusChart a).coordChangeL ℂ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℂ] H2)
      ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)) (S4LocalTwistedCharts.minusBase E a b ∩ S4LocalTwistedCharts.minusBase E a2 b2)) ∧
  (∀ (p : S4) (hp : p ∈ S4LocalTwistedCharts.minusBase E a b) (hp2 : p ∈ S4LocalTwistedCharts.minusBase E a2 b2),
    ((S4LocalTwistedCharts.minusEquiv E a b p hp).symm.trans (S4LocalTwistedCharts.minusEquiv E a2 b2 p hp2)).toContinuousLinearMap =
      TensorProduct.mapL
        ((S4LocalTwistedCharts.minusChart a).coordChangeL ℂ (S4LocalTwistedCharts.minusChart a2) p : H2 →L[ℂ] H2)
        ((S4LocalTwistedCharts.fundamentalChart E b).coordChangeL ℂ (S4LocalTwistedCharts.fundamentalChart E b2) p : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model)) :=
by
  intro E a b a2 b2
  exact ⟨minus_tensorTransition_complex_smooth E a b a2 b2,
    S4LocalTwistedCharts.minus_overlap_whole E a b a2 b2⟩

#eval (show IO Unit from do
  let h ← IO.getStderr
  h.putStrLn "B130 SOURCE_EOF NOT_PASS"
  h.flush)

end KnotHolonomy.ProofExecution20261113.S4TwistedTransitionSmoothness

-- Use the same instance-search depth for appended whole-contract checks.
set_option maxSynthPendingDepth 4
