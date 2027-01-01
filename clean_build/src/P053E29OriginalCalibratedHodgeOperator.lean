import P037CalibratedHodge
import KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
import P037NativeHodgeReadout
/-! Continuous-linear packaging of the exact calibrated Hodge, with its
smooth coefficients proved on every full native chart. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039CalibratedHodge
open P037Hodge P026Hodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
universe u v w
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (b : Module.Basis (Fin 4) ℝ X)
  (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem metricGram_read (g : X →L[ℝ] X →L[ℝ] ℝ) (i j : Fin 4) :
    metricGram b g i j = g (b i) (b j) := by
  simp only [metricGram,LinearMap.BilinForm.toMatrix_apply,
    ContinuousLinearMap.toBilinForm_apply]

theorem metricGram_positive (g : X →L[ℝ] X →L[ℝ] ℝ)
    (hsym : ∀ u v, g u v = g v u)
    (hpos : ∀ u : X, u ≠ 0 → 0 < g u u) :
    0 < (metricGram b g).det := by
  have he : metricGram b g =
      KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram b g := by
    ext i j
    rw [metricGram_read]
    rfl
  rw [he]
  exact KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram_det_pos
    b g hsym hpos

def wedgeInsert (k : Fin 6) : W →L[ℝ] (X [⋀^Fin 2]→L[ℝ] W) :=
  ({toFun := fun w => (basisPair b k).smulRight w
    map_add' := by intro x y; ext v; simp
    map_smul' := by intro c x; ext v; simp [smul_smul,mul_comm]} :
      W →ₗ[ℝ] (X [⋀^Fin 2]→L[ℝ] W)).mkContinuous ‖basisPair b k‖ (by
        intro w
        apply ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        intro v
        change ‖(basisPair b k v) • w‖ ≤ _
        rw [norm_smul]
        calc
          ‖basisPair b k v‖ * ‖w‖ ≤ (‖basisPair b k‖ * ∏ j, ‖v j‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right ((basisPair b k).le_opNorm v) (norm_nonneg w)
          _ = (‖basisPair b k‖ * ‖w‖) * ∏ j, ‖v j‖ := by ring)

def frameSlot (k : Fin 6) : (X [⋀^Fin 2]→L[ℝ] W) →L[ℝ] W :=
  ({toFun := fun T => actualTwoFormFrameCoefficient T b k
    map_add' := by intros; rfl
    map_smul' := by intros; rfl} : (X [⋀^Fin 2]→L[ℝ] W) →ₗ[ℝ] W).mkContinuous
    (∏ j : Fin 2, ‖(![b (pairFirst k),b (pairSecond k)]) j‖) (by
      intro T
      rw [mul_comm]
      exact T.le_opNorm _)

theorem wedgeInsert_apply (k : Fin 6) (v : W) :
    wedgeInsert b W k v = (basisPair b k).smulRight v := rfl

theorem frameSlot_apply (k : Fin 6) (T : X [⋀^Fin 2]→L[ℝ] W) :
    frameSlot b W k T = actualTwoFormFrameCoefficient T b k := rfl

def matrixOperator (a : Fin 6 → Fin 6 → ℝ) :
    (X [⋀^Fin 2]→L[ℝ] W) →L[ℝ] (X [⋀^Fin 2]→L[ℝ] W) :=
  ∑ k, ∑ l, a k l • (wedgeInsert b W k).comp (frameSlot b W l)

theorem matrixOperator_read (a : Fin 6 → Fin 6 → ℝ)
    (T : X [⋀^Fin 2]→L[ℝ] W) (j : Fin 6) :
    actualTwoFormFrameCoefficient (matrixOperator b W a T) b j =
      ∑ l, a j l • actualTwoFormFrameCoefficient T b l := by
  simp only [matrixOperator,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,wedgeInsert_apply,frameSlot_apply,
    actualTwoFormFrameCoefficient,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smulRight_apply]
  simp only [basisPair_frame]
  simp

def hodgeMatrix (G : Matrix (Fin 4) (Fin 4) ℝ) (k l : Fin 6) : ℝ :=
  calibratedCoefficients G 1 (Pi.single l 1) k

theorem hodgeMatrix_action (G : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 6 → W) (k : Fin 6) :
    (∑ l, hodgeMatrix G k l • c l) = calibratedCoefficients G 1 c k := by
  classical
  simp only [hodgeMatrix,calibratedCoefficients,one_mul,actualTwoFormCoefficientHodge]
  simp [actualTwoFormCoefficientPullback,Finset.smul_sum,smul_smul,Pi.single_apply]

def starOperator (g : X →L[ℝ] X →L[ℝ] ℝ) :
    (X [⋀^Fin 2]→L[ℝ] W) →L[ℝ] (X [⋀^Fin 2]→L[ℝ] W) :=
  matrixOperator b W (hodgeMatrix (metricGram b g))

theorem starOperator_actual (g : X →L[ℝ] X →L[ℝ] ℝ)
    (T : X [⋀^Fin 2]→L[ℝ] W) :
    starOperator b W g T = calibratedHodge b g 1 T := by
  apply actualTwoFormFrameCoefficient_injective b
  funext k
  rw [starOperator,matrixOperator_read,hodgeMatrix_action,calibratedHodge_coefficients]

variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem matrixOperator_smooth (a : Y → Fin 6 → Fin 6 → ℝ)
    (U : Set Y) (ha : ∀ k l, ContDiffOn ℝ ∞ (fun z => a z k l) U) :
    ContDiffOn ℝ ∞ (fun z => matrixOperator b W (a z)) U := by
  unfold matrixOperator
  apply ContDiffOn.sum
  intro k hk
  apply ContDiffOn.sum
  intro l hl
  letI : NormedSpace ℝ ((X [⋀^Fin 2]→L[ℝ] W) →L[ℝ]
      (X [⋀^Fin 2]→L[ℝ] W)) := ContinuousLinearMap.toNormedSpace
  letI : IsBoundedSMul ℝ ((X [⋀^Fin 2]→L[ℝ] W) →L[ℝ]
      (X [⋀^Fin 2]→L[ℝ] W)) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
        (E := (X [⋀^Fin 2]→L[ℝ] W) →L[ℝ] (X [⋀^Fin 2]→L[ℝ] W))
  exact (ha k l).smul contDiffOn_const

theorem gramEntry_smooth (g : Y → X →L[ℝ] X →L[ℝ] ℝ) (U : Set Y)
    (hg : ContDiffOn ℝ ∞ g U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => metricGram b (g z) i j) U := by
  simp only [metricGram_read]
  exact (hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem gramDet_smooth (g : Y → X →L[ℝ] X →L[ℝ] ℝ) (U : Set Y)
    (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => (metricGram b (g z)).det) U := by
  simp only [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ hσ
  apply ContDiffOn.const_smul
  apply contDiffOn_prod
  intro i hi
  exact gramEntry_smooth b g U hg _ _

theorem gramAdjugate_smooth (g : Y → X →L[ℝ] X →L[ℝ] ℝ) (U : Set Y)
    (hg : ContDiffOn ℝ ∞ g U) (a b' : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => (metricGram b (g z)).adjugate a b') U := by
  simp only [Matrix.adjugate_apply,Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ hσ
  apply ContDiffOn.const_smul
  apply contDiffOn_prod
  intro i hi
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact gramEntry_smooth b g U hg _ _

theorem gramInverse_smooth (g : Y → X →L[ℝ] X →L[ℝ] ℝ) (U : Set Y)
    (hg : ContDiffOn ℝ ∞ g U) (hdet : ∀ z∈U, 0 < (metricGram b (g z)).det)
    (a b' : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => (metricGram b (g z))⁻¹ a b') U := by
  have h := ((gramDet_smooth b g U hg).inv (fun z hz => (hdet z hz).ne')).mul
    (gramAdjugate_smooth b g U hg a b')
  apply h.congr
  intro z hz
  have hu : IsUnit (metricGram b (g z)).det := isUnit_iff_ne_zero.mpr (hdet z hz).ne'
  rw [Matrix.nonsing_inv_apply _ hu]
  simp only [Matrix.smul_apply,smul_eq_mul,Units.val_inv_eq_inv_val,hu.unit_spec]
  rfl

theorem hodgeMatrix_smooth (g : Y → X →L[ℝ] X →L[ℝ] ℝ) (U : Set Y)
    (hg : ContDiffOn ℝ ∞ g U) (hdet : ∀ z∈U, 0 < (metricGram b (g z)).det)
    (k l : Fin 6) :
    ContDiffOn ℝ ∞ (fun z => hodgeMatrix (metricGram b (g z)) k l) U := by
  unfold hodgeMatrix calibratedCoefficients actualTwoFormCoefficientHodge
  simp only [one_mul,smul_eq_mul]
  apply ((gramDet_smooth b g U hg).sqrt (fun z hz => (hdet z hz).ne')).mul
  unfold actualTwoFormCoefficientPullback
  apply ContDiffOn.sum
  intro j hj
  refine ContDiffOn.mul ?_ contDiffOn_const
  exact ((gramInverse_smooth b g U hg hdet _ _).mul
    (gramInverse_smooth b g U hg hdet _ _)).sub
      ((gramInverse_smooth b g U hg hdet _ _).mul
        (gramInverse_smooth b g U hg hdet _ _))

theorem starOperator_smooth (g : Y → X →L[ℝ] X →L[ℝ] ℝ) (U : Set Y)
    (hg : ContDiffOn ℝ ∞ g U) (hdet : ∀ z∈U, 0 < (metricGram b (g z)).det) :
    ContDiffOn ℝ ∞ (fun z => starOperator b W (g z)) U :=
  matrixOperator_smooth b W _ U (hodgeMatrix_smooth b g U hg hdet)

#print axioms starOperator_actual
#print axioms starOperator_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039CalibratedHodge
