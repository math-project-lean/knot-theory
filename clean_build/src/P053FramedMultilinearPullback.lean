import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness and linearity of the same tensor pullback in every slot,
followed by the actual colour frame. This helper changes neither the
metric nor the physical base map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 180000
open Set Function
open scoped Topology ContDiff
namespace P053.FramedMultilinearPullback
universe u v w t
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X : Type t} [NormedAddCommGroup X] [NormedSpace ℝ X]

def value (q : ℕ) (T : X → W →L[ℝ] V) (J : X → E →L[ℝ] E)
    (a : X → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W) :
    X → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V :=
  fun z => (T z).compContinuousMultilinearMap
    ((a z).compContinuousLinearMap (fun _ => J z))

theorem all_slots (q : ℕ) (T : X → W →L[ℝ] V) (J : X → E →L[ℝ] E)
    (a : X → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W)
    (z : X) (v : Fin q → E) : value q T J a z v = T z (a z (fun j => J z (v j))) := rfl

theorem smooth (q : ℕ) (U : Set X) (T : X → W →L[ℝ] V) (J : X → E →L[ℝ] E)
    (a : X → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W)
    (hT : ContDiffOn ℝ ∞ T U) (hJ : ContDiffOn ℝ ∞ J U)
    (ha : ContDiffOn ℝ ∞ a U) : ContDiffOn ℝ ∞ (value q T J a) U := by
  have hslots := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin q => E) (fun _ : Fin q => E) W).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr (fun _ => hJ))
  have hp := hslots.clm_apply ha
  let Q := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin q => E) W V
  exact (Q.contDiff.comp_contDiffOn hT).clm_apply hp

def linear (q : ℕ) (T : X → W →L[ℝ] V) (J : X → E →L[ℝ] E) :
    (X → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W) →ₗ[ℝ]
      (X → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V) where
  toFun := value q T J
  map_add' a b := by
    funext z
    apply ContinuousMultilinearMap.ext
    intro v
    exact (T z).map_add _ _
  map_smul' r a := by
    funext z
    apply ContinuousMultilinearMap.ext
    intro v
    exact (T z).map_smul r _

#print axioms all_slots
#print axioms smooth
#print axioms linear
end P053.FramedMultilinearPullback
