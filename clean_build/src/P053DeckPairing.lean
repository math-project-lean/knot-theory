import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! Finite pullback averaging in a varying physical bilinear pairing.
The backward transport and the point-dependent pairing are retained.  The
native adapter identifies this expression with the original averageRaw. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 400000
open MeasureTheory Set Function
open scoped BigOperators

namespace P053.DeckPairing
universe u v w
variable {X : Type u} [MeasurableSpace X]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type w} [Fintype G] [Nonempty G]

/-- Same inverse-transport sum as P038NativePacket.averageRaw; no pointwise
orthonormal frame is chosen by this construction. -/
def pullbackAverage (act : G → X → X) (back : G → X → F →L[ℝ] F)
    (f : X → F) (x : X) : F :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, back g x (f (act g x))

/-- Invariance of the physical bilinear form and the true inverse transport
turn the backward-transport pairing into the unchanged shifted pairing. -/
theorem pairing_pullback
    (P : X → F →L[ℝ] F →L[ℝ] ℝ)
    (act : G → X → X) (forward back : G → X → F →L[ℝ] F)
    (u f : X → F) (g : G) (x : X)
    (hu : u (act g x) = forward g x (u x))
    (hinverse : ∀ v, forward g x (back g x v) = v)
    (hphysical : ∀ v w,
      P (act g x) (forward g x v) (forward g x w) = P x v w) :
    P x (u x) (back g x (f (act g x))) =
      P (act g x) (u (act g x)) (f (act g x)) := by
  rw [← hphysical (u x) (back g x (f (act g x))), ← hu,
    hinverse (f (act g x))]

/-- Integration of the original finite pullback sum against an invariant
physical section. The only change of variables is actual measure preservation. -/
theorem integral_pullbackAverage
    (μ : Measure X) (P : X → F →L[ℝ] F →L[ℝ] ℝ)
    (act : G → X → X) (forward back : G → X → F →L[ℝ] F)
    (u f : X → F)
    (hmeasure : ∀ g, MeasurePreserving (act g) μ μ)
    (hu : ∀ g, ∀ᵐ x ∂μ, u (act g x) = forward g x (u x))
    (hinverse : ∀ g, ∀ᵐ x ∂μ, ∀ v, forward g x (back g x v) = v)
    (hphysical : ∀ g, ∀ᵐ x ∂μ, ∀ v w,
      P (act g x) (forward g x v) (forward g x w) = P x v w)
    (hintegrable : Integrable (fun x => P x (u x) (f x)) μ) :
    (∫ x, P x (u x) (pullbackAverage act back f x) ∂μ) =
      ∫ x, P x (u x) (f x) ∂μ := by
  have hpoint (g : G) :
      (fun x => P x (u x) (back g x (f (act g x)))) =ᵐ[μ]
        (fun x => P (act g x) (u (act g x)) (f (act g x))) := by
    filter_upwards [hu g, hinverse g, hphysical g] with x hx hi hp
    exact pairing_pullback P act forward back u f g x hx hi hp
  have hint (g : G) : Integrable
      (fun x => P x (u x) (back g x (f (act g x)))) μ :=
    ((hmeasure g).integrable_comp_of_integrable hintegrable).congr (hpoint g).symm
  have he (g : G) :
      (∫ x, P x (u x) (back g x (f (act g x))) ∂μ) =
        ∫ x, P x (u x) (f x) ∂μ := by
    rw [integral_congr_ae (hpoint g)]
    have hm : AEStronglyMeasurable (fun x => P x (u x) (f x))
        (Measure.map (act g) μ) := by
      rw [(hmeasure g).map_eq]
      exact hintegrable.aestronglyMeasurable
    have hi := integral_map (hmeasure g).measurable.aemeasurable hm
    rw [(hmeasure g).map_eq] at hi
    exact hi.symm
  have hlin : (fun x => P x (u x) (pullbackAverage act back f x)) =
      (fun x => (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, P x (u x) (back g x (f (act g x)))) := by
    funext x
    simp only [pullbackAverage, map_smul, map_sum, smul_eq_mul]
  rw [hlin, integral_const_mul, integral_finset_sum _ (fun g _ => hint g)]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- The original invariant cutoff can be moved to the invariant section;
the output is exactly the same finite average, not a replacement projection. -/
theorem integral_cutoff_pullbackAverage
    (μ : Measure X) (P : X → F →L[ℝ] F →L[ℝ] ℝ)
    (act : G → X → X) (forward back : G → X → F →L[ℝ] F)
    (u f : X → F) (η : X → ℝ)
    (hmeasure : ∀ g, MeasurePreserving (act g) μ μ)
    (hu : ∀ g, ∀ᵐ x ∂μ, u (act g x) = forward g x (u x))
    (hη : ∀ g, ∀ᵐ x ∂μ, η (act g x) = η x)
    (hinverse : ∀ g, ∀ᵐ x ∂μ, ∀ v, forward g x (back g x v) = v)
    (hphysical : ∀ g, ∀ᵐ x ∂μ, ∀ v w,
      P (act g x) (forward g x v) (forward g x w) = P x v w)
    (hintegrable : Integrable (fun x => P x (η x • u x) (f x)) μ) :
    (∫ x, P x (u x) (η x • pullbackAverage act back f x) ∂μ) =
      ∫ x, P x (η x • u x) (f x) ∂μ := by
  have hηu (g : G) : ∀ᵐ x ∂μ,
      η (act g x) • u (act g x) = forward g x (η x • u x) := by
    filter_upwards [hu g, hη g] with x hx hηx
    rw [hηx,hx,map_smul]
  have h := integral_pullbackAverage μ P act forward back (fun x => η x • u x) f
    hmeasure hηu hinverse hphysical hintegrable
  convert h using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [map_smul,
    ContinuousLinearMap.smul_apply,smul_eq_mul])

end P053.DeckPairing
