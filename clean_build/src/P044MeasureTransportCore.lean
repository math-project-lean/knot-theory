import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Comap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory

namespace P044MeasureTransportCore
universe uR uA uX
variable {R : Type uR} {A : Type uA} {X : Type uX}
  [MeasurableSpace R] [MeasurableSpace A] [MeasurableSpace X]
  (a : R → A) (i : R → X) (ea : MeasurableEmbedding a) (ei : MeasurableEmbedding i)
  (muA : Measure A) (muX : Measure X)

def pushScalar (f : A → ℝ) : X → ℝ := Function.extend i (f ∘ a) (fun _ => 0)

include ei in
theorem pushScalar_on (f : A → ℝ) (r : R) : pushScalar a i f (i r) = f (a r) :=
  ei.injective.extend_apply (f ∘ a) (fun _ => 0) r

theorem pushScalar_off (f : A → ℝ) (x : X) (hx : x ∉ range i) :
    pushScalar a i f x = 0 := Function.extend_apply' _ _ x hx

include ea ei in
theorem pushScalar_integrable
    (hmu : muX.restrict (range i) = Measure.map i (Measure.comap a muA))
    (f : A → ℝ) (hf : Integrable f muA) : Integrable (pushScalar a i f) muX := by
  have hm := ea.map_comap muA
  have ha : Integrable (f ∘ a) (Measure.comap a muA) := by
    apply ea.integrable_map_iff.mp
    rw [hm]
    exact hf.restrict
  have he : pushScalar a i f ∘ i = f ∘ a :=
    funext (pushScalar_on a i ei f)
  have hret : IntegrableOn (pushScalar a i f) (range i) muX := by
    change Integrable _ (muX.restrict _)
    rw [hmu]
    apply ei.integrable_map_iff.mpr
    rwa [he]
  exact hret.integrable_of_forall_notMem_eq_zero (pushScalar_off a i f)

include ea ei in
theorem pushScalar_integral
    (hmu : muX.restrict (range i) = Measure.map i (Measure.comap a muA))
    (f : A → ℝ) (hsupp : ∀ q, q ∉ range a → f q = 0) :
    (∫ x, pushScalar a i f x ∂muX) = ∫ q, f q ∂muA := by
  calc
    (∫ x, pushScalar a i f x ∂muX) = ∫ x in range i, pushScalar a i f x ∂muX :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (pushScalar_off a i f)).symm
    _ = ∫ x, pushScalar a i f x ∂Measure.map i (Measure.comap a muA) := by rw [hmu]
    _ = ∫ r, f (a r) ∂Measure.comap a muA := by
      rw [ei.integral_map]
      exact integral_congr_ae (Filter.Eventually.of_forall (pushScalar_on a i ei f))
    _ = ∫ q in range a, f q ∂muA := by
      rw [← ea.map_comap muA,ea.integral_map]
    _ = ∫ q, f q ∂muA := setIntegral_eq_integral_of_forall_compl_eq_zero hsupp

end P044MeasureTransportCore
