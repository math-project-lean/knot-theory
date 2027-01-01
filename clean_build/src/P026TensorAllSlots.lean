import P012WholeOriginal
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026TensorAllSlots

universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {r : ℕ}
abbrev Tensor (r : ℕ) (E : Type u) (V : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V

/-- The genuine covariant derivative: one fibre connection term and one
Levi-Civita correction for EACH original covariant tangent slot. -/
def direction
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    (s : E → Tensor r E V) (z : E) : E →L[ℝ] Tensor r E V :=
  fderiv ℝ s z +
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r => E) V V).flip
      (s z)).comp (A z) -
    ((s z).fderivCompContinuousLinearMap (fun _ => ContinuousLinearMap.id ℝ E)).comp
      (ContinuousLinearMap.pi fun _ => Γ z)

/-- The first slot is the derivative direction; the tail contains all original
ordered covariant slots. -/
def derivative
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    (s : E → Tensor r E V) (z : E) : Tensor (r+1) E V :=
  (direction Γ A s z).uncurryLeft

theorem direction_apply
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    (s : E → Tensor r E V) (z w : E) (a : Fin r → E) :
    direction Γ A s z w a =
      fderiv ℝ s z w a + A z w (s z a) -
        ∑ j, s z (Function.update a j (Γ z w (a j))) := by
  simp only [direction, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compContinuousMultilinearMapL_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.fderivCompContinuousLinearMap_apply,
    ContinuousLinearMap.pi_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [Function.update_of_ne h]

theorem derivative_apply
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    (s : E → Tensor r E V) (z : E) (a : Fin (r+1) → E) :
    derivative Γ A s z a =
      fderiv ℝ s z (a 0) (Fin.tail a) + A z (a 0) (s z (Fin.tail a)) -
        ∑ j, s z (Function.update (Fin.tail a) j (Γ z (a 0) (a j.succ))) := by
  exact direction_apply Γ A s z (a 0) (Fin.tail a)

/-- Differentiating true all-slot tensor readback produces ALL Hessian terms.
This is the actual chain rule, not an overlap axiom. -/
theorem readback_first_jet
    (f : E → E) (T : E → V →L[ℝ] W)
    (s : E → Tensor r E V) (t : E → Tensor r E W)
    (z w : E) (a : Fin r → E)
    (hf : DifferentiableAt ℝ f z) (hdf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (hT : DifferentiableAt ℝ T z) (hs : DifferentiableAt ℝ s z)
    (ht : DifferentiableAt ℝ t (f z))
    (hread : ∀ᶠ y in 𝓝 z, ∀ b : Fin r → E,
      t (f y) (fun j => fderiv ℝ f y (b j)) = T y (s y b)) :
    fderiv ℝ t (f z) (fderiv ℝ f z w) (fun j => fderiv ℝ f z (a j)) +
      ∑ j, t (f z) (Function.update (fun k => fderiv ℝ f z (a k)) j
        (fderiv ℝ (fderiv ℝ f) z w (a j))) =
      fderiv ℝ T z w (s z a) + T z (fderiv ℝ s z w a) := by
  have hleft := (ht.hasFDerivAt.comp z hf.hasFDerivAt).continuousMultilinearMap_apply
    (fun j => hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (a j) z))
  have hright := hT.hasFDerivAt.clm_apply (hs.hasFDerivAt.continuousMultilinear_apply_const a)
  have heq : (fun y => t (f y) (fun j => fderiv ℝ f y (a j))) =ᶠ[𝓝 z]
      fun y => T y (s y a) := hread.mono fun y hy => hy a
  have h := congrArg (fun L : E →L[ℝ] W => L w)
    (hleft.fderiv.symm.trans (heq.fderiv_eq.trans hright.fderiv))
  simpa [add_comm] using h

/-- Naturality of the actual ordered covariant tensor derivative, for every
rank r (therefore r=0,1,2) and every tangent slot. -/
theorem direction_natural
    (Γ Δ : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] V →L[ℝ] V) (B : E → E →L[ℝ] W →L[ℝ] W)
    (f : E → E) (T : E → V →L[ℝ] W)
    (s : E → Tensor r E V) (t : E → Tensor r E W)
    (z w : E) (a : Fin r → E)
    (hf : DifferentiableAt ℝ f z) (hdf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (hT : DifferentiableAt ℝ T z) (hs : DifferentiableAt ℝ s z)
    (ht : DifferentiableAt ℝ t (f z))
    (hread : ∀ᶠ y in 𝓝 z, ∀ b : Fin r → E,
      t (f y) (fun j => fderiv ℝ f y (b j)) = T y (s y b))
    (hA : ∀ v, T z (A z w v) = fderiv ℝ T z w v + B (f z) (fderiv ℝ f z w) (T z v))
    (hΓ : ∀ v, fderiv ℝ f z (Γ z w v) = fderiv ℝ (fderiv ℝ f) z w v +
      Δ (f z) (fderiv ℝ f z w) (fderiv ℝ f z v)) :
    direction Δ B t (f z) (fderiv ℝ f z w) (fun j => fderiv ℝ f z (a j)) =
      T z (direction Γ A s z w a) := by
  have hr := hread.self_of_nhds
  have hj := readback_first_jet f T s t z w a hf hdf hT hs ht hread
  have hslot (j : Fin r) :
      T z (s z (Function.update a j (Γ z w (a j)))) =
        t (f z) (Function.update (fun k => fderiv ℝ f z (a k)) j
          (fderiv ℝ (fderiv ℝ f) z w (a j))) +
        t (f z) (Function.update (fun k => fderiv ℝ f z (a k)) j
          (Δ (f z) (fderiv ℝ f z w) (fderiv ℝ f z (a j)))) := by
    rw [← hr]
    have hupdate : (fun k => fderiv ℝ f z (Function.update a j (Γ z w (a j)) k)) =
        Function.update (fun k => fderiv ℝ f z (a k)) j (fderiv ℝ f z (Γ z w (a j))) := by
      funext k
      by_cases hk : k = j
      · subst k; simp
      · simp [Function.update_of_ne hk]
    rw [hupdate, hΓ, ContinuousMultilinearMap.map_update_add]
  rw [direction_apply, direction_apply, map_sub, map_add, map_sum]
  simp_rw [hslot]
  rw [Finset.sum_add_distrib, hr, hA]
  rw [eq_sub_of_add_eq hj]
  abel

#print axioms direction_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026TensorAllSlots
end
