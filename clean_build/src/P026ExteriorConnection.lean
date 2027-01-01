import P026TensorAllSlots
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter ContinuousAlternatingMap
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ExteriorConnection
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {r : ℕ}

abbrev Form (r : ℕ) (E : Type u) (V : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  E [⋀^Fin r]→L[ℝ] V

def action (A : E → E →L[ℝ] V →L[ℝ] V) (s : E → Form r E V) (z : E) :
    E →L[ℝ] Form r E V :=
  ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V (Fin r)).flip
    (s z)).comp (A z)

/-- Genuine covariant EXTERIOR derivative on alternating forms. This remains
separate from the ordered Levi-Civita tensor derivative. -/
def exterior (A : E → E →L[ℝ] V →L[ℝ] V) (s : E → Form r E V) (z : E) :
    Form (r+1) E V :=
  alternatizeUncurryFin (fderiv ℝ s z + action A s z)

theorem action_apply (A : E → E →L[ℝ] V →L[ℝ] V) (s : E → Form r E V)
    (z w : E) (a : Fin r → E) : action A s z w a = A z w (s z a) := rfl

theorem exterior_apply (A : E → E →L[ℝ] V →L[ℝ] V) (s : E → Form r E V)
    (z : E) (a : Fin (r+1) → E) :
    exterior A s z a = ∑ i : Fin (r+1), (-1 : ℤ) ^ (i : ℕ) •
      (fderiv ℝ s z (a i) (i.removeNth a) + A z (a i) (s z (i.removeNth a))) := by
  simp [exterior,alternatizeUncurryFin_apply,action_apply,Finset.sum_add_distrib]

theorem exterior_eq_extDeriv_add (A : E → E →L[ℝ] V →L[ℝ] V)
    (s : E → Form r E V) (z : E) :
    exterior A s z = extDeriv s z + alternatizeUncurryFin (action A s z) := by
  rw [exterior,alternatizeUncurryFin_add,extDeriv]

/-- At every rank the literal zero cap coefficient gives EXACTLY Mathlib's
exterior d, on the original cap form and original fibre. -/
theorem exterior_zero (s : E → Form r E V) :
    exterior (0 : E → E →L[ℝ] V →L[ℝ] V) s = extDeriv s := by
  funext z
  rw [exterior]
  have ha : action (0 : E → E →L[ℝ] V →L[ℝ] V) s z = 0 := by ext w a; simp [action_apply]
  rw [ha,add_zero]
  rfl

def product (T : E → V →L[ℝ] W) (s : E → Form r E V) (z : E) : Form r E W :=
  (T z).compContinuousAlternatingMap (s z)

theorem product_first_jet (T : E → V →L[ℝ] W) (s : E → Form r E V)
    (z w : E) (a : Fin r → E)
    (hT : DifferentiableAt ℝ T z) (hs : DifferentiableAt ℝ s z) :
    fderiv ℝ (product T s) z w a =
      fderiv ℝ T z w (s z a) + T z (fderiv ℝ s z w a) := by
  let K : (V →L[ℝ] W) →L[ℝ] Form r E V →L[ℝ] Form r E W :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W (Fin r)
  have hK : HasFDerivAt (fun y => K (T y)) (K.comp (fderiv ℝ T z)) z :=
    HasFDerivAt.comp (E := E) (F := V →L[ℝ] W)
      (G := Form r E V →L[ℝ] Form r E W) z
      (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
        (E := V →L[ℝ] W) (F := Form r E V →L[ℝ] Form r E W) (x := T z) K) hT.hasFDerivAt
  have h := hK.clm_apply hs.hasFDerivAt
  have hh := congrArg (fun L : E →L[ℝ] Form r E W => L w a) h.fderiv
  simpa +unfoldPartialApp [product,K,add_comm] using hh

/-- Exterior covariance includes the full nonconstant fibre transition and
uses the genuine base pullback theorem, so Hessian cancellation is proved. -/
theorem exterior_natural
    (A : E → E →L[ℝ] V →L[ℝ] V) (B : E → E →L[ℝ] W →L[ℝ] W)
    (f : E → E) (T : E → V →L[ℝ] W)
    (s : E → Form r E V) (t : E → Form r E W)
    (z : E) (a : Fin (r+1) → E)
    (hf : ContDiffAt ℝ ∞ f z)
    (hT : DifferentiableAt ℝ T z) (hs : DifferentiableAt ℝ s z)
    (ht : DifferentiableAt ℝ t (f z))
    (hread : ∀ᶠ y in 𝓝 z, ∀ b : Fin r → E,
      t (f y) (fun j => fderiv ℝ f y (b j)) = T y (s y b))
    (hA : ∀ w v, T z (A z w v) = fderiv ℝ T z w v + B (f z) (fderiv ℝ f z w) (T z v)) :
    exterior B t (f z) (fun j => fderiv ℝ f z (a j)) = T z (exterior A s z a) := by
  have hr := hread.self_of_nhds
  have heq : (fun y => (t (f y)).compContinuousLinearMap (fderiv ℝ f y)) =ᶠ[𝓝 z]
      product T s := by
    filter_upwards [hread] with y hy
    ext b
    exact hy b
  have hp := heq.extDeriv_eq
  rw [extDeriv_pullback ht hf (by simp)] at hp
  have hd := congrArg (fun L : Form (r+1) E W => L a) hp
  change extDeriv t (f z) (fun j => fderiv ℝ f z (a j)) =
    extDeriv (product T s) z a at hd
  conv_rhs at hd => rw [extDeriv,alternatizeUncurryFin_apply]
  simp_rw [product_first_jet T s z _ _ hT hs] at hd
  rw [exterior_eq_extDeriv_add,ContinuousAlternatingMap.add_apply,hd,
    alternatizeUncurryFin_apply,exterior_apply,_root_.map_sum]
  simp_rw [action_apply,map_zsmul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hr' : t (f z) (i.removeNth (fun j => fderiv ℝ f z (a j))) =
      T z (s z (i.removeNth a)) := by
    exact hr (i.removeNth a)
  rw [hr',← smul_add,map_add,hA]
  congr 1
  abel

#print axioms exterior_zero
#print axioms exterior_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ExteriorConnection
end
