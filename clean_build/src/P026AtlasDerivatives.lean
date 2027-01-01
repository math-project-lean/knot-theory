import P026TensorTransport
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG29Construction
universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (L : NativeAtlasLaws A)

theorem arrowDerivative_eq_fderiv (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) :
    (A.derivative a x).toContinuousLinearMap = fderiv ℝ (A.arrow a) x := by
  rw [A.derivative_eq a x hx, fderivWithin_of_isOpen (A.arrowDomain_open a) hx]

theorem deckDerivative_eq_fderiv (i : A.Chart) (k : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    (A.deckDerivative i k x).toContinuousLinearMap = fderiv ℝ (A.deck i k) x := by
  rw [A.deckDerivative_eq i k x hx, fderivWithin_of_isOpen (A.domain_open i) hx]

theorem arrow_differentiableAt (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) : DifferentiableAt ℝ (A.arrow a) x :=
  ((A.arrow_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds hx)).differentiableAt (by simp)

theorem deck_differentiableAt (i : A.Chart) (k : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) : DifferentiableAt ℝ (A.deck i k) x :=
  ((A.deck_smooth i k).contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)

theorem derivative_identity (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    A.derivative (L.identity i) x = ContinuousLinearEquiv.refl ℝ A.Model := by
  have hx' : x ∈ A.arrowDomain (L.identity i) := by rwa [L.identity_domain]
  have he : A.arrow (L.identity i) =ᶠ[𝓝 x] id := by
    filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
    exact L.identity_apply i y hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [← arrowDerivative_eq_fderiv A _ _ hx', fderiv_id] at hd
  apply ContinuousLinearEquiv.ext
  funext v
  exact congrArg (fun f : A.Model →L[ℝ] A.Model => f v) hd

theorem derivative_comp (a b : A.Arrow) (h : A.targetChart a = A.sourceChart b)
    (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (hb : A.arrow a x ∈ A.arrowDomain b) :
    A.derivative (L.compose a b h) x =
      (A.derivative a x).trans (A.derivative b (A.arrow a x)) := by
  have da := arrow_differentiableAt A a x hx
  have db := arrow_differentiableAt A b (A.arrow a x) hb
  have pre : ∀ᶠ y in 𝓝 x, A.arrow a y ∈ A.arrowDomain b :=
    da.continuousAt.preimage_mem_nhds ((A.arrowDomain_open b).mem_nhds hb)
  have he : A.arrow (L.compose a b h) =ᶠ[𝓝 x] A.arrow b ∘ A.arrow a := by
    filter_upwards [(A.arrowDomain_open a).mem_nhds hx, pre] with y hy hyb
    exact L.compose_apply a b h y hy hyb
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x db da, ← arrowDerivative_eq_fderiv A a x hx,
    ← arrowDerivative_eq_fderiv A b (A.arrow a x) hb,
    ← arrowDerivative_eq_fderiv A _ x (L.compose_mem a b h x hx hb)] at hd
  apply ContinuousLinearEquiv.ext
  funext v
  exact congrArg (fun f : A.Model →L[ℝ] A.Model => f v) hd

theorem derivative_inverse (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) :
    A.derivative (L.inverse a) (A.arrow a x) = (A.derivative a x).symm := by
  have da := arrow_differentiableAt A a x hx
  have db := arrow_differentiableAt A (L.inverse a) (A.arrow a x) (L.inverse_mem a x hx)
  have he : (A.arrow (L.inverse a) ∘ A.arrow a) =ᶠ[𝓝 x] id := by
    filter_upwards [(A.arrowDomain_open a).mem_nhds hx] with y hy
    exact L.inverse_apply a y hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x db da, fderiv_id,
    ← arrowDerivative_eq_fderiv A a x hx,
    ← arrowDerivative_eq_fderiv A (L.inverse a) (A.arrow a x) (L.inverse_mem a x hx)] at hd
  apply ContinuousLinearEquiv.ext
  funext v
  have hv := congrArg (fun f : A.Model →L[ℝ] A.Model => f ((A.derivative a x).symm v)) hd
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using hv

theorem derivative_deckArrow (i : A.Chart) (k : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    A.derivative (L.deckArrow i k) x = A.deckDerivative i k x := by
  have hx' : x ∈ A.arrowDomain (L.deckArrow i k) := by rwa [L.deckArrow_domain]
  have he : A.arrow (L.deckArrow i k) =ᶠ[𝓝 x] A.deck i k := by
    filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
    exact L.deckArrow_apply i k y hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [← arrowDerivative_eq_fderiv A _ _ hx', ← deckDerivative_eq_fderiv A i k x hx] at hd
  apply ContinuousLinearEquiv.ext
  funext v
  exact congrArg (fun f : A.Model →L[ℝ] A.Model => f v) hd

theorem deckDerivative_zero (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    A.deckDerivative i 0 x = ContinuousLinearEquiv.refl ℝ A.Model := by
  have he : A.deck i 0 =ᶠ[𝓝 x] id := by
    filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
    exact A.deck_zero i y hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [← deckDerivative_eq_fderiv A i 0 x hx, fderiv_id] at hd
  apply ContinuousLinearEquiv.ext
  funext v
  exact congrArg (fun f : A.Model →L[ℝ] A.Model => f v) hd

theorem deckDerivative_add (i : A.Chart) (g h : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    A.deckDerivative i (g+h) x =
      (A.deckDerivative i h x).trans (A.deckDerivative i g (A.deck i h x)) := by
  have dh := deck_differentiableAt A i h x hx
  have dg := deck_differentiableAt A i g (A.deck i h x) (A.deck_mem i h x hx)
  have he : A.deck i (g+h) =ᶠ[𝓝 x] A.deck i g ∘ A.deck i h := by
    filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
    exact A.deck_add i g h y hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x dg dh, ← deckDerivative_eq_fderiv A i (g+h) x hx,
    ← deckDerivative_eq_fderiv A i h x hx,
    ← deckDerivative_eq_fderiv A i g _ (A.deck_mem i h x hx)] at hd
  apply ContinuousLinearEquiv.ext
  funext v
  exact congrArg (fun f : A.Model →L[ℝ] A.Model => f v) hd

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG29Construction
