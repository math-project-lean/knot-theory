import FourierDiffeoPullback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactMultipliers
namespace P038.NativeDeckPullback
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (i : A.Chart) (k : ZMod (A.order i))

theorem deck_injective : Set.InjOn (A.deck i k) (A.domain i) := by
  intro x hx y hy h
  have he := congrArg (A.deck i (-k)) h
  rw [← A.deck_add i (-k) k x hx,← A.deck_add i (-k) k y hy,
    neg_add_cancel,A.deck_zero i x hx,A.deck_zero i y hy] at he
  exact he

theorem deck_det_ne_zero (x : A.Model) (hx : x ∈ A.domain i) :
    (fderiv ℝ (A.deck i k) x).det ≠ 0 := by
  rw [← GG29Construction.deckDerivative_eq_fderiv A i k x hx]
  exact (A.deckDerivative i k x).toLinearEquiv.isUnit_det'.ne_zero

variable {r t : ℕ} (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (B : A.Model → NativeE r →L[ℝ] NativeE t) (hB : ContDiffOn ℝ ∞ B (A.domain i))
  (hBzero : ∀ x ∉ K, B x = 0)

def complete (m : ℕ) : SchwartzGraphCompletion A.dimension r m →L[ℝ]
    SchwartzGraphCompletion A.dimension t m :=
  DiffeoPullback.complete (A.domain_open i) hK hKU B (A.deck i k) hB (A.deck_smooth i k) hBzero m

theorem core_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzGraphCore A.dimension r m,
    ‖DiffeoPullback.core (A.domain_open i) hK hKU B (A.deck i k) hB (A.deck_smooth i k) hBzero m f‖ ≤
      C * ‖(f : SchwartzGraphCompletion A.dimension r m)‖ :=
  DiffeoPullback.core_bound (A.domain_open i) hK hKU B (A.deck i k) hB (A.deck_smooth i k) hBzero
    ((deck_injective A i k).mono hKU) (deck_det_ne_zero A i k) m

theorem complete_core (m : ℕ) (f : SchwartzGraphCore A.dimension r m) :
    complete A i k K hK hKU B hB hBzero m (f : SchwartzGraphCompletion A.dimension r m) =
      DiffeoPullback.core (A.domain_open i) hK hKU B (A.deck i k) hB (A.deck_smooth i k) hBzero m f :=
  DiffeoPullback.complete_core (A.domain_open i) hK hKU B (A.deck i k) hB (A.deck_smooth i k) hBzero
    ((deck_injective A i k).mono hKU) (deck_det_ne_zero A i k) m f
end P038.NativeDeckPullback
