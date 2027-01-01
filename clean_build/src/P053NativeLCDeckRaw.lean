import P053NativeLCIsometry

/-! Levi-Civita deck naturality follows from the original metric and the
smooth metric deck action in NativeAtlasData. No full oriented atlas-laws
record and no orientation readback is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053NativeLCIsometry
open P026LC
universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (g : NativeMetricData A)

theorem nativeLC_deck_raw (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (v w : A.Model) :
    fderiv ℝ (A.deck i k) z (nativeLC A g i z v w) =
      fderiv ℝ (fderiv ℝ (A.deck i k)) z v w +
        nativeLC A g i (A.deck i k z)
          (fderiv ℝ (A.deck i k) z v) (fderiv ℝ (A.deck i k) z w) := by
  have hd (x : A.Model) (hx : x ∈ A.domain i) :
      fderiv ℝ (A.deck i k) x = (A.deckDerivative i k x).toContinuousLinearMap :=
    ((A.deckDerivative_eq i k x hx).trans
      (fderivWithin_of_isOpen (A.domain_open i) hx)).symm
  have hmetric : ∀ x ∈ A.domain i, ∀ a b,
      g.tensor i (A.deck i k x) (fderiv ℝ (A.deck i k) x a)
        (fderiv ℝ (A.deck i k) x b) = g.tensor i x a b := by
    intro x hx a b
    rw [hd x hx]
    exact g.deck_covariant i k x hx a b
  exact nativeLC_isometry A g i i (A.domain i) (A.domain_open i) Subset.rfl
    (A.deck i k) (A.deck_smooth i k) (A.deck_mem i k) hmetric z hz v w

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053NativeLCIsometry
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053NativeLCIsometry.nativeLC_deck_raw
