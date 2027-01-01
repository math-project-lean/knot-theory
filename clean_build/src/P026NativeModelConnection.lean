import P026NativeModelBundle
import P026AtlasDerivatives

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Set Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
universe u
variable {X : Type u} [TopologicalSpace X]
  (A : NativeAtlasData X) (L : NativeAtlasLaws A)
  (rho : (i : A.Chart) → ZMod (A.order i) → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
  (M : NativeModelBundle A L rho)
  (C : A.Chart → A.Model → A.Model →L[ℝ] AdjointModel →L[ℝ] AdjointModel)

/-- Internal law for the already fixed coefficient family. Its final value
is proved from the actual original cap/retained/ordinary pieces. -/
def NativeModelBundle.CoefficientLaw : Prop :=
  ∀ a z, z ∈ A.arrowDomain a → ∀ v T,
    C (A.targetChart a) (A.arrow a z) (A.derivative a z v) (M.transition a z T) =
      M.transition a z (C (A.sourceChart a) z v T) -
        fderiv ℝ (fun y => (M.transition a y).toContinuousLinearEquiv.toContinuousLinearMap) z v T

namespace NativeModelBundle
variable {A L rho}

theorem deck_transition_derivative (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) :
    fderiv ℝ (fun y => (M.transition (L.deckArrow i k) y).toContinuousLinearEquiv.toContinuousLinearMap) z = 0 := by
  have he : (fun y => (M.transition (L.deckArrow i k) y).toContinuousLinearEquiv.toContinuousLinearMap)
      =ᶠ[𝓝 z] (fun _ => (rho i k).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
    rw [M.deck i k y hy]
  simpa only [fderiv_const_apply] using he.fderiv_eq

theorem coefficient_deck (hC : CoefficientLaw A L rho M C)
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (v : A.Model) (T : AdjointModel) :
    C i (A.deck i k z) (A.deckDerivative i k z v) (rho i k T) = rho i k (C i z v T) := by
  have hd : z ∈ A.arrowDomain (L.deckArrow i k) := by rwa [L.deckArrow_domain]
  have h := hC (L.deckArrow i k) z hd v T
  rw [L.deckArrow_source, L.deckArrow_target, L.deckArrow_apply i k z hz,
    GG29Construction.derivative_deckArrow A L i k z hz,
    M.deck i k z hz, M.deck_transition_derivative i k z hz] at h
  simpa only [zero_apply, sub_zero] using h

end NativeModelBundle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
