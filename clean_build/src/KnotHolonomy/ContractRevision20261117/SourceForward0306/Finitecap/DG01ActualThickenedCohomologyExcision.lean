import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualThickenedHomologyExcision
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RationalCohomologyTransport

/-! The actual cohomology isomorphism on the enlarged collar support. It is
not yet the comparison for the unthickened support or the DG01 extension. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem thickenedCohomologyExcision_isIso (U : Set (CapFilledCarrier x d n))
    (ho : IsOpen U) (hB : actualBoundary x d n hn ⊆ U) (k : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (actualThickenedExcisionMap x d n hn U) k) :=
  relativeCohomologyMap_isIso_of_rationalHomology
    (actualThickenedExcisionMap x d n hn U)
    (thickenedHomologyExcision_isIso x d n hn U ho hB) k

theorem actualThickenedCohomologyExcision :
    let B := actualBoundary x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    ∃ H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ U, (∀ z, (H z).val = γ z.val) ∧
    (∀ p : B, γ (p.val,0) = p.val) ∧ IsOpen U ∧ B ⊆ U ∧
    ∀ j : ℕ, IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values)
      (actualThickenedExcisionMap x d n hn U) j) := by
  obtain ⟨ε,hε,γ,H,hH,h0,ho,hB,hiso⟩ := actualThickenedHomologyExcision x d n hn
  exact ⟨ε,hε,γ,H,hH,h0,ho,hB,
    relativeCohomologyMap_isIso_of_rationalHomology
      (actualThickenedExcisionMap x d n hn _) hiso⟩

#print axioms actualThickenedCohomologyExcision
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
