import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualThickenedCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RelativeCochainRestriction

/-! Actual one-sided thickened excision in homology. This comparison concerns
the enlarged support and does not assume a change-of-support equivalence. -/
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

abbrev actualThickenedExcisionMap (U : Set (CapFilledCarrier x d n)) :=
  TopPair.excisionMap (X := doubleTop x d n hn)
    (range (GC01.inclusion (actualBoundary x d n hn) true))
    (enlargedNegative (actualBoundary x d n hn) U)

theorem thickenedHomologyExcision_isIso (U : Set (CapFilledCarrier x d n))
    (ho : IsOpen U) (hB : actualBoundary x d n hn ⊆ U) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (actualThickenedExcisionMap x d n hn U) coeff k) := by
  let B := actualBoundary x d n hn
  obtain ⟨hV, _, hcover⟩ := enlargedNegative_laws B U (actualBoundary_closed x d n hn) ho hB
  exact TopPair.isIso_singularHomologyMap_excisionMap coeff (X := doubleTop x d n hn)
    (range (GC01.inclusion B true)) (enlargedNegative B U) (by rw [hV.interior_eq, hcover]) k

theorem actualThickenedHomologyExcision :
    let B := actualBoundary x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    ∃ H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ U, (∀ z, (H z).val = γ z.val) ∧
    (∀ p : B, γ (p.val,0) = p.val) ∧ IsOpen U ∧ B ⊆ U ∧
    ∀ k : ℕ, IsIso (TopPair.singularHomologyMap
      (actualThickenedExcisionMap x d n hn U) coeff k) := by
  obtain ⟨ε,hε,γ,H,hH,h0,ho,hB,_⟩ := actualThickenedCover x d n hn
  exact ⟨ε,hε,γ,H,hH,h0,ho,hB,thickenedHomologyExcision_isIso x d n hn _ ho hB⟩

#print axioms actualThickenedHomologyExcision
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
