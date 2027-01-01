import P023SelectedIntegration
import P023SelectedResults

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedIntegration
open DR01 GC01 SC20Actual SC22 P013Actual P023PairTransport P023Selected
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The square for the actual inverse maps follows from the original forward square. -/
theorem inverse_square {C : Type*} [Category C] {A B D E : C}
    (e : A ≅ B) (f : D ≅ E) (u : A ⟶ D) (v : B ⟶ E)
    (h : u ≫ f.hom = e.hom ≫ v) : e.inv ≫ u = v ≫ f.inv := by
  apply (cancel_mono f.hom).mp
  simp only [Category.assoc,h,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J K : Set (range (inclusion (actualBoundary x d n hn) true)))
    (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))
    (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (hJK : J ⊆ K)

/-- Restriction of selected admissible cochains uses the original P013 map,
not an independently selected carrier map. -/
theorem absolute_natural (k : ℕ)
    (f : DR01.localForms x d n hn (Open x d n hn S a hS J hJa) k) :
    cochainPullback (selectedRestrictionAdmissible x d n hn S a hJK).right k
      (absolute x d n hn S a hS J hJa k f) =
    absolute x d n hn S a hS K hKa k
      (P023Forms.restriction x d n hn (Open x d n hn S a hS J hJa)
        (Open x d n hn S a hS K hKa) (open_antitone x d n hn S a hS J K hJa hKa hJK) k f) := by
  have hp := inverse_square (admissibleOpenSelectedIso x d n hn S a hS K hKa)
    (admissibleOpenSelectedIso x d n hn S a hS J hJa)
    (P023LocalIntegration.originalRestriction x d n hn
      (Open x d n hn S a hS J hJa) (Open x d n hn S a hS K hKa)
      (open_antitone x d n hn S a hS J K hJa hKa hJK))
    (selectedRestrictionAdmissible x d n hn S a hJK)
    (admissible_restriction_naturality x d n hn S a hS J K hJa hKa hJK)
  have hc := P023Results.absolute_chain_square hp
  exact (P023SelectedCochains.cochainIso_naturality
    (admissibleAbsoluteIso x d n hn S a hS K hKa)
    (admissibleAbsoluteIso x d n hn S a hS J hJa)
    (SSet.chainComplexMap (P023LocalIntegration.originalRestriction x d n hn
      (Open x d n hn S a hS J hJa) (Open x d n hn S a hS K hKa)
      (open_antitone x d n hn S a hS J K hJa hKa hJK)).right rationalCoeff)
    (SSet.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK).right rationalCoeff)
    hc k (P023OriginalLocalIntegration.absolute x d n hn (Open x d n hn S a hS J hJa) k f)).symm.trans
      (congrArg (P023SelectedCochains.admissibleAbsolute x d n hn S a hS K hKa k)
        (P023OriginalLocalIntegration.absolute_natural x d n hn
          (Open x d n hn S a hS J hJa) (Open x d n hn S a hS K hKa)
          (open_antitone x d n hn S a hS J K hJa hKa hJK) k f))

/-- The same square on the actual selected relative quotient. -/
theorem relative_natural (k : ℕ)
    (f : DR01.localRelative x d n hn (Open x d n hn S a hS J hJa) k) :
    (SSetPair.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK) rationalCoeff).f k ≫
      relative x d n hn S a hS J hJa k f =
    relative x d n hn S a hS K hKa k
      (P023Forms.relativeRestriction x d n hn (Open x d n hn S a hS J hJa)
        (Open x d n hn S a hS K hKa) (open_antitone x d n hn S a hS J K hJa hKa hJK) k f) := by
  have hp := inverse_square (admissibleOpenSelectedIso x d n hn S a hS K hKa)
    (admissibleOpenSelectedIso x d n hn S a hS J hJa)
    (P023LocalIntegration.originalRestriction x d n hn
      (Open x d n hn S a hS J hJa) (Open x d n hn S a hS K hKa)
      (open_antitone x d n hn S a hS J K hJa hKa hJK))
    (selectedRestrictionAdmissible x d n hn S a hJK)
    (admissible_restriction_naturality x d n hn S a hS J K hJa hKa hJK)
  have hc := P023Results.relative_chain_square hp
  exact (P023SelectedCochains.cochainIso_naturality
    (admissibleRelativeIso x d n hn S a hS K hKa)
    (admissibleRelativeIso x d n hn S a hS J hJa)
    (SSetPair.chainComplexMap (P023LocalIntegration.originalRestriction x d n hn
      (Open x d n hn S a hS J hJa) (Open x d n hn S a hS K hKa)
      (open_antitone x d n hn S a hS J K hJa hKa hJK)) rationalCoeff)
    (SSetPair.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK) rationalCoeff)
    hc k (P023OriginalLocalIntegration.relative x d n hn (Open x d n hn S a hS J hJa) k f)).symm.trans
      (congrArg (P023SelectedCochains.admissibleRelative x d n hn S a hS K hKa k)
        (P023OriginalLocalIntegration.relative_natural x d n hn
          (Open x d n hn S a hS J hJa) (Open x d n hn S a hS K hKa)
          (open_antitone x d n hn S a hS J K hJa hKa hJK) k f))

#print axioms inverse_square
#print axioms absolute_natural
#print axioms relative_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedIntegration
