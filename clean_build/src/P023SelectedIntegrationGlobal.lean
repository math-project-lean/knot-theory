import P023SelectedIntegrationNaturality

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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J : Set (range (inclusion (actualBoundary x d n hn) true)))
    (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))

theorem admissible_inverse_intoCap :
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv ≫
      P023LocalIntegration.originalIntoCap x d n hn (Open x d n hn S a hS J hJa) =
      selectedIntoCapAdmissible x d n hn S a J := by
  rw [← admissible_intoCap x d n hn S a hS J hJa]
  exact Iso.inv_hom_id_assoc _ _

/-- The selected local integral restricts the adopted actual SC22 map along
the literal original selected-to-filled admissible map. -/
theorem absolute_global (k : ℕ) (f : SC01.OmegaF x d n hn k) :
    cochainPullback (selectedIntoCapAdmissible x d n hn S a J).right k
      ((actualSC22Data x d n hn).absolute k f) =
      absolute x d n hn S a hS J hJa k
        (restrictFilled x d n hn (Open x d n hn S a hS J hJa) k f) := by
  have hc :
      SSet.chainComplexMap (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv.right rationalCoeff ≫
        SSet.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn
          (Open x d n hn S a hS J hJa)).right rationalCoeff =
      SSet.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J).right rationalCoeff := by
    change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
      ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
    rw [← Functor.map_comp]
    apply congrArg
    exact congrArg (fun z : selectedAdmissiblePair x d n hn S a J ⟶ filledSmoothBoundaryPair x d n hn => z.right)
      (admissible_inverse_intoCap x d n hn S a hS J hJa)
  have hf := congrArg (fun z => z.f k) hc
  simp only [HomologicalComplex.comp_f] at hf
  unfold absolute
  rw [← P023OriginalLocalIntegration.absolute_global]
  change _ = (SSet.chainComplexMap
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv.right rationalCoeff).f k ≫
    ((SSet.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn
      (Open x d n hn S a hS J hJa)).right rationalCoeff).f k ≫ _)
  rw [← Category.assoc,hf]
  rfl

/-- The quotient version uses the same actual SC22 relative producer. -/
theorem relative_global (k : ℕ) (f : SC01.Erel x d n hn k) :
    (SSetPair.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J) rationalCoeff).f k ≫
      ((actualSC22Data x d n hn).relative k f) =
      relative x d n hn S a hS J hJa k
        (restrictRelative x d n hn (Open x d n hn S a hS J hJa) k f) := by
  have hc :
      SSetPair.chainComplexMap (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv rationalCoeff ≫
        SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn
          (Open x d n hn S a hS J hJa)) rationalCoeff =
      SSetPair.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J) rationalCoeff := by
    change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
    rw [← Functor.map_comp,admissible_inverse_intoCap]
  have hf := congrArg (fun z => z.f k) hc
  simp only [HomologicalComplex.comp_f] at hf
  unfold relative
  rw [← P023OriginalLocalIntegration.relative_global]
  change _ = (SSetPair.chainComplexMap
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv rationalCoeff).f k ≫
    ((SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn
      (Open x d n hn S a hS J hJa)) rationalCoeff).f k ≫ _)
  rw [← Category.assoc,hf]

#print axioms admissible_inverse_intoCap
#print axioms absolute_global
#print axioms relative_global
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedIntegration
