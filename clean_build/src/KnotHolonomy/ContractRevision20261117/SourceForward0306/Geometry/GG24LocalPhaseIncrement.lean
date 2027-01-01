import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24BoundaryPathAction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114 ActualSmoothScalarPeriod075 ScalarPathSubdivision075
open KnotHolonomy.Family KnotComplement
open GG21ConjugationFunctor
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hAb : AbelianBoundary S)

/-- Actual selected local phase computes every continuous path staying in its
patch. This is the local formula needed for the global frame, not a new phase assumption. -/
theorem actualBoundaryPathValue_local {a b : Complement d.representative}
    (p : Path a b) (c : Complement d.representative)
    (hp : ∀ t, p t ∈ (actualSmoothScalarPhaseFamily S hAb true c).domain) :
    actualSmoothScalarPathValue S hAb true p =
      (actualSmoothScalarPhaseFamily S hAb true c).phase b -
      (actualSmoothScalarPhaseFamily S hAb true c).phase a := by
  let t : ℕ → unitInterval := fun i => if i=0 then 0 else 1
  have ht : Monotone t := by
    intro i j hij
    by_cases hi : i=0
    · simp [t,hi]
    · have hj : j≠0 := by omega
      simp [t,hi,hj]
  have h := actualSmoothScalarPathValue_eq_sum S hAb true p t (by simp [t]) ht 1
    (by simp [t]) (fun _ => c) (by intro i hi u hu; exact hp u)
  simp only [scalarSubdivisionSum,Finset.sum_range_one] at h
  change actualSmoothScalarPathValue S hAb true p =
      (actualSmoothScalarPhaseFamily S hAb true c).phase (p 1) -
      (actualSmoothScalarPhaseFamily S hAb true c).phase (p 0) at h
  rw [p.target,p.source] at h
  exact h

theorem actualBoundaryPathAction_local {a b : Complement d.representative}
    (p : Path a b) (c : Complement d.representative)
    (hp : ∀ t, p t ∈ (actualSmoothScalarPhaseFamily S hAb true c).domain) :
    actualBoundaryPathAction x d S hAb p =
      cartanAdjointHom (Circle.exp ((actualSmoothScalarPhaseFamily S hAb true c).phase b -
        (actualSmoothScalarPhaseFamily S hAb true c).phase a)) := by
  unfold actualBoundaryPathAction
  rw [actualBoundaryPathValue_local x d S hAb p c hp]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualBoundaryPathAction_local
