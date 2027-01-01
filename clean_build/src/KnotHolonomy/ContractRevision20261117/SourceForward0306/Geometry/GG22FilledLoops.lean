import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22FilledHomeomorph
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Family.KnotComplement
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualFilledPuncturedProjection (n : ℕ) :
    C(ActualFilledPuncturedBoundary x d n,Complement d.representative) :=
  (actualBoundaryCoverProjection x d n).comp
    ⟨(actualFilledBoundaryHomeomorph x d n).symm,
      (actualFilledBoundaryHomeomorph x d n).symm.continuous⟩

theorem actualFilledPuncturedProjection_original (n : ℕ)
    (a : ActualFilledPuncturedBoundary x d n) :
    actualFilledPuncturedProjection x d n a=a.val.2 := by
  exact congrArg (fun b : ActualFilledPuncturedBoundary x d n => b.val.2)
    ((actualFilledBoundaryHomeomorph x d n).apply_symm_apply a)

def actualFilledProjectedLinking (n : ℕ) (a : ActualFilledPuncturedBoundary x d n)
    (gamma : Path a a) : ℤ :=
  projectedBoundaryLinking x d n ((actualFilledBoundaryHomeomorph x d n).symm a)
    (gamma.map (actualFilledBoundaryHomeomorph x d n).symm.continuous)

theorem actualFilledProjectedLinking_multiple (n : ℕ)
    (a : ActualFilledPuncturedBoundary x d n) (gamma : Path a a) :
    ∃ k : ℤ, actualFilledProjectedLinking x d n a gamma=(n:ℤ)*k :=
  projectedBoundaryLinking_multiple x d n _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualFilledPuncturedProjection_original
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualFilledProjectedLinking_multiple
