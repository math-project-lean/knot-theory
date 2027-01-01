import P032TE02CupPairing
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Module

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 PD06 DG01 DG01.RationalCap
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Sigma" => OriginalSigma x d S.completion
local notation "H1" => TopCat.singularCohomology coeff ℚ coeff (TopCat.of Sigma) 1

/-- The literal degree-one cup pairing is a perfect pairing. Its inverse
uses the proved cap isomorphism and finite-dimensional evaluation. -/
def actualSurfaceCupDuality : H1 ≃ₗ[ℚ] Module.Dual ℚ H1 := by
  letI := actualSurfaceH1_finite x d n S
  exact (actualSurfaceD1 x d n S).trans
    ((Module.evalEquiv ℚ (AbsoluteH Sigma 1)).trans
      (PD09.rationalUCT (awQChains (TopCat.of Sigma)) 1).dualMap)

theorem actualSurfaceCupDuality_apply (a b : H1) :
    actualSurfaceCupDuality x d n S a b = actualSurfaceCupPairing x d n S a b := rfl

theorem actualSurfaceCohomology1_finite : FiniteDimensional ℚ H1 := by
  letI := actualSurfaceH1_finite x d n S
  exact (actualSurfaceD1 x d n S).symm.finiteDimensional

theorem actualSurfaceCohomology1_rank :
    Module.finrank ℚ H1 = actualSurfaceBetti1 x d n S :=
  (actualSurfaceD1 x d n S).finrank_eq

/-- A basis indexed by the actual first Betti number, transported through
the same cap map used in the literal cup evaluation. -/
def actualSurfaceCohomologyBasis : Basis (Fin (actualSurfaceBetti1 x d n S)) ℚ H1 := by
  letI := actualSurfaceH1_finite x d n S
  exact (Module.finBasis ℚ (AbsoluteH Sigma 1)).map (actualSurfaceD1 x d n S).symm

/-- The left cup-dual basis, suitable for the actual diagonal term
`sum (v_j × u_j)`. -/
def actualSurfaceCupLeftDual (j : Fin (actualSurfaceBetti1 x d n S)) : H1 :=
  (actualSurfaceCupDuality x d n S).symm ((actualSurfaceCohomologyBasis x d n S).coord j)

theorem actualSurfaceCupLeftDual_apply (j : Fin (actualSurfaceBetti1 x d n S)) (a : H1) :
    actualSurfaceCupPairing x d n S (actualSurfaceCupLeftDual x d n S j) a =
      (actualSurfaceCohomologyBasis x d n S).repr a j := by
  rw [←actualSurfaceCupDuality_apply,actualSurfaceCupLeftDual,
    LinearEquiv.apply_symm_apply,Basis.coord_apply]

theorem actualSurfaceCupLeftDual_basis (j i : Fin (actualSurfaceBetti1 x d n S)) :
    actualSurfaceCupPairing x d n S (actualSurfaceCupLeftDual x d n S j)
      (actualSurfaceCohomologyBasis x d n S i) = if i = j then 1 else 0 := by
  rw [actualSurfaceCupLeftDual_apply,Basis.repr_self_apply]

theorem actualSurfaceCupLeftDual_expansion (a : H1) :
    ∑ j, actualSurfaceCupPairing x d n S (actualSurfaceCupLeftDual x d n S j) a •
      actualSurfaceCohomologyBasis x d n S j = a := by
  simp_rw [actualSurfaceCupLeftDual_apply]
  exact (actualSurfaceCohomologyBasis x d n S).sum_repr a

#print axioms actualSurfaceCupDuality
#print axioms actualSurfaceCohomology1_finite
#print axioms actualSurfaceCupLeftDual_basis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
