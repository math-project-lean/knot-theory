import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24PhaseSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open GG21AdjointForward GG21DiagonalAdjoint GG21ScalarTransport GG21MatrixForwardODE

theorem actualCartan_exp_matrix_deriv (A : AdjointModel) (t : ℝ) :
    HasDerivAt (fun s : ℝ=>modelMatrix (cartanAdjoint (Circle.exp s) A))
      (-(BoundaryModel.generator*modelMatrix (cartanAdjoint (Circle.exp t) A)-
        modelMatrix (cartanAdjoint (Circle.exp t) A)*BoundaryModel.generator)) t := by
  have h := givenAdjointCurve_matrix_deriv (fun _=>1) continuous_const 0 A t
  simpa [givenAdjointCurve,givenPhase,rootPrimitive] using h

/-- Actual scalar phase differential, with the original forward sign. -/
theorem actualCartan_phase_matrix_deriv (A : AdjointModel) (phi : ℝ→ℝ)
    (t alpha : ℝ) (hp : HasDerivAt phi alpha t) :
    HasDerivAt (fun s : ℝ=>modelMatrix (cartanAdjoint (Circle.exp (phi s)) A))
      (-((alpha • BoundaryModel.generator)*modelMatrix (cartanAdjoint (Circle.exp (phi t)) A)-
        modelMatrix (cartanAdjoint (Circle.exp (phi t)) A)*(alpha • BoundaryModel.generator))) t := by
  have h := (actualCartan_exp_matrix_deriv A (phi t)).scomp t hp
  change HasDerivAt (fun s : ℝ=>modelMatrix (cartanAdjoint (Circle.exp (phi s)) A))
    (alpha • (-(BoundaryModel.generator*modelMatrix (cartanAdjoint (Circle.exp (phi t)) A)-
      modelMatrix (cartanAdjoint (Circle.exp (phi t)) A)*BoundaryModel.generator))) t at h
  convert h using 1
  ext i j
  simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul]
  ring
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCartan_phase_matrix_deriv
