import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarClosed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16RootMetric
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Elementwise Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261117.SourceForward0306 Geometry.GG16
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

theorem originalCartan_matrix_lower_commutator (t : ℝ) (A : Matrix2) :
    ((t • BoundaryModel.generator)*A-A*(t • BoundaryModel.generator)) 1 0 =
      -2*Complex.I*(t:ℂ)*(A 1 0) := by
  simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,BoundaryModel.generator,Complex.real_smul]
  ring

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Literal lower (1,0) bracket of the ORIGINAL boundary coefficient.
Thus D_lower c=dc-2*i*alpha*c, and the forward parallel ODE has PLUS2*i.
No physical or base orientation sign is silently changed. -/
theorem originalBoundary_lower_bracket (hAb : EndpointIndexContracts.AbelianBoundary S)
    (side : Bool) (q : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) (c : ℂ) :
    ((S.boundary side).val q v * modelMatrix (originalNativeLowerRoot c) -
      modelMatrix (originalNativeLowerRoot c)*(S.boundary side).val q v) 1 0 =
      -2*Complex.I*(originalBoundaryScalar S side q v : ℂ)*c := by
  rw [originalBoundaryScalar_reassembles S hAb side q v,
    originalCartan_matrix_lower_commutator,originalNativeLowerRoot_lower_entry]

theorem originalBoundary_lower_parallel_sign (hAb : EndpointIndexContracts.AbelianBoundary S)
    (side : Bool) (q : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) (c : ℂ) :
    -(((S.boundary side).val q v * modelMatrix (originalNativeLowerRoot c) -
      modelMatrix (originalNativeLowerRoot c)*(S.boundary side).val q v) 1 0) =
      2*Complex.I*(originalBoundaryScalar S side q v : ℂ)*c := by
  rw [originalBoundary_lower_bracket S hAb side q v c]
  ring
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary.originalBoundary_lower_bracket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary.originalBoundary_lower_parallel_sign
