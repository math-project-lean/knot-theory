import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalRegularity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261117.SourceForward0306
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- A fixed real linear coordinate on the ORIGINAL matrix coefficient;
no logarithm of a target holonomy is chosen. -/
def cartanScalar : Matrix2→L[ℝ]ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (A 0 0).im
    map_add' := by intros; simp
    map_smul' := by intros; simp }

@[simp] theorem cartanScalar_apply (A : Matrix2) : cartanScalar A=(A 0 0).im := rfl

theorem cartanScalar_generator : cartanScalar BoundaryModel.generator=1 := by
  simp [cartanScalar_apply,BoundaryModel.generator]

def originalBoundaryScalar (side : Bool)
    (q : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side)) :
    TangentSpace (𝓡 3) q→L[ℝ]ℝ := cartanScalar.comp ((S.boundary side).val q)

theorem originalBoundaryScalar_reassembles (hAb : EndpointIndexContracts.AbelianBoundary S)
    (side : Bool) (q : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) :
    (S.boundary side).val q v = originalBoundaryScalar S side q v • BoundaryModel.generator := by
  obtain ⟨t,ht⟩ := (hAb side).2 q v
  have hs : originalBoundaryScalar S side q v=t := by
    change cartanScalar ((S.boundary side).val q v)=t
    rw [ht,map_smul,cartanScalar_generator,smul_eq_mul,mul_one]
  rw [hs]
  exact ht

theorem originalBoundaryScalar_unique (side : Bool)
    (q : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) q) (t : ℝ)
    (ht : (S.boundary side).val q v=t • BoundaryModel.generator) :
    originalBoundaryScalar S side q v=t := by
  change cartanScalar ((S.boundary side).val q v)=t
  rw [ht,map_smul,cartanScalar_generator,smul_eq_mul,mul_one]

/-- The scalar form is smooth on the ACTUAL full exterior tangent bundle. -/
theorem originalBoundaryScalar_smooth (side : Bool) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ,ℝ) ∞
      (fun qv : TangentBundle (𝓡 3)
        (KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side)) =>
        originalBoundaryScalar S side qv.1 qv.2) :=
  cartanScalar.contMDiff.comp (S.boundary side).property.2

/-- Actual Abelian coefficient values commute, proved from their original
Cartan-line values rather than assumed flatness or future holonomy. -/
theorem originalBoundary_values_commute (hAb : EndpointIndexContracts.AbelianBoundary S)
    (side : Bool) (q : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (v w : TangentSpace (𝓡 3) q) :
    (S.boundary side).val q v * (S.boundary side).val q w =
      (S.boundary side).val q w * (S.boundary side).val q v := by
  rw [originalBoundaryScalar_reassembles S hAb side q v,
    originalBoundaryScalar_reassembles S hAb side q w]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm (originalBoundaryScalar S side q v) (originalBoundaryScalar S side q w)]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary.originalBoundaryScalar_reassembles
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary.originalBoundaryScalar_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarBoundary.originalBoundary_values_commute
