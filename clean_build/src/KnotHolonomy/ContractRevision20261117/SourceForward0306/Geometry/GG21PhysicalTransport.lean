import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointConjugation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21Diagonal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeEndFrameRegularity
open PositiveWeightSupply GG21EndFrame GG21AdjointConjugation GG21Diagonal
universe u v
variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]

/-- Uses the original adjoint norm, not an induced substitute norm. -/
def adjointConjugationIsometry (U : V ≃ₗᵢ[ℂ] W) :
    AdjointFiber V ≃ₗᵢ[ℝ] AdjointFiber W where
  toFun := unitaryConjugate U
  invFun := unitaryConjugate U.symm
  left_inv := unitaryConjugate_inverse U
  right_inv := by intro A; simpa using unitaryConjugate_inverse U.symm A
  map_add' := by
    intro A B
    apply Subtype.ext
    change conjugatedOperator U (A+B) = conjugatedOperator U A + conjugatedOperator U B
    ext x
    change U ((AdjointFiber.toEnd V A) (U.symm x) + (AdjointFiber.toEnd V B) (U.symm x)) =
      U ((AdjointFiber.toEnd V A) (U.symm x)) + U ((AdjointFiber.toEnd V B) (U.symm x))
    exact U.map_add _ _
  map_smul' := by
    intro r A
    apply Subtype.ext
    change conjugatedOperator U (r • A) = r • conjugatedOperator U A
    ext x
    change U (r • ((AdjointFiber.toEnd V A) (U.symm x))) = r • U ((AdjointFiber.toEnd V A) (U.symm x))
    exact U.toContinuousLinearEquiv.map_smul_of_tower r _
  norm_map' := unitaryConjugate_norm U

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- Original physical rank-two fibre map. Its parameter is not an asserted
holonomy: actual curve integration and the connection equation are separate. -/
def fundamentalFibreMap (side : Bool) (q0 q1 : ASDGeometry.Complement G)
    (h0 : q0.val ∈ actualEndOpen G side) (h1 : q1.val ∈ actualEndOpen G side)
    (c : Circle) : E.Fiber q0 ≃ₗᵢ[ℂ] E.Fiber q1 :=
  ((originalEndFrame E side q0 h0).trans (cartanDiagonalIsometry c)).trans
    (originalEndFrame E side q1 h1).symm

def adjointFibreMap (side : Bool) (q0 q1 : ASDGeometry.Complement G)
    (h0 : q0.val ∈ actualEndOpen G side) (h1 : q1.val ∈ actualEndOpen G side)
    (c : Circle) (A : Fiber E q0) : Fiber E q1 :=
  unitaryConjugate (fundamentalFibreMap E side q0 q1 h0 h1 c) A

theorem adjointFibreMap_norm (side : Bool) (q0 q1 : ASDGeometry.Complement G)
    (h0 : q0.val ∈ actualEndOpen G side) (h1 : q1.val ∈ actualEndOpen G side)
    (c : Circle) (A : Fiber E q0) :
    ‖adjointFibreMap E side q0 q1 h0 h1 c A‖ = ‖A‖ :=
  unitaryConjugate_norm _ _

theorem fundamentalFibreMap_coefficient (side : Bool) (q0 q1 : ASDGeometry.Complement G)
    (h0 : q0.val ∈ actualEndOpen G side) (h1 : q1.val ∈ actualEndOpen G side)
    (c : Circle) (v : E.Fiber q0) :
    originalEndFrame E side q1 h1 (fundamentalFibreMap E side q0 q1 h0 h1 c v) =
      cartanDiagonal c (originalEndFrame E side q0 h0 v) := by
  simp [fundamentalFibreMap,cartanDiagonalIsometry,cartanDiagonalLinear]

theorem fundamentalFibreMap_comp (side : Bool) (q0 q1 q2 : ASDGeometry.Complement G)
    (h0 : q0.val ∈ actualEndOpen G side) (h1 : q1.val ∈ actualEndOpen G side)
    (h2 : q2.val ∈ actualEndOpen G side) (c d : Circle) (v : E.Fiber q0) :
    fundamentalFibreMap E side q1 q2 h1 h2 d
      (fundamentalFibreMap E side q0 q1 h0 h1 c v) =
      fundamentalFibreMap E side q0 q2 h0 h2 (d*c) v := by
  apply (originalEndFrame E side q2 h2).injective
  rw [fundamentalFibreMap_coefficient,fundamentalFibreMap_coefficient,
    fundamentalFibreMap_coefficient,cartanDiagonal_mul]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalTransport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalTransport.adjointFibreMap_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalTransport.fundamentalFibreMap_coefficient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalTransport.fundamentalFibreMap_comp
