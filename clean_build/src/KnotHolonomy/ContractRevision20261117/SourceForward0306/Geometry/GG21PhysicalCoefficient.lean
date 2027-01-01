import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalCoefficient
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeEndFrameRegularity
open PositiveWeightSupply GG21EndFrame GG21EndAdjoint GG21AdjointConjugation GG21Diagonal GG21PhysicalTransport
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

def originalAdjointEndFrame (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) : Fiber E q ≃ₗᵢ[ℝ] AdjointModel :=
  adjointConjugationIsometry (originalEndFrame E side q hq)

theorem originalAdjointEndFrame_column (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A : Fiber E q) (v : SU2Model) :
    AdjointFiber.toEnd _ (originalAdjointEndFrame E side q hq A) v =
      nativeEndAdjointValue E side q A v := by
  rw [originalEndAdjointValue_frame E side q hq A v]
  rfl

theorem originalAdjointEndFrame_inner (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A B : Fiber E q) :
    ⟪originalAdjointEndFrame E side q hq A, originalAdjointEndFrame E side q hq B⟫_ℝ =
      ⟪A,B⟫_ℝ := (originalAdjointEndFrame E side q hq).inner_map_map A B

theorem adjointFibreMap_coefficient (side : Bool) (q0 q1 : ASDGeometry.Complement G)
    (h0 : q0.val ∈ actualEndOpen G side) (h1 : q1.val ∈ actualEndOpen G side)
    (c : Circle) (A : Fiber E q0) :
    originalAdjointEndFrame E side q1 h1 (adjointFibreMap E side q0 q1 h0 h1 c A) =
      unitaryConjugate (cartanDiagonalIsometry c) (originalAdjointEndFrame E side q0 h0 A) := by
  apply Subtype.ext
  change conjugatedOperator (originalEndFrame E side q1 h1)
    (unitaryConjugate (fundamentalFibreMap E side q0 q1 h0 h1 c) A) =
      conjugatedOperator (cartanDiagonalIsometry c)
        (unitaryConjugate (originalEndFrame E side q0 h0) A)
  apply ContinuousLinearMap.ext
  intro x
  let F0 := originalEndFrame E side q0 h0
  let F1 := originalEndFrame E side q1 h1
  let D := cartanDiagonalIsometry c
  let A0 := AdjointFiber.toEnd _ A
  change F1 (F1.symm (D (F0 (A0 (F0.symm (D.symm (F1 (F1.symm (x))))))))) =
    D (F0 (A0 (F0.symm (D.symm (x)))))
  simp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalCoefficient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalCoefficient.originalAdjointEndFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalCoefficient.originalAdjointEndFrame_column
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalCoefficient.originalAdjointEndFrame_inner
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalCoefficient.adjointFibreMap_coefficient
