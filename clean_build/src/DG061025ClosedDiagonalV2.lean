import DG061025ProjectedV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
open DG01 DG01.RationalCap PD03Reentry1024

def ClosedDiagonalTest (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Y : TopCat.{0}) (Z : Set Y) (r : ℕ) : Prop :=
  ∃ hK : IsClosed {z : Y × Y | z.1=z.2},
  ∃ hL : IsClosed ((Prod.fst : Y × Y → Y) ⁻¹' Z),
    BothRepresentatives D C S (TopCat.of (Y × Y)) {z | z.1=z.2}
      ((Prod.fst : Y × Y → Y) ⁻¹' Z) hK hL r r ∧
    ProjectedBothRepresentatives D C S (TopCat.of (Y × Y)) {z | z.1=z.2}
      ((Prod.fst : Y × Y → Y) ⁻¹' Z) hK hL r r (firstSupportHomology Y Z r) ∧
    fullUnionPair (TopCat.of (Y × Y)) {z : Y × Y | z.1=z.2}ᶜ
      ((Prod.fst : Y × Y → Y) ⁻¹' Z)ᶜ = qSubsetPair {z : Y × Y | z.1=z.2 ∧ z.1∈Z}ᶜ

/-- Original DG04 packet, actual closed diagonal and inverse-image support,
then the literal first-coordinate projection. -/
theorem closed_diagonal_test (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Q : DG04Data D C S) (Y : TopCat.{0}) [T2Space Y]
    (Z : Set Y) (hZ : IsClosed Z) (r : ℕ) (hr : r=2 ∨ r=4) :
    ClosedDiagonalTest D C S Y Z r := by
  have hK : IsClosed {z : Y × Y | z.1=z.2} := isClosed_eq continuous_fst continuous_snd
  have hL : IsClosed ((Prod.fst : Y × Y → Y) ⁻¹' Z) := hZ.preimage continuous_fst
  have N : NormalPacket D C S (TopCat.of (Y × Y)) {z | z.1=z.2}
      ((Prod.fst : Y × Y → Y) ⁻¹' Z) hK hL r := by
    rcases hr with rfl | rfl
    · exact Q.normal_two _ _ _ hK hL
    · exact Q.normal_four _ _ _ hK hL
  refine ⟨hK,hL,N.representatives,projected_both D C S _ _ _ hK hL r r N.representatives
    (firstSupportHomology Y Z r),?_⟩
  exact N.support
#print axioms closed_diagonal_test
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
