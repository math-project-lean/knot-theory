import D01ThetaSourceForm


/-! The actual first-covariant arrow law follows directly from the
preserved GG31 ordered operator. This generic proof keeps large original
records opaque when it is instantiated on an auxiliary finite selection. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 160000
open Set Function
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCovariantArrow
open NativeFiniteJets
universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
  (A : NativeAtlasData X) (g : NativeMetricData A) (F : A.Chart→Type v)
  [∀i,NormedAddCommGroup (F i)] [∀i,InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F)
  (C : ∀i,A.Model→A.Model→L[ℝ]F i→L[ℝ]F i)
  (D : NativeCovariantOutputShape A g F B C)
local notation "Conn" => D01NativeCore.originalCoefficients A g F C

include D in
theorem first_arrow : ActualFirstCovariantArrowLaw B Conn :=
  D01Theta.original_first_arrow A g F B C D

#print axioms first_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCovariantArrow
