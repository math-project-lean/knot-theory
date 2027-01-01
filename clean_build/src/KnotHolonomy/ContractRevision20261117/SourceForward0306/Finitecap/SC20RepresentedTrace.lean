import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20OriginalSmoothPairs
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualCapExtension
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Set
open scoped Simplicial Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Review
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace
open GC01 DG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def smoothCap : (capSingular x d n).Subcomplex := by
  letI := capFilledChartedSpace x d n hn
  exact SC20Actual.smoothSingularSubcomplex (𝓡∂ 4)
abbrev P := (capRel x d n hn).restrict (smoothCap x d n hn)
abbrev toCap := (capRel x d n hn).restrictι (smoothCap x d n hn)
def toDouble := SSetPair.chainComplexMap (toCap x d n hn) coeff ≫ firstCopyRelativeChain x d n hn

theorem representedTrace (k : ℕ) (s : (P x d n hn).right _⦋k⦌) :
    (P x d n hn).right.ιChainComplex s ≫ ((P x d n hn).chainComplexπ coeff).f k ≫
      (toDouble x d n hn).f k =
    (capSingular x d n).ιChainComplex ((toCap x d n hn).right.app _ s) ≫
      ((capRel x d n hn).chainComplexπ coeff).f k ≫ (firstCopyRelativeChain x d n hn).f k := by
  have h := congrArg (fun f => HomologicalComplex.Hom.f f k)
    (SSetPair.chainComplexπ_naturality coeff (toCap x d n hn))
  simp only [HomologicalComplex.comp_f] at h
  unfold toDouble
  simp only [HomologicalComplex.comp_f]
  rw [← Category.assoc (((P x d n hn).chainComplexπ coeff).f k), ← h,
    Category.assoc, ← Category.assoc, SSet.ι_chainComplexMap_f]
  rfl

#print axioms representedTrace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Review
