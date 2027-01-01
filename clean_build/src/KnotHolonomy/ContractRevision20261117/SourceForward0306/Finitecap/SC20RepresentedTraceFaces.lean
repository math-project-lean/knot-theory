import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20RepresentedTrace
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Set
open scoped Simplicial Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Review
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts DG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def firstTraceChain := (P x d n hn).chainComplexπ coeff ≫ toDouble x d n hn
def representedImage (k : ℕ) (s : (P x d n hn).right _⦋k⦌) :=
  (P x d n hn).right.ιChainComplex s ≫ (firstTraceChain x d n hn).f k

theorem originalTraceFaces (k : ℕ) (s : (P x d n hn).right _⦋k+1⦌)
    (a : DoubleRelativeCochain x d n hn k) :
    representedImage x d n hn (k+1) s ≫ ((doubleRel x d n hn).chainComplex coeff).d (k+1) k ≫ a =
      ∑ i : Fin (k+2), ((-1 : ℤ) ^ (i : ℕ)) •
        (representedImage x d n hn k ((P x d n hn).right.δ i s) ≫ a) := by
  unfold representedImage
  rw [Category.assoc, ← Category.assoc ((firstTraceChain x d n hn).f (k+1)),
    (firstTraceChain x d n hn).comm, Category.assoc, SSet.ιChainComplex_d_assoc]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
#print axioms originalTraceFaces
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Review
