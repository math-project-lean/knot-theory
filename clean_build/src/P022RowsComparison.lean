import P022RowsFilling
import P022TotalComparison

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Rows
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059 P009Relative

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)

theorem totalInclusion_quasiIso_of_cells (h : K ≤ L) [Finite ι]
    (cells : ∀ (p : ℕ) (l : actualOrderedLabels (ι:=ι) (p+1)),
      QuasiIso (cellInclusion U h l)) : QuasiIso (totalInclusion U h) :=
  P022Total.totalInclusion_quasiIso U h (rowFilling_of_cells U h cells)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Rows
