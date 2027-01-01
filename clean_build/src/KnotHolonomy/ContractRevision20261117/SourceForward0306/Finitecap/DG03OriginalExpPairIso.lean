import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02ExpDiagonalRetraction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ChartLocalOrientationIso
noncomputable section
set_option autoImplicit false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG03
open GC03 GC04 GC05 DG02
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
abbrev tangentPuncturePair (B : GC05Data D) := TopPair.ofSubset (X := TopCat.of B.chart.source) {z | z.val.2 ≠ 0}
abbrev diagonalPuncturePair (B : GC05Data D) := TopPair.ofSubset (X := TopCat.of B.chart.target) {w | w.val.2 ≠ w.val.1}
theorem zero_iff_diagonal (B : GC05Data D) (hio : I ⊆ O) {z : Phase m} (hz : z ∈ B.chart.source) :
    z.2 = 0 ↔ (B.chart z).2 = (B.chart z).1 := by
  have hr := radial_mem B hz (left_mem_Icc.mpr zero_le_one)
  have h0 : (z.1,0) ∈ B.chart.source := by simpa [radial] using hr
  have E := exp_zero_on_source B hio z.1 h0
  have hf : (B.chart z).1=z.1 := by rw [B.forward]; rfl
  constructor
  · intro h
    have e : z=(z.1,0) := Prod.ext rfl h
    rw [congrArg B.chart e,E]
  · intro h
    have he : B.chart z = (z.1,z.1) := Prod.ext hf (h.trans hf)
    have eq : B.chart z = B.chart (z.1,0) := he.trans E.symm
    exact congrArg Prod.snd (B.chart.injOn hz h0 eq)
def exponentialPairIso (B : GC05Data D) (hio : I ⊆ O) : tangentPuncturePair B ≅ diagonalPuncturePair B :=
  TopPair.ofSubsetIso B.chart.toHomeomorphSourceTarget (fun z => not_congr (zero_iff_diagonal B hio z.property))
#print axioms zero_iff_diagonal
#print axioms exponentialPairIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG03
