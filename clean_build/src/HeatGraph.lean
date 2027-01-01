import GraphLifts
import HeatEmbedding
import ColumnDiagonal
import CorePiece

/-! The diagonal calculation, compact graph inclusion and Fredholmness
use the same columns. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1460000
set_option maxRecDepth 8400
set_option linter.unusedSectionVars false
open Filter Topology Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  (P : Excision.Piece σ τ)
  {ι κ α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {I : Type*} {l : Filter I} {t : I → ℝ} {T M : ℝ}

theorem heat_graph [Countable ι] [Countable κ]
    (e : HilbertBasis ι ℝ P.H) (f : HilbertBasis κ ℝ P.Y)
    {A : Approximation P.H} {B : Approximation P.Y} (G : GraphLifts P.J P.D A B)
    (hT : 0 < T)
    (ha : Bounds A e T M) (hb : Bounds B f T M) (hp : CrossBounds G.pair e T M)
    {μ : Measure α} {ν : Measure β} (C : Columns μ e A T) (F : Columns ν f B T)
    (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) :
    P.D.IsFredholm ∧ IsCompactOperator P.J ∧ Function.Injective P.J ∧
    Tendsto (fun i => (∫ p, C.d (2*t i) p ∂μ) - ∫ q, F.d (2*t i) q ∂ν) l (𝓝 (P.D.index : ℝ)) := by
  have hJ := G.injective P.control
  have hD := G.fredholm P.control hT ha hb hp
  have hK := heat_compact_embedding P.J P.D G.pair ha hp.source hT (fun s h => G.first s h.1)
  refine ⟨hD,hK,hJ,diagonal_index P.J hJ P.D hD e f G.pair ha hb hp G.a ?_ ?_ ?_ C F ht hlim⟩
  · exact fun s hs => ContinuousLinearMap.ext (G.source s hs.1)
  · exact fun _ _ => rfl
  · exact fun s hs => G.second s hs.1

#print axioms heat_graph
end Knot036.ShortIndex
end
