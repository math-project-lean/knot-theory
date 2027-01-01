import CutRows
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped Topology ContDiff BigOperators
namespace Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306 P053E28 GG39bNativeLocallyFinite

set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8900
set_option linter.unusedSectionVars false

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] (A : NativeAtlasData M)
local notation "K" => (univ : Set M)
local notation "hK" => (isCompact_univ : IsCompact (K))
local notation "ξ" => CompactAtlasIndex A K hK
local notation "i" a:arg => (closures A K hK).chart a
local notation "χ" a:arg => compactAtlasNativeChi A K hK a


def chart_scalar (l : Label A) : M → ℝ := compactAtlasChi A K hK l

theorem chart_scalar_square (p : M) : ∑ l, chart_scalar A l p ^ 2 = 1 :=
  compactAtlasChi_square_sum A K hK p (Set.mem_univ p)

theorem chart_scalar_pull (l : Label A) (y : A.Model) (hy : y ∈ A.domain (patch A l)) :
    chart_scalar A l (A.projection (patch A l) y) = factor A l y :=
  (compactAtlasNativeChi_readback A K hK l y hy).symm

theorem chart_scalar_preimage (l : Label A) (p : M) (hp : chart_scalar A l p ≠ 0) :
    ∃ y ∈ A.domain (patch A l), A.projection (patch A l) y = p := by
  obtain ⟨y,hy,he⟩ := compactAtlasChi_support A K hK l (subset_tsupport _ hp)
  exact ⟨y,(compactAtlasCutoffs A K hK l).inner.carrier_subset hy,he⟩

theorem chart_scalar_weight (p : M) (v : ℝ) :
    ∑ l, chart_scalar A l p ^ 2 * v = v := by
  rw [← Finset.sum_mul,chart_scalar_square,one_mul]

#print axioms chart_scalar
#print axioms chart_scalar_square
#print axioms chart_scalar_pull
#print axioms chart_scalar_preimage
#print axioms chart_scalar_weight
end Knot036.Chart
end
