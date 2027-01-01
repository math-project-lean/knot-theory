import LocalPair
import GeometryOriginalTargetReconstructionData

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1100000

open Set Filter Topology
open scoped ContDiff
namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P038NativePacket

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A) (F : A.Chart → Type*)
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  (R : NativeLinearTransport A F) (i : A.Chart)
  (S : A.Model → Fibre →L[ℝ] F i) (T : A.Model → F i →L[ℝ] Fibre)

def deckMatrix (k : ZMod (A.order i)) (z : A.Model) : Fibre →L[ℝ] Fibre :=
  let y := A.deck i k z
  (T z).comp ((R.deck i (-k) y).comp (S y))

include AL in
theorem deckMatrix_smooth (hl : GG29Construction.TransportLaws A AL F R)
    (ho : ∀ a, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
    (hs : ContDiffOn ℝ ∞ S (A.domain i)) (ht : ContDiffOn ℝ ∞ T (A.domain i))
    (k : ZMod (A.order i)) :
    ContDiffOn ℝ ∞ (deckMatrix A F R i S T k) (A.domain i) := by
  have hg := A.deck_smooth i k
  have hm : MapsTo (A.deck i k) (A.domain i) (A.domain i) :=
    fun z hz => A.deck_mem i k z hz
  have hd := deckTransport_smooth A AL F R hl ho i (-k)
  exact ht.clm_comp ((hd.comp hg hm).clm_comp (hs.comp hg hm))

local instance : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩

theorem read_average (f : A.Model → Fibre) (z : A.Model) (hz : z ∈ A.domain i) :
    T z (average A F R i (fun y => S y (f y)) z) =
      (A.order i : ℝ)⁻¹ • ∑ k : ZMod (A.order i), deckMatrix A F R i S T k z (f (A.deck i k z)) := by
  simp only [average, ite_eq_left hz, averageRaw, map_smul, map_sum, deckMatrix,
    ContinuousLinearMap.comp_apply]

#print axioms deckMatrix
#print axioms deckMatrix_smooth
#print axioms read_average
end Knot036.Chart
end
