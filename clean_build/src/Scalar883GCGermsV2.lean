import Actual876SameBasisRecovery
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04 GC06

theorem scalar883_GC_germs (T:MetricCoeff 4) (K O:Set (Coord 4)) (hK:IsCompact K) (hKO:K⊆O)
   (ho:IsOpen O) (hs:∀i j,ContDiffOn ℝ ∞ (fun y=>T y i j) O) (hp:∀y∈O,(T y).PosDef) :
   ∃r>0,∀a∈K,∀z:Coord 4,dist z a<r → ContDiffAt ℝ ∞ (fun w=>(intrinsicBoxDistance T O a w)^2) z := by
  let D := buildGC03 T K O O hK hKO ho (Subset.rfl) ho hs hp
  let sm := fun q (hq : q ∈ O) i j => ((hs i j) q hq).contDiffAt (ho.mem_nhds hq)
  let nd := fun q (hq : q ∈ O) => (hp q hq).det_pos.ne'
  let A := buildGC04 D hKO ho (Subset.rfl) sm nd
  let B := buildGC05 D A hK hKO ho (Subset.rfl) sm nd
  let C := buildGC06 D A B hK hKO ho (Subset.rfl) ho hs hp
  obtain ⟨r,hr,h⟩ := actual_anchor_hessian B C ho sm
  exact ⟨r,hr,fun a ha z hz => (h a ha z hz).1⟩
#print axioms scalar883_GC_germs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
