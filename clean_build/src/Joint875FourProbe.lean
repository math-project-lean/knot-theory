import Target861V2
import Posted869SquaredGermV2
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04 GC06
/-- A real application, not just a name lookup: extract the original four nearby
regular distance anchors and the literal coordinate inverse. -/
theorem joint875_target_coordinates (T : MetricCoeff 4) (O K N R : Set (Coord 4)) (c : Coord 4)
    (ho : IsOpen O) (kk : IsCompact K) (ki : K ⊆ O) (hc : c∈interior K)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>T y i j) O) (hp : ∀ y∈O,(T y).PosDef)
    (oN : IsOpen N) (cn : c∈N) (oR : IsOpen R) (dr : Dense R) :
    ∃ (a : Fin 4 → Coord 4) (H : OpenPartialHomeomorph (Coord 4) (Coord 4)),
      (∀ i,a i∈O∩N∩R) ∧ (∀ y,H y=fun i=>(intrinsicBoxDistance T O (a i) y)^2) ∧
      c∈H.source ∧ ContDiffAt ℝ ∞ (H.symm : Coord 4 → Coord 4) (H c) := by
  obtain ⟨a,H,h,ev,src,sm⟩:=targetFourFromPlainBox T O K N R c ho kk ki hc hs hp oN cn oR dr
  exact ⟨a,H,fun i=>(h i).1,congrFun ev,src,sm⟩
#check posted869_squared_germ
#print axioms joint875_target_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
