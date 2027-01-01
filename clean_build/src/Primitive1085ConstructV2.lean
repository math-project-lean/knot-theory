import Primitive1085PositiveSeedV2
import Common1084NormalizeV2
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
variable {X:Type*} [TopologicalSpace X] {N:ℕ}
def calculus (A:Atlas X N):GC10Shared1084.Calculus X where
 regular:=fun f=>∀j:Fin N,ContDiffOn ℝ ∞ (f∘(A.chart j).projection) (A.chart j).domain
 sum:=by
  intro t f hf j
  apply ContDiffOn.sum
  intro p _
  exact hf p j
 div:=by
  intro f g hf hg nz j
  exact (hf j).div (hg j) (fun y _=>nz ((A.chart j).projection y))
theorem construct [CompactSpace X] [T2Space X] (A:Atlas X N):
 Nonempty (GC10Shared1084.Partition
  (fun i:Fin N=>(A.chart i).projection '' (A.chart i).domain) (calculus A)) :=
 GC10Shared1084.construct _ (calculus A) (positive_seed A)
#print axioms construct
end GC10Primitive1085
