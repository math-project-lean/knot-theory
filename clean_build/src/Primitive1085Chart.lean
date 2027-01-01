import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff Manifold
namespace GC10Primitive1085
abbrev E := EuclideanSpace ℝ (Fin 4)
structure Chart (X:Type*) [TopologicalSpace X] where
 domain:Set E
 domain_open:IsOpen domain
 projection:E→X
 projection_continuous:ContinuousOn projection domain
 projection_open:∀U:Set E,IsOpen U → U⊆domain → IsOpen (projection '' U)
 order:ℕ
 order_pos:0<order
 deck:ZMod order→E→E
 deck_mem:∀g x,x∈domain → deck g x∈domain
 deck_zero:∀x,x∈domain → deck 0 x=x
 deck_add:∀g h x,x∈domain → deck (g+h) x=deck g (deck h x)
 deck_projection:∀g x,x∈domain → projection (deck g x)=projection x
 projection_fibres:∀x y,x∈domain → y∈domain → (projection x=projection y ↔ ∃g,deck g x=y)
 deck_smooth:∀g,ContDiffOn ℝ ∞ (deck g) domain
structure Atlas (X:Type*) [TopologicalSpace X] (N:ℕ) where
 chart:Fin N→Chart X
 covers:∀q,∃i z,z∈(chart i).domain ∧ (chart i).projection z=q
 lift:∀(i j:Fin N)(z w:E),z∈(chart i).domain → w∈(chart j).domain →
  (chart i).projection z=(chart j).projection w →
  ∃a:OpenPartialHomeomorph E E,z∈a.source ∧ a z=w ∧
   a.source⊆(chart i).domain ∧ a.target⊆(chart j).domain ∧
   ContDiffOn ℝ ∞ a a.source ∧
   ∀y∈a.source,(chart j).projection (a y)=(chart i).projection y
end GC10Primitive1085
