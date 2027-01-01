import Primitive1085ConstructV2
import Scalar1083ExtensionV3
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
variable {X:Type*} [TopologicalSpace X] {N:ℕ}
theorem section_extension [T2Space X] (A:Atlas X N) (U K:Set (X)) (uo:IsOpen U)
 (kc:IsCompact K) (ku:K⊆U)
 (r c:X→ℝ)
 (rs:∀j:Fin N,ContDiffOn ℝ ∞ (r ∘ (A.chart j).projection) (A.chart j).domain)
 (cs:∀j:Fin N,ContDiffOn ℝ ∞ (c ∘ (A.chart j).projection)
  ((A.chart j).domain∩(A.chart j).projection⁻¹' U))
 (zero:∀q∈U,q∉K→c q=0) :
 ∃F:X→ℝ,
 (∀q∈U,F q=r q*c q) ∧ (∀q∉U,F q=0) ∧
 Continuous F ∧ HasCompactSupport F ∧ tsupport F⊆K∩tsupport r ∧
 (∀j:Fin N,ContDiffOn ℝ ∞ (F ∘ (A.chart j).projection) (A.chart j).domain) ∧
 (∀(j k:Fin N) (z w:E),
   (A.chart j).projection z=(A.chart k).projection w →
   (F∘(A.chart j).projection) z=(F∘(A.chart k).projection) w) :=by
 let F:=GC10Shared1083.zeroExtension U r c
 have ss:tsupport F⊆K∩tsupport r:=GC10Shared1083.support_subset U K r c kc.isClosed zero
 have sm:∀j:Fin N,ContDiffOn ℝ ∞ (F ∘ (A.chart j).projection) (A.chart j).domain:=by
  intro j
  exact GC10Shared1083.smooth_pullback U K uo kc.isClosed ku r c zero
   (A.chart j).projection (A.chart j).domain
   (A.chart j).domain_open (A.chart j).projection_continuous (rs j) (cs j)
 refine ⟨F,GC10Shared1083.inside U r c,GC10Shared1083.outside U r c,
  coarse_continuous A F sm,
  kc.of_isClosed_subset isClosed_closure (ss.trans inter_subset_left),ss,sm,?_⟩
 intro j k z w heq
 exact congrArg F heq
#print axioms section_extension
end GC10Primitive1085
