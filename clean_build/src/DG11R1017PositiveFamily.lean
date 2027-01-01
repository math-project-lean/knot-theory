import DG11R1017ActualSigmaSubball
noncomputable section
set_option autoImplicit false
open Set Metric Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
open DG11R1013
local notation "V" => Model 2
local notation "I2" => 𝓡 2
/-- Original oriented product charts replace a whole preexisting disjoint
family by actual included sub-balls. No independent re-disjointization. -/
theorem original_positive_family_subballs
 {I Y Z:Type} [TopologicalSpace Y] [TopologicalSpace Z]
 [ChartedSpace V Y] [ChartedSpace V Z] [IsManifold I2 ∞ Y] [IsManifold I2 ∞ Z]
 [T2Space Y] [T2Space Z]
 (O:SmoothOrientation (n:=2) Y) (P:SmoothOrientation (n:=2) Z)
 (p:I→Y) (q:I→Z) (e:I→OpenPartialHomeomorph (Y×Z) E4)
 (he:∀i,(p i,q i)∈(e i).source) (r:I→ℝ) (hr:∀i,0<r i)
 (sep:∀i j,i≠j→Disjoint ((e i).symm '' closedBall (e i (p i,q i)) (r i))
   ((e j).symm '' closedBall (e j (p j,q j)) (r j))) :
 let a:=fun i=>sourceProductChart O P (p i) (q i)
 ∃δ:I→ℝ,(∀i,0<δ i) ∧
 (∀i,closedBall (a i (p i,q i)) (δ i)⊆(a i).target) ∧
 (∀i,(a i).symm '' closedBall (a i (p i,q i)) (δ i)⊆(e i).symm '' ball (e i (p i,q i)) (r i)) ∧
 ∀i j,i≠j→Disjoint ((a i).symm '' closedBall (a i (p i,q i)) (δ i))
   ((a j).symm '' closedBall (a j (p j,q j)) (δ j)) :=
 family_new_chart_closed_subballs e (fun i=>sourceProductChart O P (p i) (q i))
   (fun i=>(p i,q i)) he (fun i=>sourceProductChart_source O P (p i) (q i)) r hr sep
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
