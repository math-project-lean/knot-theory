import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualCapOutwardCubeMap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open scoped BigOperators
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 GC02 DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
theorem physicalBottom_read {X : Type} [TopologicalSpace X] {B : Set X}
    (G : C(V 4,X)) (f : C(V 3,B)) (bottom : ∀ y,y 3 = -1 → G y = (f (tangentialProjection y)).val) :
    ((integralSingularChainMap G).f 3).hom (∑ π,bottomTerm π) =
      ((integralSingularChainMap ((singularSubspaceInclusion B).comp f)).f 3).hom (cubeChain 3 threeOriginal) := by
  rw [bottom_face_sum]
  unfold cubeChain
  simp only [map_sum,map_zsmul,integralSimplexChain_map]
  apply Finset.sum_congr rfl;intro σ _
  congr 2
  apply (integralSingularSimplexEquiv 3 _).injective
  apply ContinuousMap.ext;intro t
  let y := (integralSingularSimplexEquiv 3 _ (fourFace (lowerPerm σ) 4)) t
  change G y = (f (threeOriginal σ t)).val
  rw [bottom y (lowerFace_time σ t)]
  have hh := congrArg (fun g => (integralSingularSimplexEquiv 3 _ g) t) (bottomFace_threeSimplex σ)
  exact congrArg (fun v => (f v).val) hh
theorem actualCap_physicalBottomCube (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    let B := actualBoundary x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∃ ε : ℝ,0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      ∀ p : B, ∃ (r : ℝ),0 < r ∧ ∃ (f : C(V 3,B)) (G : C(V 4,CapFilledCarrier x d n)),
        f 0 = p ∧ (∀ y,chartAt Raw3 p (f y) = chartAt Raw3 p p + r • tanCube y) ∧
        (∀ y,G y = γ ((f (tangentialProjection y)).val,inwardTime ε y)) ∧
        (∀ y,G y ∈ B ↔ inwardTime ε y = 0) ∧
        ((integralSingularChainMap G).f 3).hom (∑ π,bottomTerm π) =
          ((integralSingularChainMap ((singularSubspaceInclusion B).comp f)).f 3).hom (cubeChain 3 threeOriginal) := by
  dsimp only
  obtain ⟨ε,he,γ,build⟩ := actualCap_outwardCubeMap x d n hn
  refine ⟨ε,he,γ,fun p => ?_⟩
  obtain ⟨r,hr,f,G,f0,coord,phi,t0,bot⟩ := build p
  exact ⟨r,hr,f,G,f0,coord,phi,t0,physicalBottom_read G f bot⟩
#print axioms actualCap_physicalBottomCube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
