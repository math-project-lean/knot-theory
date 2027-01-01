import Incoming716OriginalMetric
import OriginalIncomingDeckImage
import OriginalIncomingOpenMap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u

open SourceActualIncomingMetricDeck001 SourceActualIncomingBallCover001

theorem originalIncomingOrbitEMetric (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n) :
    let ρ := ambientIntrinsic (𝓘(ℝ,E4)) (incomingGlobalTensor x d S hn) univ
    let T := incomingMetricDeck n 1
    let f := incomingNativeBallMap n
    ∃ D : EMetricSpace incomingCapBall,
      (∀ a b,D.edist (f a) (f b)=finiteDeckDistance n T ρ a b) ∧
      (∀ a r,f '' {b | ρ a b<r}={y | D.edist (f a) y<r} ∧
        f '' {b | ρ a b≤r}={y | D.edist (f a) y≤r}) := by
  let I:=𝓘(ℝ,E4)
  let G:=incomingGlobalTensor x d S hn
  let ρ:=ambientIntrinsic I G univ
  let T:=incomingMetricDeck n 1
  let f:=incomingNativeBallMap n
  let : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace
  have zero : ∀ a b,ρ a b=0 ↔ a=b :=
    locallyCompactPhysicalIntrinsic_eq_zero_iff I G (incomingGlobalTensor_positive x d S hn)
      (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous
  have per : ∀ a,T^[n] a=a := by
    intro a
    rw [show T^[n]=incomingMetricDeck n (n:ℤ) from incomingMetricDeck_iterate n n]
    exact congrFun (incomingMetricDeck_order n hn) a
  have inv : ∀ k a b,ρ (T^[k] a) (T^[k] b)=ρ a b := by
    intro k a b
    have h:=actualIncomingDeck_intrinsic_image x d S hn (k:ℤ) univ a b
    have surj : Surjective (incomingMetricDeck n (k:ℤ)) := (incomingMetricDeck n (k:ℤ)).toHomeomorph.surjective
    dsimp only at h
    rw [Set.image_univ, surj.range_eq] at h
    simpa only [T,incomingMetricDeck_iterate] using h
  let δ:=finiteDeckDistance n T ρ
  have hz : ∀ a b,δ a b=0 ↔ f a=f b := by
    intro a b
    exact (finiteDeckDistance_zero_iff n hn T ρ zero a b).trans
      (actualIncomingBallProjection_fibre_fin n hn b a).symm
  have sy := finiteDeckDistance_symm n hn T per ρ (ambientIntrinsic_symm I G univ) inv
  have tr := finiteDeckDistance_triangle n hn T per ρ (ambientIntrinsic_triangle I G univ) inv
  have surj : Surjective f := incomingNativeBallMap_surjective n hn
  let D := metricOnFiberImage f surj δ hz sy tr
  have pull : ∀ a b,D.edist (f a) (f b)=finiteDeckDistance n T ρ a b :=
    metricOnFiberImage_pullback f surj δ hz sy tr
  refine ⟨D,pull,?_⟩
  apply attainedOrbit_projected_balls f surj n hn T ρ _ D pull
  intro j b
  simpa only [T,incomingMetricDeck_iterate] using incomingMetricDeck_cover n hn (j:ℤ) b
#print axioms originalIncomingOrbitEMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
