import P040DG11PositiveParametrization

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 1600
open Set Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry PD05
variable {X : Type} [TopologicalSpace X] [T2Space X]

private theorem ballRelativeMap_congr {W : Type} [TopologicalSpace W] (A : Set W)
    (f g : C(W,E4)) (same : f = g) (hf : MapsTo f A ({(0:E4)}ᶜ))
    (hg : MapsTo g A ({(0:E4)}ᶜ)) :
    integralRelativeHomologyMap 4 f hf = integralRelativeHomologyMap 4 g hg := by
  subst g
  rfl

/-- Positive chart readback on the actual open ball, prior to any native
cokernel comparison. The input is the literal excision inverse. -/
theorem ball_physical_parametrization
    (r : ℝ) (hr : 0 < r) (e : OpenPartialHomeomorph X E4) (p : X) (hp : p ∈ e.source)
    (f : C(ball (0:E4) r,X))
    (hf : MapsTo f ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({p}ᶜ))
    (inside : ∀ w, f w ∈ e.source)
    (L : E4 ≃L[ℝ] E4) (positive : 0 < LinearMap.det L.toLinearMap)
    (coordinates : ∀ w, e (f w) - e p = L w)
    (μ : integralLocalHomology 4 (0:E4)) :
    integralRelativeHomologyMap 4 f hf
      ((integralLocalHomologyNeighborhoodIso 4 (0:E4) (ball (0:E4) r)
        isOpen_ball (mem_ball_self hr)).inv.hom μ) =
      (actualPhysicalChartNormalizingIso 4 e p hp).inv.hom μ := by
  let J := integralLocalHomologyNeighborhoodIso 4 (0:E4) (ball (0:E4) r)
    isOpen_ball (mem_ball_self hr)
  let a := J.inv.hom μ
  have ha : J.hom.hom a = μ := ConcreteCategory.congr_hom J.inv_hom_id μ
  let e0 := recenteredLocalChart e p
  let q := chartAfter e0 f (fun w => ⟨inside w,trivial⟩)
  have qavoid : MapsTo q ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ) := by
    intro w hw he
    exact (hf hw) (e.injOn (inside w) hp (sub_eq_zero.mp he))
  let inc := neighborhoodPointComplement_mapsTo (0:E4) (ball (0:E4) r) (mem_ball_self hr)
  have same : q = (L:C(E4,E4)).comp (singularSubspaceInclusion (ball (0:E4) r)) := by
    apply ContinuousMap.ext
    intro w
    exact coordinates w
  have hcomp := integralRelativeHomologyMap_comp 4 (singularSubspaceInclusion (ball (0:E4) r))
    (L:C(E4,E4)) inc (linearPreservesPuncture L)
  have heq := ballRelativeMap_congr _ q _ same qavoid ((linearPreservesPuncture L).comp inc)
  have hq : integralRelativeHomologyMap 4 q qavoid a = μ := by
    calc
      _ = integralRelativeHomologyMap 4 ((L:C(E4,E4)).comp (singularSubspaceInclusion (ball (0:E4) r)))
          ((linearPreservesPuncture L).comp inc) a := LinearMap.congr_fun heq a
      _ = integralRelativeHomologyMap 4 (L:C(E4,E4)) (linearPreservesPuncture L) (J.hom.hom a) :=
        LinearMap.congr_fun hcomp a
      _ = μ := by
        rw [positive_linear_local_degree L positive 4 (by simp [E4])]
        exact ha
  have norm : physicalChartToZero 4 e p hp (integralRelativeHomologyMap 4 f hf a) = μ :=
    (physicalChart_map 4 e p hp _ f inside hf a).trans hq
  apply (actualPhysicalChartNormalizingIso 4 e p hp).toLinearEquiv.injective
  exact norm.trans (ConcreteCategory.congr_hom (actualPhysicalChartNormalizingIso 4 e p hp).inv_hom_id μ).symm

#print axioms ball_physical_parametrization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
