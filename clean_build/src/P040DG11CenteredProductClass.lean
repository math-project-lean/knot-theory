import P040DG11IndependentSurfaceProduct

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap PD04 PD05 P040SigmaModel

theorem chartPointClass_recentered_of_parameter
    {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (dimension : Module.finrank ℝ E = k)
    (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source)
    (f : C(E,X)) (hf : MapsTo f ({(0:E)}ᶜ) ({p}ᶜ))
    (U : Set E) (Uopen : IsOpen U) (zU : (0:E) ∈ U)
    (inside : ∀ v ∈ U, f v ∈ e.source)
    (L : E ≃L[ℝ] E) (positive : 0 < LinearMap.det L.toLinearMap)
    (coordinates : ∀ v ∈ U, e (f v) - e p = L v)
    (μ : integralLocalHomology k (0:E)) :
    chartPointClass k (recenteredLocalChart e p) p (recenteredLocalChart_mem e p hp) μ =
      chartPointClass k e p hp μ := by
  have h := positive_parametrization_rational_at k dimension e p hp f hf U Uopen zU
    inside L positive coordinates μ
  have hc := positive_parametrization_rational_at k dimension (recenteredLocalChart e p) p
    (recenteredLocalChart_mem e p hp) f hf U Uopen zU (fun v hv => ⟨inside v hv,trivial⟩)
    L positive (fun v hv => by
      change e (f v) - e p - (e p - e p) = L v
      rw [sub_self,sub_zero]
      exact coordinates v hv) μ
  exact hc.symm.trans h

variable {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
variable (e : OpenPartialHomeomorph X (V 2)) (p : X) (hp : p ∈ e.source)
variable (f : OpenPartialHomeomorph Y (V 2)) (q : Y) (hq : q ∈ f.source)

theorem localSurfaceProductClass_centered :
    chartPointClass 4 (recenteredLocalChart (localSurfaceProductChart e f) (p,q)) (p,q)
      (recenteredLocalChart_mem _ _ (localSurfaceProductChart_mem e p hp f q hq)) literalFourClass =
      chartPointClass 4 (localSurfaceProductChart e f) (p,q)
        (localSurfaceProductChart_mem e p hp f q hq) literalFourClass := by
  obtain ⟨U,ho,h0,hu⟩ := normalBox_coordinate_window
  apply chartPointClass_recentered_of_parameter 4 (by simp [V])
    (localSurfaceProductChart e f) (p,q) (localSurfaceProductChart_mem e p hp f q hq)
    (localSurfaceProductParam e p hp f q hq) (localSurfaceProductParam_avoids e p hp f q hq)
    U ho h0 (fun v _ => localSurfaceProductParam_inside e p hp f q hq v)
    (baseProductFourLinear (localPlaneRadius e p hp) (localPlaneRadius f q hq)
      (localPlaneRadius_pos e p hp) (localPlaneRadius_pos f q hq))
    (baseProductFourLinear_det_pos _ _ (localPlaneRadius_pos e p hp) (localPlaneRadius_pos f q hq))
    (fun v hv => localSurfaceProductParam_coordinates e p hp f q hq v (hu v hv).1 (hu v hv).2)

#print axioms localSurfaceProductClass_centered
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
