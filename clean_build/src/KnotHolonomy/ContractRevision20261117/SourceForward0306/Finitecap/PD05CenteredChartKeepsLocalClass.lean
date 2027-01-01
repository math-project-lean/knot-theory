import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05CenteredGermLocalDegree
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05

theorem local_targetPoint_cast {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (n : ℕ) (U : Set X) (f : C(X,E)) {a b : E} (hab : a = b)
    (fa : MapsTo f U ({a}ᶜ)) (fb : MapsTo f U ({b}ᶜ)) (x : integralRelativeHomology n U) :
    (eqToHom (congrArg (integralLocalHomology n) hab)).hom (integralRelativeHomologyMap n f fa x) =
      integralRelativeHomologyMap n f fb x := by
  subst b
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A genuine centered local chart germ of positive Jacobian acts as the identity
on the original integral local homology in the ambient dimension. Hence it
fixes the original cube, not just an abstract sign chosen for a line. -/
theorem centered_positive_chart_local_degree (e : OpenPartialHomeomorph E E)
    (h0 : (0:E) ∈ e.source) (fix : e 0 = 0) (A : E ≃L[ℝ] E)
    (der : HasFDerivAt e A.toContinuousLinearMap (0:E)) (det : 0 < LinearMap.det A.toLinearMap)
    (n : ℕ) (dim : Module.finrank ℝ E = n+1) :
    (eqToHom (congrArg (integralLocalHomology (n+1)) fix)).hom.comp
      (integralLocalHomologyOpenPartialHomeomorphIso (n+1) e 0 h0).hom.hom = LinearMap.id := by
  obtain ⟨R,hR,hRall⟩ := exists_transitionLinearization_radius A e fix der
  obtain ⟨s,hs,ss⟩ := Metric.isOpen_iff.mp e.open_source 0 h0
  let r := min R s
  have hr : 0 < r := lt_min hR hs
  have sub : ball (0:E) r ⊆ e.source := (ball_subset_ball (min_le_right _ _)).trans ss
  have aa (x:E) (hx : ‖x‖ ≤ r) (hnx : x ≠ 0) (t : I) :
      transitionLinearBlend A e t x ≠ 0 := hRall x (hx.trans (min_le_left _ _)) hnx t
  let nc := integralLocalHomologyNeighborhoodIso (n+1) (0:E) (ball (0:E) r) isOpen_ball (mem_ball_self hr)
  let c := integralLocalHomologyOpenPartialHomeomorphIso (n+1) e (0:E) h0
  have step :
      c.hom.hom.comp nc.hom.hom =
        integralRelativeHomologyMap (n+1) (chartOnBall e r sub)
          (show MapsTo (chartOnBall e r sub)
            ({(⟨(0:E),mem_ball_self hr⟩ : ball (0:E) r)}ᶜ) ({e 0}ᶜ) from
            fun x hx h => hx (Subtype.ext (e.injOn (sub x.property) h0 h))) :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      (n+1) e 0 (ball 0 r) isOpen_ball (mem_ball_self hr) sub
  have dl :
      integralRelativeHomologyMap (n+1) (derivativeOnBall A r) (derivativeOnBall_avoids A r hr) =
        nc.hom.hom := by
    calc
      _ = (integralRelativeHomologyMap (n+1) (A : C(E,E)) (linearPreservesPuncture A)).comp
          nc.hom.hom := integralRelativeHomologyMap_comp (n+1) _ _
          (neighborhoodPointComplement_mapsTo 0 (ball (0:E) r) (mem_ball_self hr))
          (linearPreservesPuncture A)
      _ = nc.hom.hom := by rw [positive_linear_local_degree A det (n+1) dim,LinearMap.id_comp]
  apply LinearMap.ext
  intro y
  obtain ⟨x,hx⟩ := nc.toLinearEquiv.surjective y
  change nc.hom.hom x = y at hx
  rw [←hx]
  change (eqToHom (congrArg (integralLocalHomology (n+1)) fix)).hom (c.hom.hom (nc.hom.hom x)) =
    nc.hom.hom x
  calc
    _ = integralRelativeHomologyMap (n+1) (chartOnBall e r sub)
        (chartOnBall_avoids e h0 fix r hr sub) x := by
      exact (congrArg (eqToHom (congrArg (integralLocalHomology (n+1)) fix)).hom
        (LinearMap.congr_fun step x)).trans (local_targetPoint_cast _ _ _ fix _ _ x)
    _ = nc.hom.hom x := LinearMap.congr_fun
      ((centeredGerm_onBall_localMap e A h0 fix r hr sub n aa).trans dl) x

#print axioms centered_positive_chart_local_degree
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
