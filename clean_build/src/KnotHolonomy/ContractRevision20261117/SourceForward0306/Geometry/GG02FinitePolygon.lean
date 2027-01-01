import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02Waypoint
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry

def PuncturedEdge (c : Model 4) (r : ℝ) (x y : Model 4) : Prop :=
  ∀t∈Icc (0:ℝ) 1, nativeSegment x y t∈Metric.ball c r ∧
    normalProjection (nativeSegment x y t)≠0

def PuncturedPolygon (c : Model 4) (r : ℝ) (x : Model 4) : List (Model 4) → Model 4 → Prop
  | [],y => PuncturedEdge c r x y
  | w::ws,y => PuncturedEdge c r x w ∧ PuncturedPolygon c r w ws y

/-- Every finite list of interior polygon vertices can be perturbed, with
fixed endpoints, in the SAME full ball. Original internal vertices may lie
on the axis; no transverse hypothesis is imposed on them. -/
theorem exists_actual_finite_polygon_perturbation (c x y : Model 4) (r ε : ℝ)
    (ms : List (Model 4)) (hx : x∈Metric.ball c r) (hy : y∈Metric.ball c r)
    (hms : ∀m∈ms,m∈Metric.ball c r)
    (hx0 : normalProjection x≠0) (hy0 : normalProjection y≠0) (hε : 0<ε)
    (hempty : ms=[] → PuncturedEdge c r x y) :
    ∃ ws : List (Model 4), List.Forall₂ (fun w m => dist w m<ε ∧ w∈Metric.ball c r) ws ms ∧
      PuncturedPolygon c r x ws y := by
  induction ms generalizing x with
  | nil => exact ⟨[],List.Forall₂.nil,hempty rfl⟩
  | cons m ms ih =>
    obtain ⟨w,hw,hwb,hfirst,hsecond⟩ := exists_actual_ball_detour c x y m r ε hx hy
      (hms m (by simp)) hx0 hy0 hε
    have hw0 : normalProjection w≠0 := by
      simpa only [nativeSegment_terminal] using (hfirst 1 (by constructor <;> norm_num)).2
    obtain ⟨ws,hws,hpoly⟩ := ih w hwb
      (fun q hq => hms q (by simp [hq])) hw0 (fun _ => hsecond)
    exact ⟨w::ws,List.Forall₂.cons ⟨hw,hwb⟩ hws,hfirst,hpoly⟩

/-- Nonempty subdivision lists need no prior axis-avoidance condition at all. -/
theorem exists_actual_subdivided_polygon_perturbation (c x y : Model 4) (r ε : ℝ)
    (ms : List (Model 4)) (hx : x∈Metric.ball c r) (hy : y∈Metric.ball c r)
    (hms : ∀m∈ms,m∈Metric.ball c r)
    (hx0 : normalProjection x≠0) (hy0 : normalProjection y≠0) (hε : 0<ε) (hne : ms≠[]) :
    ∃ ws : List (Model 4), List.Forall₂ (fun w m => dist w m<ε ∧ w∈Metric.ball c r) ws ms ∧
      PuncturedPolygon c r x ws y :=
  exists_actual_finite_polygon_perturbation c x y r ε ms hx hy hms hx0 hy0 hε
    (fun h => False.elim (hne h))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.exists_actual_finite_polygon_perturbation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.exists_actual_subdivided_polygon_perturbation
