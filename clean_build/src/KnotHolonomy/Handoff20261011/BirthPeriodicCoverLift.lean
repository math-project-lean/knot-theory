import KnotHolonomy.Handoff20261011.BirthPeripheralTorusLift

/-!
# Periods of an actual covering lift from linear coordinates

A specified point is fixed by the genuine projected straight return path.
Path lifting first identifies the two endpoint values.  Uniqueness of lifts
on the connected linear source then proves the period everywhere.  No
periodicity of the desired lift is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Topology Function

namespace KnotHolonomy.Handoff20261011.BirthPeriodicCoverLift

variable {V X T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [TopologicalSpace T]

/-- The actual straight segment projected to a return loop, with its endpoint equality. -/
def straightPeriodClass (f : C(V, X)) (d : V) (hd : f d = f 0) :
    FundamentalGroup X (f 0) :=
  ((Path.Homotopic.Quotient.mk (Path.segment 0 d)).map f).cast rfl hd.symm

/-- The fixed-point condition identifies the endpoints of the supplied genuine lift. -/
theorem lift_endpoint_eq_of_straight_monodromy_fixed
    {projection : T → X} (hp : IsCoveringMap projection)
    (f : C(V, X)) (Q : C(V, T)) (hQ : projection ∘ Q = f)
    (d : V) (hd : f d = f 0)
    (hfix : hp.monodromy (straightPeriodClass f d hd)
      (⟨Q 0, congrFun hQ 0⟩ : projection ⁻¹' {f 0}) =
      (⟨Q 0, congrFun hQ 0⟩ : projection ⁻¹' {f 0})) :
    Q d = Q 0 := by
  let ex : projection ⁻¹' {f 0} := ⟨Q 0, congrFun hQ 0⟩
  let ey : projection ⁻¹' {f 0} := ⟨Q d, (congrFun hQ d).trans hd⟩
  have hpath := hp.monodromy_eq_of_map_eq
    (γ := straightPeriodClass f d hd) (ex := ex) (ey := ey)
    ((Path.Homotopic.Quotient.mk (Path.segment 0 d)).map Q) (by
      simp only [straightPeriodClass, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      apply congrArg Path.Homotopic.Quotient.mk
      apply Path.ext
      funext t
      exact congrFun hQ (Path.segment 0 d t))
  exact congrArg Subtype.val (hpath.symm.trans hfix)

/-- A genuine fixed return loop forces the same period on the whole covering lift. -/
theorem covering_lift_periodic_of_straight_monodromy_fixed
    {projection : T → X} (hp : IsCoveringMap projection)
    (f : C(V, X)) (Q : C(V, T)) (hQ : projection ∘ Q = f)
    (d : V) (hperiod : Function.Periodic f d)
    (hfix : hp.monodromy
      (straightPeriodClass f d (by simpa only [zero_add] using hperiod 0))
      (⟨Q 0, congrFun hQ 0⟩ : projection ⁻¹' {f 0}) =
      (⟨Q 0, congrFun hQ 0⟩ : projection ⁻¹' {f 0})) :
    Function.Periodic Q d := by
  have hend := lift_endpoint_eq_of_straight_monodromy_fixed hp f Q hQ d
    (by simpa only [zero_add] using hperiod 0) hfix
  have he : (fun w => Q (w + d)) = (fun w => Q w) :=
    hp.eq_of_comp_eq (Q.continuous.comp (continuous_id.add continuous_const)) Q.continuous
      (by
        funext w
        change projection (Q (w + d)) = projection (Q w)
        calc
          projection (Q (w + d)) = f (w + d) := congrFun hQ (w + d)
          _ = f w := hperiod w
          _ = projection (Q w) := (congrFun hQ w).symm)
      0 (by simpa only [zero_add] using hend)
  exact congrFun he

end KnotHolonomy.Handoff20261011.BirthPeriodicCoverLift
