import KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldCoordinates

/-! The actual tangent-field coordinate transition on retained regular
charts. The derivative is the derivative of the same original chart change. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldTransition
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open BoundaryI01Atlas BoundaryActualCoreRecovery BoundaryVectorFieldCoordinates

abbrev E3 := BoundaryI01Atlas.E3

theorem chartVector_transition (K : Representative) (a b : Complement K)
    (X : VectorField (n := 3) (M := Complement K)) (x : E3)
    (hx : x ∈ (regularRegularPartial K a b).source) :
    chartVector b X (regularRegularPartial K a b x) =
      fderiv ℝ (regularRegularPartial K a b) x (chartVector a X x) := by
  have hxa : x ∈ (regularChart K a).target := hx.1
  have hxb : (regularChart K a).symm x ∈ (regularChart K b).source := hx.2
  let z : TangentBundle 𝓘(ℝ,E3) E3 :=
    ⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (chartVector a X x)⟩
  have hr : tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart K a).symm z =
      fieldTotal K X ((regularChart K a).symm x) := by
    have h := fieldTotal_reconstruct K a ((regularChart K a).symm x) X
      ((regularChart K a).map_target hxa)
    have hi : regularChart K a ((regularChart K a).symm x) = x :=
      (regularChart K a).right_inv hxa
    rw [hi] at h
    exact h
  have ha : MDifferentiableAt 𝓘(ℝ,E3) (𝓡 3) (regularChart K a).symm x :=
    ((regularChartPartial K a).contMDiffOn_invFun.contMDiffAt
      ((regularChart K a).open_target.mem_nhds hxa)).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt (𝓡 3) 𝓘(ℝ,E3) (regularChart K b)
      ((regularChart K a).symm x) :=
    ((regularChartPartial K b).contMDiffOn_toFun.contMDiffAt
      ((regularChart K b).open_source.mem_nhds hxb)).mdifferentiableAt (by simp)
  have hc := tangentMap_comp_at (I := 𝓘(ℝ,E3)) (I' := 𝓡 3) (I'' := 𝓘(ℝ,E3))
    (f := (regularChart K a).symm) (g := regularChart K b) z hb ha
  rw [hr] at hc
  have he := congrArg (fun w : TangentBundle 𝓘(ℝ,E3) E3 =>
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) w.proj) w.2) hc
  dsimp only [tangentMap,z] at he
  rw [mfderiv_eq_fderiv] at he
  change fderiv ℝ (regularRegularPartial K a b) x (chartVector a X x) =
    chartForward K b (fieldTotal K X ((regularChart K a).symm x)) at he
  rw [← chartVector_at K b ((regularChart K a).symm x) X hxb] at he
  exact he.symm

theorem chartVector_transition_eventually (K : Representative) (a b : Complement K)
    (X : VectorField (n := 3) (M := Complement K)) (x : E3)
    (hx : x ∈ (regularRegularPartial K a b).source) :
    (fun y => chartVector b X (regularRegularPartial K a b y)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (regularRegularPartial K a b) y (chartVector a X y)) := by
  filter_upwards [(regularRegularPartial K a b).open_source.mem_nhds hx] with y hy
  exact chartVector_transition K a b X y hy

#print axioms chartVector_transition

end KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldTransition
