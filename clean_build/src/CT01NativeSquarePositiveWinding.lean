import CT01NativeSquareBoundaryLift
noncomputable section
set_option autoImplicit false
open Set Function
open scoped unitInterval
open CT01NativeSquareRadial CT01NativeSquarePerimeter CT01NativeSquareBoundaryLift
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusBoundaryLoop
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open DifferentialGeometry.Topology
namespace CT01NativeSquarePositiveWinding

private def normalizedBoundaryLoop : Path (1:Circle) 1 where
  toFun u := Circle.exp (boundaryRealLift u)
  continuous_toFun := Circle.exp.continuous.comp boundaryRealLift.continuous
  source' := by rw [boundaryRealLift.source,Circle.exp_zero]
  target' := by rw [boundaryRealLift.target,Circle.exp_two_pi]

private theorem loopClass_pointwise {X : Type} [TopologicalSpace X] {a b : X}
    (p : Path a a) (q : Path b b) (h : ∀ u, p u = q u) : loopClassZ p = loopClassZ q := by
  have e : a=b := by simpa using h 0
  subst b
  exact congrArg loopClassZ (Path.ext (funext h))

/-- Direct based homotopy through the actual real 0→2π lift. No appeal to
an unspecified winding orientation for the square model. -/
private theorem native_boundary_to_positive :
    normalizedBoundaryLoop.Homotopic positiveLoop := by
  let J := fun p : unitInterval × unitInterval =>
    Circle.exp ((1-p.1.val)*boundaryRealLift p.2 + p.1.val*(2*Real.pi*p.2.val))
  have c₁ : Continuous (fun p : unitInterval × unitInterval => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have c₂ : Continuous (fun p : unitInterval × unitInterval => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have cj : Continuous J := Circle.exp.continuous.comp
    (((continuous_const.sub c₁).mul (boundaryRealLift.continuous.comp continuous_snd)).add
      (c₁.mul (continuous_const.mul c₂)))
  refine ⟨{
    toFun := J
    continuous_toFun := cj
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro u
    change Circle.exp ((1-0)*boundaryRealLift u+0*(2*Real.pi*u.val)) =
      Circle.exp (boundaryRealLift u)
    simp
  · intro u
    change Circle.exp ((1-1)*boundaryRealLift u+1*(2*Real.pi*u.val)) =
      Circle.exp (2*Real.pi*u.val)
    simp
  · intro s u hu
    have e : u=0 ∨ u=1 := by simpa using hu
    rcases e with rfl | rfl
    · change Circle.exp ((1-s.val)*boundaryRealLift 0+s.val*(2*Real.pi*0)) = _
      rw [boundaryRealLift.source]
      simp [normalizedBoundaryLoop]
    · change Circle.exp ((1-s.val)*boundaryRealLift 1+s.val*(2*Real.pi*1)) = _
      rw [boundaryRealLift.target]
      have h : (1-s.val)*(2*Real.pi)+s.val*(2*Real.pi*1)=2*Real.pi := by ring
      rw [h,Circle.exp_two_pi]
      exact normalizedBoundaryLoop.target.symm

/-- Integer H₁ of the exact normalized native connecting-boundary loop is
the literal counterclockwise unit loop; hence the local square class is
not a zero or a nonunit multiple of the oriented coordinate generator. -/
theorem actual_native_square_boundary_positive_class :
    loopClassZ ((squareBoundaryLoopZ center center_interior).map normalizedPuncturedSquareClock.continuous) =
      loopClassZ positiveLoop := by
  have h := loopClass_pointwise
    ((squareBoundaryLoopZ center center_interior).map normalizedPuncturedSquareClock.continuous)
    normalizedBoundaryLoop actual_native_square_boundary_lift
  exact h.trans (loopClassZ_homotopic native_boundary_to_positive)

theorem native_square_connecting_unit_orientation :
    integralSingularHomologyMap 1 normalizedPuncturedSquareClock
      (integralRelativeConnecting 1 ({CT01NativeSquareRadial.center}:Set SquareZ)ᶜ
        (squareRelative2ClassZ center center_interior)) = loopClassZ positiveLoop := by
  rw [squareRelative2ClassZ_connecting_loop]
  exact (loopClassZ_map normalizedPuncturedSquareClock
    (squareBoundaryLoopZ center center_interior)).trans actual_native_square_boundary_positive_class

theorem native_square_connecting_degree_one :
    circleH1CoordinatesZ (integralSingularHomologyMap 1 normalizedPuncturedSquareClock
      (integralRelativeConnecting 1 ({CT01NativeSquareRadial.center}:Set SquareZ)ᶜ
        (squareRelative2ClassZ center center_interior))) = 1 := by
  rw [native_square_connecting_unit_orientation, circleH1CoordinatesZ_positive]

#print axioms native_square_connecting_degree_one
#print axioms actual_native_square_boundary_positive_class
#print axioms native_square_connecting_unit_orientation
#check circleH1CoordinatesZ_positive
end CT01NativeSquarePositiveWinding
