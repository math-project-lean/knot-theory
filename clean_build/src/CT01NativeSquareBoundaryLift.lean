import CT01NativeSquarePerimeter
noncomputable section
set_option autoImplicit false
open Set Function
open CT01NativeSquareRadial CT01NativeSquarePerimeter
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusBoundaryLoop
namespace CT01NativeSquareBoundaryLift
theorem center_interior : squareInteriorZ center := by
  change (1/2:ℝ) ∈ Ioo 0 1 ∧ (1/2:ℝ) ∈ Ioo 0 1
  constructor <;> constructor <;> norm_num

private def line (a b : ℝ) : Path a b where
  toFun u := a+(b-a)*u.val
  continuous_toFun := continuous_const.add (continuous_const.mul continuous_subtype_val)
  source' := by change a+(b-a)*0=a; ring
  target' := by change a+(b-a)*1=b; ring

private theorem normalized_on_perimeter (z : puncture) (hz : z.val ∈ sides) :
    normalizedPuncturedSquareClock z = perimeter ⟨z.val,hz⟩ :=
  congrArg perimeter (Subtype.ext (radialPoint_fixes_sides z hz))

/-- Real lift of the exact RIGHT-ASSOCIATED native boundary path,
lower/right/reversed upper/reversed left. Its terminal angle is 2π. -/
def boundaryRealLift : Path (0:ℝ) (2*Real.pi) :=
  (line 0 (Real.pi/2)).trans ((line (Real.pi/2) Real.pi).trans
    ((line Real.pi (3*Real.pi/2)).trans (line (3*Real.pi/2) (2*Real.pi))))

private theorem trans_read {X : Type} [TopologicalSpace X] {a b c : X}
    {r s t : ℝ} (p : Path a b) (q : Path b c) (u : Path r s) (v : Path s t)
    (F : X → Circle) (h₁ : ∀ z, F (p z)=Circle.exp (u z))
    (h₂ : ∀ z, F (q z)=Circle.exp (v z)) :
    ∀ z, F ((p.trans q) z) = Circle.exp ((u.trans v) z) := by
  intro z
  by_cases hz : z.val ≤ (1:ℝ) / 2
  · simp only [Path.trans_apply,dite_eq_left hz]
    exact h₁ _
  · simp only [Path.trans_apply,dite_eq_right hz]
    exact h₂ _

theorem actual_native_square_boundary_lift :
    ∀ u : unitInterval,
      normalizedPuncturedSquareClock (squareBoundaryLoopZ center center_interior u) =
      Circle.exp (boundaryRealLift u) := by
  let B := squareHorizontalPathZ center center_interior false
  let R := squareVerticalPathZ center center_interior true
  let T := (squareHorizontalPathZ center center_interior true).symm
  let L := (squareVerticalPathZ center center_interior false).symm
  let B' := line 0 (Real.pi/2)
  let R' := line (Real.pi/2) Real.pi
  let T' := line Real.pi (3*Real.pi/2)
  let L' := line (3*Real.pi/2) (2*Real.pi)
  have hb (u : unitInterval) : normalizedPuncturedSquareClock (B u) = Circle.exp (B' u) := by
    have h : (B u).val ∈ sides := Or.inr (Or.inr (Or.inl rfl))
    rw [normalized_on_perimeter _ h,perimeter_bottom _ rfl]
    apply congrArg Circle.exp
    change (Real.pi/2)*u.val = (0:ℝ)+(Real.pi/2-0)*u.val
    ring
  have hr (u : unitInterval) : normalizedPuncturedSquareClock (R u) = Circle.exp (R' u) := by
    have h : (R u).val ∈ sides := Or.inr (Or.inl rfl)
    rw [normalized_on_perimeter _ h,perimeter_right _ rfl]
    apply congrArg Circle.exp
    change Real.pi/2+(Real.pi/2)*u.val = Real.pi/2+(Real.pi-Real.pi/2)*u.val
    ring
  have ht (u : unitInterval) : normalizedPuncturedSquareClock (T u) = Circle.exp (T' u) := by
    have h : (T u).val ∈ sides := Or.inr (Or.inr (Or.inr rfl))
    rw [normalized_on_perimeter _ h,perimeter_top _ rfl]
    apply congrArg Circle.exp
    change Real.pi+(Real.pi/2)*(1-(1-u.val)) = Real.pi+(3*Real.pi/2-Real.pi)*u.val
    ring
  have hl (u : unitInterval) : normalizedPuncturedSquareClock (L u) = Circle.exp (L' u) := by
    have h : (L u).val ∈ sides := Or.inl rfl
    rw [normalized_on_perimeter _ h,perimeter_left _ rfl]
    apply congrArg Circle.exp
    change 3*Real.pi/2+(Real.pi/2)*(1-(1-u.val)) = 3*Real.pi/2+(2*Real.pi-3*Real.pi/2)*u.val
    ring
  exact trans_read B (R.trans (T.trans L)) B' (R'.trans (T'.trans L')) _
    hb (trans_read R (T.trans L) R' (T'.trans L') _ hr (trans_read T L T' L' _ ht hl))

#print Path.Homotopy
#check squareRelative2ClassZ_connecting_loop
#check DifferentialGeometry.Topology.integralRelativeOpenExcisionIso_hom
#check DifferentialGeometry.Topology.integralRelativeHomologyMap
#print axioms actual_native_square_boundary_lift
end CT01NativeSquareBoundaryLift
