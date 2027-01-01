import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06WallCubeIsOriginalPositiveFour
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05CenteredGermLocalDegree
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
def offsetInCube (p : V 4) : C(V 4,V 4) := ⟨fun y => y-p,by fun_prop⟩
theorem avoidShiftedWall (p : V 4) (hp : ∀ i,|p i| < 1) (s : I) (z : wall) : z.val - (s:ℝ) • p ≠ 0 := by
  intro h
  have eq := sub_eq_zero.mp h
  obtain ⟨i,hi⟩ := z.property
  have eqi : z.val i = (s:ℝ)*p i := congrArg (fun v : V 4 => v i) eq
  have small : |(s:ℝ)*p i| < 1 := by
    rw [abs_mul,abs_of_nonneg s.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) s.property.2) (hp i)
  rw [←eqi] at small;rcases hi with hh|hh <;> rw [hh] at small <;> norm_num at small
theorem offsetInCube_avoids (p : V 4) (hp : ∀ i,|p i|<1) : MapsTo (offsetInCube p) wall ({(0:V 4)}ᶜ) := by
  intro z hz;change z - p ≠ 0
  simpa using avoidShiftedWall p hp 1 ⟨z,hz⟩
def offsetInCubeHomotopy (p : V 4) (hp : ∀ i,|p i|<1) :
    (singularPairRestriction (ContinuousMap.id (V 4)) wallAvoidsCenter).Homotopy (singularPairRestriction (offsetInCube p) (offsetInCube_avoids p hp)) where
  toFun st := ⟨st.2.val - (st.1:ℝ) • p,avoidShiftedWall p hp st.1 st.2⟩
  continuous_toFun := by fun_prop
  map_zero_left z := Subtype.ext (by change z.val - (0:ℝ) • p = z.val;simp)
  map_one_left z := Subtype.ext (by change z.val - (1:ℝ) • p = z.val-p;simp)
theorem literalFour_at_every_interior_point (p : V 4) (hp : ∀ i,|p i|<1) :
    integralRelativeHomologyMap 4 (offsetInCube p) (offsetInCube_avoids p hp) wallCubeClass = literalFourClass := by
  letI : Subsingleton (integralSingularHomology (3+1) (V 4)) := integralSingularHomology_subsingleton_of_contractible _ (Nat.succ_ne_zero 3) (V 4)
  have h := integralRelativeHomologyMap_eq_of_restriction_homotopic 3 _ _ _ _ _ _ ⟨offsetInCubeHomotopy p hp⟩
  exact (LinearMap.congr_fun h wallCubeClass).symm.trans wallCube_is_literalPositive
#print axioms literalFour_at_every_interior_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
