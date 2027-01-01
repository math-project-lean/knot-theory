import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06InteriorTranslatedLiteralFour
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06BoundedBoundaryCubeChart
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
def clamped4 : C(V 4,V 4) := ⟨fun y => WithLp.toLp 2 (fun i => unitClamp (y i)),by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi;intro i;unfold unitClamp;fun_prop⟩
def clampMix (t : I) (w : V 4) : V 4 := w + (t:ℝ) • (clamped4 w - w)
theorem wallClamp_fixed_axis (s : I) (z : wall) : ∃ i : Fin 4,(clampMix s z.val i = -1 ∨ clampMix s z.val i = 1) := by
  obtain ⟨i,hi⟩ := z.property
  have eq : clampMix s z.val i = z.val i := by
    change z.val i + (s:ℝ)*(unitClamp (z.val i) - z.val i) = z.val i
    rcases hi with h|h <;> rw [h] <;> norm_num [unitClamp]
  exact ⟨i,eq ▸ hi⟩
theorem clampMix_wall_avoids (p : V 4) (hp : ∀ i,|p i|<1) (s : I) (z : wall) : clampMix s z.val - p ≠ 0 := by
  intro h;have eq := sub_eq_zero.mp h
  obtain ⟨i,hh⟩ := wallClamp_fixed_axis s z
  rw [eq] at hh
  have hi := hp i
  rcases hh with hh|hh <;> rw [hh] at hi <;> norm_num at hi
def centeredClamp (p : V 4) : C(V 4,V 4) := (offsetInCube p).comp clamped4
theorem clampMix_at_zero (w : V 4) : clampMix 0 w = w := by simp [clampMix]
theorem clampMix_at_one (w : V 4) : clampMix 1 w = clamped4 w := by simp [clampMix]
theorem centeredClamp_avoids (p : V 4) (hp : ∀ i,|p i|<1) : MapsTo (centeredClamp p) wall ({(0:V 4)}ᶜ) := by
  intro z hz;change clamped4 z - p ≠ 0
  simpa only [clampMix_at_one] using clampMix_wall_avoids p hp 1 ⟨z,hz⟩
def wallClampHomotopy (p : V 4) (hp : ∀ i,|p i|<1) :
    (singularPairRestriction (offsetInCube p) (offsetInCube_avoids p hp)).Homotopy (singularPairRestriction (centeredClamp p) (centeredClamp_avoids p hp)) where
  toFun st := ⟨clampMix st.1 st.2.val - p,clampMix_wall_avoids p hp st.1 st.2⟩
  continuous_toFun := by unfold clampMix;fun_prop
  map_zero_left z := Subtype.ext (congrArg (fun w => w-p) (clampMix_at_zero z.val))
  map_one_left z := Subtype.ext (congrArg (fun w => w-p) (clampMix_at_one z.val))
theorem actualClamp_literalFourClass (p : V 4) (hp : ∀ i,|p i|<1) :
    integralRelativeHomologyMap 4 (centeredClamp p) (centeredClamp_avoids p hp) wallCubeClass = literalFourClass := by
  letI : Subsingleton (integralSingularHomology (3+1) (V 4)) := integralSingularHomology_subsingleton_of_contractible _ (Nat.succ_ne_zero 3) (V 4)
  have h := integralRelativeHomologyMap_eq_of_restriction_homotopic 3 _ _ _ _ _ _ ⟨wallClampHomotopy p hp⟩
  exact (LinearMap.congr_fun h wallCubeClass).symm.trans (literalFour_at_every_interior_point p hp)
#print axioms actualClamp_literalFourClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
