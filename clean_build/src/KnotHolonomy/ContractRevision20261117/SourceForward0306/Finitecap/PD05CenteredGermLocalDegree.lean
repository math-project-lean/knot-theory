import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05LocalGermLinearBlend
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PositiveLinearLocalDegree
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (e : OpenPartialHomeomorph E E) (A : E ≃L[ℝ] E)
variable (h0 : (0:E) ∈ e.source) (fix : e 0 = 0)
variable (r : ℝ) (hr : 0 < r) (sub : ball (0:E) r ⊆ e.source)
local notation "U" => ball (0:E) r
local notation "z" => (⟨(0:E),mem_ball_self hr⟩ : (U))
local notation "B" => ({z} : Set (U))ᶜ
local notation "T" => ({(0:E)} : Set E)ᶜ

def chartOnBall : C(U,E) := ⟨fun x => e x,e.continuousOn.mono sub |>.domRestrict⟩

def derivativeOnBall : C(U,E) := (A : C(E,E)).comp (singularSubspaceInclusion (U))

include h0 fix in
theorem chartOnBall_avoids : MapsTo (chartOnBall e r sub) (B) (T) := by
  intro x hx h
  apply hx
  apply Subtype.ext
  exact e.injOn (sub x.property) h0 (h.trans fix.symm)

theorem derivativeOnBall_avoids : MapsTo (derivativeOnBall A r) (B) (T) := by
  intro x hx h
  exact hx (Subtype.ext (A.injective (h.trans A.map_zero.symm)))

def centeredPuncturedLinearHomotopy
    (avoid : ∀ w:E, ‖w‖ ≤ r → w ≠ 0 → ∀ s:I, transitionLinearBlend A e s w ≠ 0) :
    (singularPairRestriction (derivativeOnBall A r) (derivativeOnBall_avoids A r hr)).Homotopy
    (singularPairRestriction (chartOnBall e r sub) (chartOnBall_avoids e h0 fix r hr sub)) where
  toFun p := ⟨transitionLinearBlend A e p.1 p.2.val.val,
    avoid p.2.val.val (le_of_lt (by
      have hx : dist p.2.val.val (0:E) < r := p.2.val.property
      rwa [dist_zero_right] at hx))
      (fun h => p.2.property (Subtype.ext h)) p.1⟩
  continuous_toFun := by
    have hS : Continuous (fun p : I × ↥(B) => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hX : Continuous (fun p : I × ↥(B) => p.2.val) := continuous_subtype_val.comp continuous_snd
    have hL : Continuous (fun p : I × ↥(B) => A p.2.val.val) :=
      A.continuous.comp (continuous_subtype_val.comp hX)
    have hF : Continuous (fun p : I × ↥(B) => e p.2.val.val) :=
      (chartOnBall e r sub).continuous.comp hX
    exact (hL.add (hS.smul (hF.sub hL))).subtype_mk _
  map_zero_left x := Subtype.ext (transitionLinearBlend_zero A e x.val.val)
  map_one_left x := Subtype.ext (transitionLinearBlend_one A e x.val.val)

include h0 fix in
theorem centeredGerm_onBall_localMap (n : ℕ)
    (avoid : ∀ w:E, ‖w‖ ≤ r → w ≠ 0 → ∀ s:I, transitionLinearBlend A e s w ≠ 0) :
    integralRelativeHomologyMap (n+1) (chartOnBall e r sub) (chartOnBall_avoids e h0 fix r hr sub) =
    integralRelativeHomologyMap (n+1) (derivativeOnBall A r) (derivativeOnBall_avoids A r hr) := by
  letI : Subsingleton (integralSingularHomology (n+1) E) :=
    integralSingularHomology_subsingleton_of_contractible _ (Nat.succ_ne_zero n) E
  exact (integralRelativeHomologyMap_eq_of_restriction_homotopic n _ _ _ _ _ _
    ⟨centeredPuncturedLinearHomotopy e A h0 fix r hr sub avoid⟩).symm

#print axioms centeredGerm_onBall_localMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
