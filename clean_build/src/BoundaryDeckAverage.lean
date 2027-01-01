import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCore

/-! First receiver of the P003 actual (0,1)-pair in the E07 direction.
The producer below uses exactly the product transport of P003; it does not
coerce the tangential covector into a colour. No claim of density or L² yet. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261125.P003.P038BoundaryDeckFixed
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)

local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side
local notation "F" => BoundaryActualTransport.Fiber

/-- Inverse transport is evaluated at the transported point, as in the
historical nativeTensorAverage. For the full chart the covector uses the
actual inverse derivative, by BoundaryActualTransport.pairTransport_covector. -/
def pairAverage (i : (A).Chart) (f : (A).Model → F) (x : (A).Model) : F := by
  letI : NeZero ((A).order i) := ⟨Nat.ne_of_gt ((A).order_pos i)⟩
  exact ((A).order i : ℝ)⁻¹ • ∑ g : ZMod ((A).order i),
    (T).deck i (-g) ((A).deck i g x) (f ((A).deck i g x))

theorem inverseSummand_eq_core (u0 : BoundaryActualCore.Core S hS side) (i : (A).Chart)
    (g : ZMod ((A).order i)) (x : (A).Model) (hx : x ∈ (A).domain i) :
    (T).deck i (-g) ((A).deck i g x) (u0.val i ((A).deck i g x)) = u0.val i x := by
  have hh := BoundaryActualCore.deck u0 i (-g) ((A).deck i g x) ((A).deck_mem i g x hx)
  rw [← (A).deck_add i (-g) g x hx, neg_add_cancel, (A).deck_zero i x hx] at hh
  exact hh.symm

theorem pairAverage_core (u0 : BoundaryActualCore.Core S hS side) (i : (A).Chart)
    (x : (A).Model) (hx : x ∈ (A).domain i) :
    pairAverage S hS side i (u0.val i) x = u0.val i x := by
  letI : NeZero ((A).order i) := ⟨Nat.ne_of_gt ((A).order_pos i)⟩
  have hn : ((A).order i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((A).order_pos i))
  have hh : ∀ g : ZMod ((A).order i),
      (T).deck i (-g) ((A).deck i g x) (u0.val i ((A).deck i g x)) = u0.val i x :=
    fun g => inverseSummand_eq_core S hS side u0 i g x hx
  unfold pairAverage
  simp only [hh,Finset.sum_const,
    Finset.card_univ,ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]

#print axioms inverseSummand_eq_core
#print axioms pairAverage_core
end KnotHolonomy.ContractRevision20261125.P003.P038BoundaryDeckFixed


/-! The E07 algebraic transport on the actual boundary 0+1 slot, general
local candidate (not assumed invariant). No measure, support, or L2 assertions. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261125.P003.P038BoundaryDeckEquivariant
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SU2HilbertTrace CompatibleCover BoundaryI01Atlas BoundaryActualTransport
open P038BoundaryDeckFixed

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)

local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side
local notation "F" => BoundaryActualTransport.Fiber

def fullPair (g : ZMod n) : F →L[ℝ] F :=
  BoundaryActualTransport.pairTransport
    (gaugeIsometry (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' g)))
    (fullDeck n hS.metric.1.ne' g)

theorem fullPair_add (g h : ZMod n) (z : F) :
    fullPair S hS side (g+h) z = fullPair S hS side g (fullPair S hS side h z) := by
  apply Prod.ext
  · change gaugeLinear (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' (g+h))) z.1 =
      gaugeLinear (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' g))
        (gaugeLinear (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' h)) z.1)
    rw [deckRoot_add,deckGauge_mul,gaugeLinear_mul]
  · apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := (fullDeck n hS.metric.1.ne' (g+h)).surjective w
    dsimp only [fullPair]
    rw [pairTransport_covector_pullback,fullDeck_add n hS.metric.1.ne' g h v,
      pairTransport_covector_pullback,pairTransport_covector_pullback]
    simp only [gaugeIsometry_apply,deckRoot_add,deckGauge_mul,gaugeLinear_mul]

theorem transport_deck_add (i : (A).Chart) (g h : ZMod ((A).order i))
    (x : (A).Model) (z : F) :
    (T).deck i (g+h) x z = (T).deck i g ((A).deck i h x) ((T).deck i h x z) := by
  cases i with
  | inl c => exact fullPair_add S hS side g h z
  | inr p => rfl

theorem pairAverage_deck (i : (A).Chart) (f : (A).Model → F)
    (h : ZMod ((A).order i)) (x : (A).Model) (hx : x ∈ (A).domain i) :
    pairAverage S hS side i f ((A).deck i h x) =
      (T).deck i h x (pairAverage S hS side i f x) := by
  letI : NeZero ((A).order i) := ⟨Nat.ne_of_gt ((A).order_pos i)⟩
  have hs : (∑ g : ZMod ((A).order i),
      (T).deck i (-g) ((A).deck i g ((A).deck i h x)) (f ((A).deck i g ((A).deck i h x)))) =
      ∑ k : ZMod ((A).order i), (T).deck i h x ((T).deck i (-k) ((A).deck i k x) (f ((A).deck i k x))) := by
    apply Fintype.sum_equiv (Equiv.addRight h)
    intro g
    change (T).deck i (-g) ((A).deck i g ((A).deck i h x)) (f ((A).deck i g ((A).deck i h x))) =
      (T).deck i h x ((T).deck i (-(g+h)) ((A).deck i (g+h) x) (f ((A).deck i (g+h) x)))
    rw [← (A).deck_add i g h x hx]
    have hh := transport_deck_add S hS side i h (-(g+h)) ((A).deck i (g+h) x) (f ((A).deck i (g+h) x))
    have hk : h + -(g+h) = -g := by abel
    rw [hk, ← (A).deck_add i (-(g+h)) (g+h) x hx, neg_add_cancel, (A).deck_zero i x hx] at hh
    exact hh
  change ((A).order i : ℝ)⁻¹ • _ = (T).deck i h x (((A).order i : ℝ)⁻¹ • _)
  rw [hs]
  simp only [map_smul,map_sum]

#print axioms fullPair_add
#print axioms transport_deck_add
#print axioms pairAverage_deck
end KnotHolonomy.ContractRevision20261125.P003.P038BoundaryDeckEquivariant
