import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualTransport

/-! The B01 actual-S scalar-plus-tangential-covector carrier is the adopted
I01 core itself, on the concrete original boundary atlas. Its elements satisfy
full-axis smoothness, every literal deck/overlap law, one compact physical
support, and exact zero totalization. No L2 or higher-jet condition is inserted
into its definition. Physical reconstruction and analytic admission are
separate theorems on this same carrier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SU2HilbertTrace CompatibleCover
open BoundaryI01Atlas BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryActualAtlas BoundaryActualTransport

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3
abbrev Fiber := BoundaryActualTransport.Fiber

abbrev Core (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :=
  NativeCompactCore.Core (atlas S hS side) (fun _ => Fiber) (transport S hS side)

def ofFamily (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (f : NativeCompactCore.RawFamily (atlas S hS side) (fun _ => Fiber))
    (hf : NativeCompactCore.Smooth (atlas S hS side) (fun _ => Fiber) f)
    (hc : NativeCompactCore.Compatible (atlas S hS side) (fun _ => Fiber) (transport S hS side) f)
    (hz : NativeCompactCore.ZeroOutside (atlas S hS side) (fun _ => Fiber) f) : Core S hS side :=
  NativeCompactCore.ofFamily f hf hc univ isCompact_univ
    (fun _ _ _ h => False.elim (h (mem_univ _))) hz

variable {S : ASDSetup.Raw.{u} d n omega} {hS : S.GeometryConditions} {side : Bool}

theorem full_smooth (u : Core S hS side) (c : Circle) :
    ContDiffOn ℝ ∞ (u.val (.inl c)) (nativeDomain S hS side c) := u.property.1 (.inl c)

theorem regular_smooth (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    ContDiffOn ℝ ∞ (u.val (.inr p)) (regularChart _ p).target := u.property.1 (.inr p)

theorem zeroOutside (u : Core S hS side) (i : (atlas S hS side).Chart) (x : E3)
    (hx : x ∉ (atlas S hS side).domain i) : u.val i x = 0 := u.property.2.2.2 i x hx

theorem common_compactSupport (u : Core S hS side) :
    ∃ C : Set S3, IsCompact C ∧ ∀ i x, x ∈ (atlas S hS side).domain i →
      (atlas S hS side).projection i x ∉ C → u.val i x = 0 := u.property.2.2.1

theorem deck (u : Core S hS side) (i : (atlas S hS side).Chart)
    (g : ZMod ((atlas S hS side).order i)) (x : E3) (hx : x ∈ (atlas S hS side).domain i) :
    u.val i ((atlas S hS side).deck i g x) = (transport S hS side).deck i g x (u.val i x) :=
  u.property.2.1.1 i g x hx

theorem overlap (u : Core S hS side) (a : (atlas S hS side).Arrow) (x : E3)
    (hx : x ∈ (atlas S hS side).arrowDomain a) :
    u.val ((atlas S hS side).targetChart a) ((atlas S hS side).arrow a x) =
      (transport S hS side).overlap a x (u.val ((atlas S hS side).sourceChart a) x) :=
  u.property.2.1.2 a x hx

theorem overlap_scalar (u : Core S hS side) (a : (atlas S hS side).Arrow) (x : E3)
    (hx : x ∈ (atlas S hS side).arrowDomain a) :
    (u.val ((atlas S hS side).targetChart a) ((atlas S hS side).arrow a x)).1 =
      overlapColour S hS side a x (u.val ((atlas S hS side).sourceChart a) x).1 := by
  rw [overlap u a x hx]
  rfl

theorem overlap_covector (u : Core S hS side) (a : (atlas S hS side).Arrow) (x v : E3)
    (hx : x ∈ (atlas S hS side).arrowDomain a) :
    (u.val ((atlas S hS side).targetChart a) ((atlas S hS side).arrow a x)).2
      ((atlas S hS side).derivative a x v) =
      overlapColour S hS side a x ((u.val ((atlas S hS side).sourceChart a) x).2 v) := by
  rw [overlap u a x hx]
  exact BoundaryActualTransport.overlap_covector S hS side a x _ v

theorem full_deck_scalar (u : Core S hS side) (c : Circle) (k : ℤ) (x : E3)
    (hx : x ∈ nativeDomain S hS side c) :
    (u.val (.inl c) (fullDeck n hS.metric.1.ne' (k : ZMod n) x)).1 =
      gaugeLinear (deckGauge (charge S side) (ASDAdjoint.deckCircle n k)) (u.val (.inl c) x).1 := by
  have h := congrArg Prod.fst (deck u (.inl c) (k : ZMod n) x hx)
  change (u.val (.inl c) (fullDeck n hS.metric.1.ne' (k : ZMod n) x)).1 =
    gaugeLinear (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' (k : ZMod n)))
      (u.val (.inl c) x).1 at h
  rw [deckRoot_integer] at h
  exact h

theorem full_deck_covector (u : Core S hS side) (c : Circle) (g : ZMod n) (x v : E3)
    (hx : x ∈ nativeDomain S hS side c) :
    (u.val (.inl c) (fullDeck n hS.metric.1.ne' g x)).2 (fullDeck n hS.metric.1.ne' g v) =
      gaugeLinear (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' g))
        ((u.val (.inl c) x).2 v) := by
  have h := deck u (.inl c) g x hx
  change u.val (.inl c) (fullDeck n hS.metric.1.ne' g x) =
    pairTransport
      (gaugeIsometry (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' g)))
      (fullDeck n hS.metric.1.ne' g) (u.val (.inl c) x) at h
  exact (congrArg (fun z : Fiber => z.2 (fullDeck n hS.metric.1.ne' g v)) h).trans
    (pairTransport_covector_pullback _ _ _ _)

@[simp] theorem ofFamily_val (f : NativeCompactCore.RawFamily (atlas S hS side) (fun _ => Fiber))
    (hf : NativeCompactCore.Smooth (atlas S hS side) (fun _ => Fiber) f)
    (hc : NativeCompactCore.Compatible (atlas S hS side) (fun _ => Fiber) (transport S hS side) f)
    (hz : NativeCompactCore.ZeroOutside (atlas S hS side) (fun _ => Fiber) f) :
    (ofFamily S hS side f hf hc hz).val = f := rfl

#print axioms Core
#print axioms ofFamily
#print axioms full_deck_scalar
#print axioms overlap_covector

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCore
