import P053E29OriginalLocalCore
import P053NativeAlternatingCoreFromOrdered

/-! All-degree genuine alternating cores descend to the original physical
quotient without changing a chart value. Both inverse maps preserve the
full signed action, compact support, and every alternating tangent slot.
Self-duality is preserved when the actual same-chart Hodge fields coincide;
that geometric equality is an output to prove for each original channel. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29OriginalLocalAlternatingCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043LocalQuotientAtlas
open NativeFiniteJets NativeTargetJets

universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)
  {X : Type v} [TopologicalSpace X] (D : CoverData I C base X)

local notation "A0" => ofDiffeomorphicCover I C D.chart_cover
local notation "A" => atlas I C base D
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "B0" => nativeCoefficients x d S hS hAb anchor A0
local notation "B" => P043LocalQuotientCoefficients.adjoint x d S hS hAb anchor D26 I C base D
local notation "R0" q => nativeOrdered x d S hS hAb anchor A0 q
local notation "Ra0" q => nativeAlternating x d S hS hAb anchor A0 q
local notation "R" q => P043LocalQuotientCoefficients.ordered x d S hS hAb anchor D26 I C base D q
local notation "Ra" q => P043LocalQuotientCoefficients.alternating x d S hS hAb anchor D26 I C base D q
local notation "SO" q => P043RotationLocalCore.SignedCore x d S hS hAb anchor D26 I C base D (q:=q)
local notation "QO" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 I C base D q
local notation "CA" q => physicalCore x d S hS hAb anchor D26 I C D.chart_cover base q

abbrev QuotientAlternating (q : ℕ) := NativeCompactCore.Core A
  (fun _ => NativeAlternating m q V) (Ra q).toNativeLinearTransport
local notation "QA" q => QuotientAlternating x d S hS hAb anchor D26 I C base D q

/-- The literal alternating inclusion with all original global signed slots. -/
def signedOrdered (q : ℕ) : (CA q) →ₗ[ℝ] (SO q) where
  toFun s := ⟨alternatingCoreToOrdered (Ra0 q) (R0 q) s.val, by
    intro k i j z hz v
    exact globalSigned_all_slots x d S hS hAb anchor D26 I C D.chart_cover base q
      s.val s.property k i j z hz v⟩
  map_add' s t := by apply Subtype.ext; apply NativeCompactCore.ext; intro i z; rfl
  map_smul' c s := by apply Subtype.ext; apply NativeCompactCore.ext; intro i z; rfl

def forwardOrdered (q : ℕ) : (CA q) →ₗ[ℝ] (QO q) :=
  (P043RotationLocalCore.equivalence x d S hS hAb anchor D26 I C base D (q:=q)).toLinearMap.comp
    (signedOrdered x d S hS hAb anchor D26 I C base D q)

theorem forward_alternating (q : ℕ) (s : CA q) (i : ι) (z : NativeE m)
    (_hz : z ∈ (A).domain i) :
    ∃ t : NativeAlternating m q V, t.toContinuousMultilinearMap =
      (forwardOrdered x d S hS hAb anchor D26 I C base D q s).val i z :=
  ⟨s.val.val i z, rfl⟩

def forward (q : ℕ) : (CA q) →ₗ[ℝ] (QA q) :=
  P053.NativeAlternatingCoreFromOrdered.core (D := CA q) A (fun _ => V) B q (R q) (Ra q)
    (forwardOrdered x d S hS hAb anchor D26 I C base D q)
    (forward_alternating x d S hS hAb anchor D26 I C base D q)

theorem forward_slots (q : ℕ) (s : CA q) (i : ι) (z : NativeE m) (v : Fin q → NativeE m) :
    (forward x d S hS hAb anchor D26 I C base D q s).val i z v = s.val.val i z v := by
  change (P053.AlternatingPullbackSmooth.projection q
    (s.val.val i z).toContinuousMultilinearMap) v = s.val.val i z v
  exact congrArg (fun t : NativeAlternating m q V => t v)
    (P053.AlternatingPullbackSmooth.projection_readback q (s.val.val i z))

theorem forward_value (q : ℕ) (s : CA q) (i : ι) (z : NativeE m) :
    (forward x d S hS hAb anchor D26 I C base D q s).val i z = s.val.val i z := by
  apply ContinuousAlternatingMap.ext
  exact forward_slots x d S hS hAb anchor D26 I C base D q s i z

def backwardSigned (q : ℕ) : (QA q) →ₗ[ℝ] (SO q) :=
  (P043RotationLocalCore.equivalence x d S hS hAb anchor D26 I C base D (q:=q)).symm.toLinearMap.comp
    (alternatingCoreToOrdered (Ra q) (R q))

def backwardOrdered (q : ℕ) :=
  (SO q).subtype.comp (backwardSigned x d S hS hAb anchor D26 I C base D q)

theorem backward_alternating (q : ℕ) (s : QA q) (i : ι) (z : NativeE m)
    (_hz : z ∈ (A0).domain i) :
    ∃ t : NativeAlternating m q V, t.toContinuousMultilinearMap =
      (backwardOrdered x d S hS hAb anchor D26 I C base D q s).val i z :=
  ⟨s.val i z, rfl⟩

def backwardCore (q : ℕ) :=
  P053.NativeAlternatingCoreFromOrdered.core (D := QA q) A0 (fun _ => V) B0 q (R0 q) (Ra0 q)
    (backwardOrdered x d S hS hAb anchor D26 I C base D q)
    (backward_alternating x d S hS hAb anchor D26 I C base D q)

theorem backwardCore_slots (q : ℕ) (s : QA q) (i : ι) (z : NativeE m) (v : Fin q → NativeE m) :
    (backwardCore x d S hS hAb anchor D26 I C base D q s).val i z v = s.val i z v := by
  change (P053.AlternatingPullbackSmooth.projection q
    (s.val i z).toContinuousMultilinearMap) v = s.val i z v
  exact congrArg (fun t : NativeAlternating m q V => t v)
    (P053.AlternatingPullbackSmooth.projection_readback q (s.val i z))

def backward (q : ℕ) : (QA q) →ₗ[ℝ] (CA q) where
  toFun s := ⟨backwardCore x d S hS hAb anchor D26 I C base D q s, by
    intro k i j z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (backwardCore x d S hS hAb anchor D26 I C base D q s).val j
        (globalDeckChange I C base k i j z)
        (fun a => fderiv ℝ (globalDeckChange I C base k i j) z (v a)) =
      signedTransport x d S hS hAb anchor D26 k
        ((backwardCore x d S hS hAb anchor D26 I C base D q s).val i z v)
    rw [backwardCore_slots, backwardCore_slots]
    exact (backwardSigned x d S hS hAb anchor D26 I C base D q s).property k i j z hz v⟩
  map_add' s t := Subtype.ext ((backwardCore x d S hS hAb anchor D26 I C base D q).map_add s t)
  map_smul' c s := Subtype.ext ((backwardCore x d S hS hAb anchor D26 I C base D q).map_smul c s)

theorem backward_slots (q : ℕ) (s : QA q) (i : ι) (z : NativeE m) (v : Fin q → NativeE m) :
    (backward x d S hS hAb anchor D26 I C base D q s).val.val i z v = s.val i z v :=
  backwardCore_slots x d S hS hAb anchor D26 I C base D q s i z v

def equivalence (q : ℕ) : (CA q) ≃ₗ[ℝ] (QA q) where
  __ := forward x d S hS hAb anchor D26 I C base D q
  invFun := backward x d S hS hAb anchor D26 I C base D q
  left_inv s := by
    apply Subtype.ext
    apply NativeCompactCore.ext
    change ∀ (i : ι) (z : NativeE m),
      (backward x d S hS hAb anchor D26 I C base D q
        (forward x d S hS hAb anchor D26 I C base D q s)).val.val i z = s.val.val i z
    intro i z
    apply ContinuousAlternatingMap.ext
    intro v
    exact (backward_slots x d S hS hAb anchor D26 I C base D q
      (forward x d S hS hAb anchor D26 I C base D q s) i z v).trans
      (forward_slots x d S hS hAb anchor D26 I C base D q s i z v)
  right_inv s := by
    apply NativeCompactCore.ext
    change ∀ (i : ι) (z : NativeE m),
      (forward x d S hS hAb anchor D26 I C base D q
        (backward x d S hS hAb anchor D26 I C base D q s)).val i z = s.val i z
    intro i z
    apply ContinuousAlternatingMap.ext
    intro v
    exact (forward_slots x d S hS hAb anchor D26 I C base D q
      (backward x d S hS hAb anchor D26 I C base D q s) i z v).trans
      (backward_slots x d S hS hAb anchor D26 I C base D q s i z v)

/-- Genuine SD is preserved on every actual chart, including native axes. -/
theorem forward_selfDual
    (H0 : NativeHodgeTwoData A0 (fun _ => V))
    (HQ : NativeHodgeTwoData A (fun _ => V))
    (hH : ∀ i z, z ∈ (C i).target → ∀ t, HQ.star i z t = H0.star i z t)
    (s : CA 2)
    (hs : ∀ i z, z ∈ (C i).target → H0.star i z (s.val.val i z) = s.val.val i z) :
    ∀ i z, z ∈ (C i).target →
      HQ.star i z ((forward x d S hS hAb anchor D26 I C base D 2 s).val i z) =
        (forward x d S hS hAb anchor D26 I C base D 2 s).val i z := by
  intro i z hz
  rw [forward_value, hH i z hz]
  exact hs i z hz

#print axioms equivalence
#print axioms forward_slots
#print axioms backward_slots
#print axioms forward_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29OriginalLocalAlternatingCore
