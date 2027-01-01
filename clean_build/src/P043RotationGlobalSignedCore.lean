import P043RotationQuotientCore
import P043RotationNativeSignedBack
import P043RotationNativeInverse
import P043RotationRankOneCore
import P053E29OriginalQuotientCoefficients

/-! Exact original signed source core to physical quotient source core.
The two actual maps, both inverses, and all native value readbacks are
constructed from the preserved global coordinate and finite action. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationGlobalSignedCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P039FlatSignedSource P043RotationNativeCoordinates

universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M,∃ i,p∈(C i).source)
  (base : ZMod n→ Diffeomorph I I M M ∞)
  (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  {X : Type} [TopologicalSpace X] (D : P043RotationQuotientAtlas.LinearCover X m n)
  (hconj : ∀ k z,L.symm (D.deck k z)=base k (L.symm z))

local notation "V" => InitialFibre x d S hS hAb anchor
local notation "B" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "R" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D 1
local notation "OC" => SignedCore x d S hS hAb anchor D26 I C covers base
local notation "QC" => P043RotationQuotientAtlas.OrderedCore D V B R
local notation "inc" => signedInclusion x d S hS hAb anchor D26 I C covers base

def forward (s : OC) : QC :=
  P043RotationQuotientAtlas.ofField D V B R
    (globalField x d S hS hAb anchor I C covers (inc s) L)
    (globalField_smooth x d S hS hAb anchor I C covers (inc s) L)
    (globalField_support x d S hS hAb anchor I C covers (inc s) L).choose
    (globalField_support x d S hS hAb anchor I C covers (inc s) L).choose_spec.1
    (globalField_support x d S hS hAb anchor I C covers (inc s) L).choose_spec.2
    (globalField_signed x d S hS hAb anchor D26 I C covers base (inc s)
      (signedInclusion_signed x d S hS hAb anchor D26 I C covers base s) L D.deck hconj)
    (fun _ _=>rfl)

theorem forward_read (s : OC) (z : NativeE m) :
    (forward x d S hS hAb anchor D26 I C covers base L D hconj s).val () z=
      globalField x d S hS hAb anchor I C covers (inc s) L z := rfl

def backwardOrdered (s : QC) : OrderedCore x d S hS hAb anchor I C covers 1 :=
  pullCore x d S hS hAb anchor I C covers L (s.val ())
    (P043RotationQuotientAtlas.core_smooth D V B R s)
    (P043RotationQuotientAtlas.core_support D V B R s).choose
    (P043RotationQuotientAtlas.core_support D V B R s).choose_spec.1
    (P043RotationQuotientAtlas.core_support D V B R s).choose_spec.2

include hconj in
theorem backwardOrdered_signed (s : QC) :
    OrderedSigned x d S hS hAb anchor D26 I C covers base
      (backwardOrdered x d S hS hAb anchor D26 I C covers L D s) :=
  pullCore_signed x d S hS hAb anchor D26 I C covers base L D.deck hconj
    (s.val ()) (P043RotationQuotientAtlas.core_smooth D V B R s) _ _ _
    (P043RotationQuotientAtlas.core_signed D V B R s)

def backward (s : QC) : OC :=
  P043RotationRankOneCore.signed x d S hS hAb anchor D26 I C covers base
    (backwardOrdered x d S hS hAb anchor D26 I C covers L D s)
    (backwardOrdered_signed x d S hS hAb anchor D26 I C covers base L D hconj s)

theorem backward_ordered (s : QC) :
    inc (backward x d S hS hAb anchor D26 I C covers base L D hconj s)=
      backwardOrdered x d S hS hAb anchor D26 I C covers L D s :=
  P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 I C covers base _ _

theorem backward_field (s : QC) (z : NativeE m) :
    globalField x d S hS hAb anchor I C covers
        (inc (backward x d S hS hAb anchor D26 I C covers base L D hconj s)) L z=s.val () z := by
  rw [backward_ordered]
  exact globalField_pullCore x d S hS hAb anchor I C covers L (s.val ()) _ _ _ _ z

theorem inclusion_injective : Injective inc := by
  intro s t h
  apply Subtype.ext
  apply NativeCompactCore.ext
  intro i z
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun r=>r.val i z v) h

def equivalence : OC ≃ₗ[ℝ] QC where
  toFun := forward x d S hS hAb anchor D26 I C covers base L D hconj
  invFun := backward x d S hS hAb anchor D26 I C covers base L D hconj
  left_inv s := by
    apply inclusion_injective x d S hS hAb anchor D26 I C covers base
    apply globalField_injective x d S hS hAb anchor I C covers L
    funext z
    exact (backward_field x d S hS hAb anchor D26 I C covers base L D hconj
      (forward x d S hS hAb anchor D26 I C covers base L D hconj s) z).trans
        (forward_read x d S hS hAb anchor D26 I C covers base L D hconj s z)
  right_inv s := by
    apply NativeCompactCore.ext
    intro i z
    cases i
    rw [forward_read,backward_field]
  map_add' s t := by
    apply NativeCompactCore.ext
    intro i z
    cases i
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  map_smul' c s := by
    apply NativeCompactCore.ext
    intro i z
    cases i
    apply ContinuousMultilinearMap.ext
    intro v
    rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationGlobalSignedCore
