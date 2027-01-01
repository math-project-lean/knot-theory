import P053E29OriginalLocalCore
import P043RotationRankOneCore

/-! The physical quotient source core is explicitly equivalent to the
unchanged original P037/P039 globally signed rank-one core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationLocalSignedCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates
open P043LocalQuotientAtlas P039FlatSignedSource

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
  (base : ZMod n→ Diffeomorph I I M M ∞)
  {X : Type v} [TopologicalSpace X] (D : CoverData I C base X)

local notation "OC" => SignedCore x d S hS hAb anchor D26 I C D.chart_cover base
local notation "QC" => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 I C base D 1

def forward (s : OC) : QC :=
  P043RotationLocalCore.toQuotient x d S hS hAb anchor D26 I C base D
    ⟨signedInclusion x d S hS hAb anchor D26 I C D.chart_cover base s,
      signedInclusion_signed x d S hS hAb anchor D26 I C D.chart_cover base s⟩

def backward (s : QC) : OC :=
  let t := P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 I C base D s
  P043RotationRankOneCore.signed x d S hS hAb anchor D26 I C D.chart_cover base t.val t.property

@[simp] theorem forward_slots (s : OC) (i : ι) (z : NativeE m) (v : Fin 1→ NativeE m) :
    (forward x d S hS hAb anchor D26 I C base D s).val i z v=s.val.val i z v := rfl

@[simp] theorem backward_slots (s : QC) (i : ι) (z : NativeE m) (v : Fin 1→ NativeE m) :
    (backward x d S hS hAb anchor D26 I C base D s).val.val i z v=s.val i z v := by
  change P043RotationRankOneCore.oneAlternating m (InitialFibre x d S hS hAb anchor)
    (s.val i z) v=s.val i z v
  exact P043RotationRankOneCore.oneAlternating_slots m (InitialFibre x d S hS hAb anchor)
    (s.val i z) v

def equivalence : OC ≃ₗ[ℝ] QC where
  toFun := forward x d S hS hAb anchor D26 I C base D
  invFun := backward x d S hS hAb anchor D26 I C base D
  left_inv s := by
    apply Subtype.ext
    apply NativeCompactCore.ext
    intro i z
    apply ContinuousAlternatingMap.ext
    intro v
    rw [backward_slots,forward_slots]
  right_inv s := by
    apply NativeCompactCore.ext
    intro i z
    apply ContinuousMultilinearMap.ext
    intro v
    rw [forward_slots,backward_slots]
  map_add' s t := by
    apply NativeCompactCore.ext
    intro i z
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  map_smul' c s := by
    apply NativeCompactCore.ext
    intro i z
    apply ContinuousMultilinearMap.ext
    intro v
    rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationLocalSignedCore
