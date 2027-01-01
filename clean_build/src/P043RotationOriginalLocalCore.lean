import P036NativeChartGlobalization

/-! Whole original-core assembly using the already verified P036 local
extension, full-axis uniqueness, and physical-family compatibility. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalLocalCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeInvolution
open KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.P036LocalSmoothDescent
open KnotHolonomy.P036NativeChartGlobalization
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}
local notation "A" => originalNativeAtlas S
local notation "W" => ASDAdjoint.AdjointModel
variable (T : ASDAdjoint.CovariantTensor S.bundle r)

abbrev LocalData := ∀ (j : OriginalNativeChart S) (z : Model 4), z∈(A).domain j→
  Nonempty (LocalSmoothData ((A).domain j) (originalNativeOffAxisSet S j)
    (rawNativeReading S T j) z)

variable (H : LocalData S T)

def family (j : OriginalNativeChart S) : Model 4→ NativeOrdered 4 r W :=
  extension ((A).domain j) (originalNativeOffAxisSet S j) (rawNativeReading S T j) (H j)

theorem regular_dense (j : OriginalNativeChart S) (U : Set (Model 4))
    (hU : IsOpen U) (hUD : U⊆(A).domain j) :
    U⊆closure (U∩originalNativeOffAxisSet S j) :=
  originalNativeOpenSource_subset_closure_offAxis S j hU hUD

theorem family_smooth (j : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (family S T H j) ((A).domain j) :=
  extension_contDiffOn _ _ _ _ (regular_dense S j)

theorem family_read (j : OriginalNativeChart S) (z : OriginalNativeOffAxis S j)
    (v : Fin r→ Model 4) : family S T H j z.val v=nativeRead S T j z v := by
  have h := extension_agrees ((A).domain j) (originalNativeOffAxisSet S j)
    (rawNativeReading S T j) (H j) (regular_dense S j) (fun _ h=> h.1) z.property
  exact congrArg (fun U : NativeOrdered 4 r W=> U v) (h.trans (rawNativeReading_read S T j z))

theorem family_local (j : OriginalNativeChart S) (z : Model 4) (hz : z∈(A).domain j)
    (L : LocalSmoothData ((A).domain j) (originalNativeOffAxisSet S j) (rawNativeReading S T j) z) :
    ∀ y∈L.carrier,family S T H j y=L.value y := by
  intro y hy
  exact extension_eq_local ((A).domain j) (originalNativeOffAxisSet S j)
    (rawNativeReading S T j) (H j) (regular_dense S j) hz L hy

variable (K : Set (Completion.Ambient d)) (hK : IsCompact K)
  (hzero : ∀p : ASDGeometry.Complement S.completion,p.val∉K→ T p=0)

include hK hzero in
theorem family_support (j : OriginalNativeChart S) (z : Model 4)
    (hz : z∈(A).domain j) (hp : (A).projection j z∉K) : family S T H j z=0 := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  let L := zeroLocalData S T K hK.isClosed hzero j z hz hp
  exact extension_eq_local ((A).domain j) (originalNativeOffAxisSet S j)
    (rawNativeReading S T j) (H j) (regular_dense S j) hz L L.mem_carrier

def core (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) : OriginalCore S r R :=
  NativeCompactCore.ofFamily (family S T H) (family_smooth S T H)
    (KnotHolonomy.P036NativePhysicalFamilyCompatibility.family_compatible S T
      (family S T H) (family_smooth S T H) (family_read S T H) R)
    K hK (family_support S T H K hK hzero)
    (fun j z hz=> by simp only [family,extension,dif_neg hz])

theorem core_read (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (j : OriginalNativeChart S) (z : OriginalNativeOffAxis S j)
    (v : Fin r→ Model 4) :
    (core S T H K hK hzero R).val j z.val v=nativeRead S T j z v := family_read S T H j z v

theorem core_physical (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) : physicalTensor S R (core S T H K hK hzero R)=T := by
  apply tensor_eq_of_nativeRead_center S
  intro q v
  rw [physicalTensor_nativeRead]
  exact core_read S T H K hK hzero R _ _ v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalLocalCore
