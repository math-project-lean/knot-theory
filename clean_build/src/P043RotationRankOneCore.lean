import P043RotationNativeSigned
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! In rank one, the original alternating and ordered native cores are
literally equivalent in every slot. This supplies the reverse inclusion
into the unchanged original P037 signed core. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRankOneCore

universe u v

def oneAlternating (m : ℕ) (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NativeOrdered m 1 V ≃ₗᵢ[ℝ] NativeAlternating m 1 V :=
  (ContinuousMultilinearMap.ofSubsingletonₗᵢ ℝ (NativeE m) (G':=V) (0 : Fin 1)).symm.trans
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=NativeE m) (F:=V) (0 : Fin 1))

theorem oneAlternating_ordered (m : ℕ) (V : Type v)
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : NativeOrdered m 1 V) :
    (oneAlternating m V T).toContinuousMultilinearMap=T := by
  change (ContinuousMultilinearMap.ofSubsingleton ℝ (NativeE m) V (0 : Fin 1))
    ((ContinuousMultilinearMap.ofSubsingleton ℝ (NativeE m) V (0 : Fin 1)).symm T)=T
  exact (ContinuousMultilinearMap.ofSubsingleton ℝ (NativeE m) V (0 : Fin 1)).apply_symm_apply T

@[simp] theorem oneAlternating_slots (m : ℕ) (V : Type v)
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : NativeOrdered m 1 V)
    (v : Fin 1→NativeE m) : oneAlternating m V T v=T v :=
  congrArg (fun U=>U v) (oneAlternating_ordered m V T)

section Generic
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart→Type v) [∀ i,NormedAddCommGroup (V i)] [∀ i,InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (Ro : NativeOrderedTensorData A V B 1)
  (Ra : NativeAlternatingTensorData A V B 1)

local notation "OC" => NativeCompactCore.Core A (fun i=>NativeOrdered A.dimension 1 (V i)) Ro.toNativeLinearTransport
local notation "AC" => NativeCompactCore.Core A (fun i=>NativeAlternating A.dimension 1 (V i)) Ra.toNativeLinearTransport

def core (s : OC) : AC := by
  let K := (NativeCompactCore.core_compactlySupported s).choose
  have hK := (NativeCompactCore.core_compactlySupported s).choose_spec.1
  have hzero := (NativeCompactCore.core_compactlySupported s).choose_spec.2
  refine NativeCompactCore.ofFamily (fun i z=>oneAlternating A.dimension (V i) (s.val i z))
    (fun i=>(oneAlternating A.dimension (V i)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (NativeCompactCore.core_smooth s i)) ?_ K hK ?_ ?_
  · constructor
    · intro i k z hz
      apply ContinuousAlternatingMap.ext
      intro v
      rw [oneAlternating_slots,Ra.deck_apply i k z hz,oneAlternating_slots]
      have h := congrArg (fun T=>T v) ((NativeCompactCore.core_compatible s).1 i k z hz)
      rw [Ro.deck_apply i k z hz] at h
      exact h
    · intro a z hz
      apply ContinuousAlternatingMap.ext
      intro v
      rw [oneAlternating_slots,Ra.overlap_apply a z hz,oneAlternating_slots]
      have h := congrArg (fun T=>T v) ((NativeCompactCore.core_compatible s).2 a z hz)
      rw [Ro.overlap_apply a z hz] at h
      exact h
  · intro i z hz hp
    rw [hzero i z hz hp,map_zero]
  · intro i z hz
    change oneAlternating A.dimension (V i) (s.val i z)=0
    rw [s.property.2.2.2 i z hz,map_zero]

@[simp] theorem core_slots (s : OC) (i : A.Chart) (z : A.Model) (v : Fin 1→A.Model) :
    (core A V B Ro Ra s).val i z v=s.val i z v := oneAlternating_slots _ _ _ _

theorem core_left_inverse (s : OC) :
    NativeTargetJets.alternatingCoreToOrdered Ra Ro (core A V B Ro Ra s)=s := by
  apply NativeCompactCore.ext
  intro i z
  apply ContinuousMultilinearMap.ext
  intro v
  exact core_slots A V B Ro Ra s i z v

theorem core_right_inverse (s : AC) :
    core A V B Ro Ra (NativeTargetJets.alternatingCoreToOrdered Ra Ro s)=s := by
  apply NativeCompactCore.ext
  intro i z
  apply ContinuousAlternatingMap.ext
  intro v
  exact core_slots A V B Ro Ra _ i z v
end Generic

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P039FlatSignedSource P043RotationNativeCoordinates
universe w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p∈(C i).source)
  (base : ZMod n→Diffeomorph I I M M ∞)

local notation "A" => ofDiffeomorphicCover I C covers
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "Ro" => nativeOrdered x d S hS hAb anchor A 1
local notation "Ra" => nativeAlternating x d S hS hAb anchor A 1

def signed (s : OrderedCore x d S hS hAb anchor I C covers 1)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s) :
    SignedCore x d S hS hAb anchor D26 I C covers base := by
  refine ⟨core A V B Ro Ra s,?_⟩
  intro k i j z hz
  apply ContinuousAlternatingMap.ext
  intro v
  change (core A V B Ro Ra s).val j (globalDeckChange I C base k i j z)
      (fun a=>fderiv ℝ (globalDeckChange I C base k i j) z (v a)) =
    signedTransport x d S hS hAb anchor D26 k ((core A V B Ro Ra s).val i z v)
  rw [core_slots,core_slots]
  exact hs k i j z hz v

theorem signed_read (s : OrderedCore x d S hS hAb anchor I C covers 1)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s) :
    signedInclusion x d S hS hAb anchor D26 I C covers base
      (signed x d S hS hAb anchor D26 I C covers base s hs)=s :=
  core_left_inverse A V B Ro Ra s

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRankOneCore
