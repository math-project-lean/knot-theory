import P053E29OriginalRestrictedCore
import P053NativeAlternatingCoreFromOrdered

/-! All-degree alternating compact cores survive the original all-centre
finite-window refinement. The signed action and every alternating slot
are retained in both directions. No new regularity, density, or analytic
estimate is assumed. -/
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
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29OriginalRestrictedAlternatingCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates
open P043QuotientAtlasAllRefinement P043RotationRestrictedCore
open NativeFiniteJets NativeTargetJets

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (base : ZMod n → Diffeomorph I I M M ∞)
  (base_zero : ∀ p, base 0 p = p)
  (base_add : ∀ k l p, base (k+l) p = base k (base l p))
  (dichotomy : ∀ p : M, (∀ k, base k p = p) ∨ Injective (fun k => base k p))

local notation "Cs" => charts I C base base_zero base_add dichotomy
local notation "cv" => charts_cover I C base covers base_zero base_add dichotomy
local notation "A0" => ofDiffeomorphicCover I C covers
local notation "A1" => ofDiffeomorphicCover I Cs cv
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "B0" => nativeCoefficients x d S hS hAb anchor A0
local notation "B1" => nativeCoefficients x d S hS hAb anchor A1
local notation "R0" q => nativeOrdered x d S hS hAb anchor A0 q
local notation "R1" q => nativeOrdered x d S hS hAb anchor A1 q
local notation "Ra0" q => nativeAlternating x d S hS hAb anchor A0 q
local notation "Ra1" q => nativeAlternating x d S hS hAb anchor A1 q
local notation "Old" q => AtlasCore x d S hS hAb anchor I C covers q
local notation "Small" q => AtlasCore x d S hS hAb anchor I Cs cv q
local notation "POld" q => physicalCore x d S hS hAb anchor D26 I C covers base q
local notation "PSmall" q => physicalCore x d S hS hAb anchor D26 I Cs cv base q

def restrictOrdered (q : ℕ) :=
  (P043RotationRestrictedCore.equivalence x d S hS hAb anchor I C covers base
    base_zero base_add dichotomy (q:=q)).toLinearMap.comp
      (alternatingCoreToOrdered (Ra0 q) (R0 q))

theorem restrict_alternating (q : ℕ) (s : Old q) (p : Index I C) (z : NativeE m)
    (hz : z ∈ (Cs p).target) :
    ∃ t : NativeAlternating m q V, t.toContinuousMultilinearMap =
      (restrictOrdered x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s).val p z := by
  refine ⟨s.val p.1 z, ?_⟩
  exact (restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy
    (alternatingCoreToOrdered (Ra0 q) (R0 q) s) p z hz).symm

def restrictCore (q : ℕ) : (Old q) →ₗ[ℝ] (Small q) :=
  P053.NativeAlternatingCoreFromOrdered.core A1 (fun _ => V) B1 q (R1 q) (Ra1 q)
    (restrictOrdered x d S hS hAb anchor I C covers base base_zero base_add dichotomy q)
    (restrict_alternating x d S hS hAb anchor I C covers base base_zero base_add dichotomy q)

theorem restrict_slots (q : ℕ) (s : Old q) (p : Index I C) (z : NativeE m)
    (hz : z ∈ (Cs p).target) (v : Fin q → NativeE m) :
    (restrictCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s).val p z v =
      s.val p.1 z v := by
  have h := P053.NativeAlternatingCoreFromOrdered.core_readback A1 (fun _ => V) B1 q (R1 q) (Ra1 q)
    (restrictOrdered x d S hS hAb anchor I C covers base base_zero base_add dichotomy q)
    (restrict_alternating x d S hS hAb anchor I C covers base base_zero base_add dichotomy q) s p z
  exact (congrArg (fun T : NativeOrdered m q V => T v) h).trans
    (congrArg (fun T : NativeOrdered m q V => T v)
      (restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy
        (alternatingCoreToOrdered (Ra0 q) (R0 q) s) p z hz))

def liftOrdered (q : ℕ) :=
  (P043RotationRestrictedCore.equivalence x d S hS hAb anchor I C covers base
    base_zero base_add dichotomy (q:=q)).symm.toLinearMap.comp
      (alternatingCoreToOrdered (Ra1 q) (R1 q))

theorem lift_alternating (q : ℕ) (s : Small q) (i : ι) (z : NativeE m)
    (hz : z ∈ (C i).target) :
    ∃ t : NativeAlternating m q V, t.toContinuousMultilinearMap =
      (liftOrdered x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s).val i z := by
  let p := pointIndex I C i z hz
  refine ⟨s.val p z, ?_⟩
  exact (lift_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy
    (alternatingCoreToOrdered (Ra1 q) (R1 q) s) p z
      (pointIndex_target I C base base_zero base_add dichotomy i z hz)).symm

def liftCore (q : ℕ) : (Small q) →ₗ[ℝ] (Old q) :=
  P053.NativeAlternatingCoreFromOrdered.core A0 (fun _ => V) B0 q (R0 q) (Ra0 q)
    (liftOrdered x d S hS hAb anchor I C covers base base_zero base_add dichotomy q)
    (lift_alternating x d S hS hAb anchor I C covers base base_zero base_add dichotomy q)

theorem lift_slots (q : ℕ) (s : Small q) (p : Index I C) (z : NativeE m)
    (hz : z ∈ (Cs p).target) (v : Fin q → NativeE m) :
    (liftCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s).val p.1 z v =
      s.val p z v := by
  have h := P053.NativeAlternatingCoreFromOrdered.core_readback A0 (fun _ => V) B0 q (R0 q) (Ra0 q)
    (liftOrdered x d S hS hAb anchor I C covers base base_zero base_add dichotomy q)
    (lift_alternating x d S hS hAb anchor I C covers base base_zero base_add dichotomy q) s p.1 z
  exact (congrArg (fun T : NativeOrdered m q V => T v) h).trans
    (congrArg (fun T : NativeOrdered m q V => T v)
      (lift_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy
        (alternatingCoreToOrdered (Ra1 q) (R1 q) s) p z hz))

def restrictPhysical (q : ℕ) : (POld q) →ₗ[ℝ] (PSmall q) where
  toFun s := ⟨restrictCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val, by
    intro k p r z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (restrictCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val).val r
        (globalDeckChange I Cs base k p r z)
        (fun a => fderiv ℝ (globalDeckChange I Cs base k p r) z (v a)) =
      signedTransport x d S hS hAb anchor D26 k
        ((restrictCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val).val p z v)
    have hr := restrict_slots x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val r
      (globalDeckChange I Cs base k p r z) ((Cs r).map_source hz.2)
      (fun a => fderiv ℝ (globalDeckChange I Cs base k p r) z (v a))
    have hp := restrict_slots x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val p z hz.1.1 v
    exact hr.trans ((globalSigned_all_slots x d S hS hAb anchor D26 I C covers base q s.val s.property
      k p.1 r.1 z (arrow_source I C base base_zero base_add dichotomy k p r z hz) v).trans
        (congrArg (signedTransport x d S hS hAb anchor D26 k) hp.symm))⟩
  map_add' s t := Subtype.ext ((restrictCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q).map_add s.val t.val)
  map_smul' c s := Subtype.ext ((restrictCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q).map_smul c s.val)

def liftPhysical (q : ℕ) : (PSmall q) →ₗ[ℝ] (POld q) where
  toFun s := ⟨liftCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val, by
    intro k i j z hz
    apply ContinuousAlternatingMap.ext
    intro v
    let p := pointIndex I C i z hz.1.1
    let r := pointIndex I C j (globalDeckChange I C base k i j z) ((C j).map_source hz.2)
    have hp : z ∈ (Cs p).target := pointIndex_target I C base base_zero base_add dichotomy i z hz.1.1
    have hr : globalDeckChange I C base k i j z ∈ (Cs r).target :=
      pointIndex_target I C base base_zero base_add dichotomy j _ ((C j).map_source hz.2)
    have hpr : z ∈ (globalDeckChange I Cs base k p r).source := by
      refine ⟨⟨hp,mem_univ _⟩,?_⟩
      have hh := (Cs r).map_target hr
      change (C j).symm (C j (base k ((C i).symm z))) ∈ (Cs r).source at hh
      erw [(C j).left_inv hz.2] at hh
      exact hh
    change (liftCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val).val j
        (globalDeckChange I C base k i j z)
        (fun a => fderiv ℝ (globalDeckChange I C base k i j) z (v a)) =
      signedTransport x d S hS hAb anchor D26 k
        ((liftCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val).val i z v)
    have hright := lift_slots x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val r
      (globalDeckChange I C base k i j z) hr
      (fun a => fderiv ℝ (globalDeckChange I C base k i j) z (v a))
    have hleft := lift_slots x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val p z hp v
    exact hright.trans ((globalSigned_all_slots x d S hS hAb anchor D26 I Cs cv base q s.val s.property
      k p r z hpr v).trans
        (congrArg (signedTransport x d S hS hAb anchor D26 k) hleft.symm))⟩
  map_add' s t := Subtype.ext ((liftCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q).map_add s.val t.val)
  map_smul' c s := Subtype.ext ((liftCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q).map_smul c s.val)

def equivalence (q : ℕ) : (POld q) ≃ₗ[ℝ] (PSmall q) where
  __ := restrictPhysical x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy q
  invFun := liftPhysical x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy q
  left_inv s := by
    apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro i z hz
    let p := pointIndex I C i z hz
    have hp := pointIndex_target I C base base_zero base_add dichotomy i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (liftCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q
      (restrictCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val)).val i z v = _
    exact (lift_slots x d S hS hAb anchor I C covers base base_zero base_add dichotomy q
      (restrictCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val) p z hp v).trans
        (restrict_slots x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val p z hp v)
  right_inv s := by
    apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro p z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (restrictCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q
      (liftCore x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val)).val p z v = _
    rw [restrict_slots x d S hS hAb anchor I C covers base base_zero base_add dichotomy q _ p z hz,
      lift_slots x d S hS hAb anchor I C covers base base_zero base_add dichotomy q s.val p z hz]

#print axioms restrictPhysical
#print axioms liftPhysical
#print axioms equivalence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29OriginalRestrictedAlternatingCore
