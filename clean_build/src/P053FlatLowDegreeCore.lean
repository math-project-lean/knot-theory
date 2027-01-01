import P053AlternatingPullbackSmooth
import P037AuxiliaryTensorReadout
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Target

/-! Ordered zero/one tensors and genuine alternating zero/one tensors are
exactly the same original native compact sections. Both directions preserve
all chart values, smoothness, compact support and original transport. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function
open scoped Topology ContDiff BigOperators
namespace P053.FlatLowDegree
universe u v
variable {E : Type u} {V : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem projection_apply (q : ℕ) (hq : q ≤ 1)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V) (v : Fin q → E) :
    AlternatingPullbackSmooth.projection q T v = T v := by
  interval_cases q <;>
    simp [AlternatingPullbackSmooth.projection, AlternatingPullbackSmooth.alternation,
      ContinuousMultilinearMap.alternatization_apply_apply]

#print axioms projection_apply
end P053.FlatLowDegree

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatLowDegreeCore
open P037OriginalFlat Geometry Geometry.GG26CanonicalFibre NativeFiniteJets NativeTargetJets
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M)
local notation "F" => nativeFibres x d S hS hAb anchor A
local notation "R" q => nativeOrdered x d S hS hAb anchor A q
local notation "Ra" q => nativeAlternating x d S hS hAb anchor A q
local notation "O" q => NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (F i)) (R q).toNativeLinearTransport
local notation "Q" q => NativeCompactCore.Core A (fun i => NativeAlternating A.dimension q (F i)) (Ra q).toNativeLinearTransport

def toAlternating (q : ℕ) (hq : q ≤ 1) : (O q) →ₗ[ℝ] (Q q) where
  toFun s := by
    let f : NativeCompactCore.RawFamily A (fun i => NativeAlternating A.dimension q (F i)) :=
      fun i z => P053.AlternatingPullbackSmooth.projection q (s.val i z)
    let K := Classical.choose (NativeCompactCore.core_compactlySupported s)
    have hK := (Classical.choose_spec (NativeCompactCore.core_compactlySupported s)).1
    have hSupp := (Classical.choose_spec (NativeCompactCore.core_compactlySupported s)).2
    refine NativeCompactCore.ofFamily f ?_ ?_ K hK ?_ ?_
    · intro i
      exact (P053.AlternatingPullbackSmooth.projection q).contDiff.comp_contDiffOn (s.property.1 i)
    · constructor
      · intro i k z hz
        apply ContinuousAlternatingMap.ext
        intro v
        change P053.AlternatingPullbackSmooth.projection q (s.val i (A.deck i k z)) v = _
        rw [P053.FlatLowDegree.projection_apply q hq]
        erw [nativeAlternating_deck_all_slots x d S hS hAb anchor A q i k z hz]
        rw [P053.FlatLowDegree.projection_apply q hq]
        have hh := congrArg (fun T : NativeOrdered A.dimension q (F i) => T v)
          (s.property.2.1.1 i k z hz)
        erw [nativeOrdered_deck_all_slots x d S hS hAb anchor A q i k z hz] at hh
        exact hh
      · intro a z hz
        apply ContinuousAlternatingMap.ext
        intro v
        change P053.AlternatingPullbackSmooth.projection q
          (s.val (A.targetChart a) (A.arrow a z)) v = _
        rw [P053.FlatLowDegree.projection_apply q hq]
        erw [nativeAlternating_arrow_all_slots x d S hS hAb anchor A q a z hz]
        rw [P053.FlatLowDegree.projection_apply q hq]
        have hh := congrArg (fun T : NativeOrdered A.dimension q (F (A.targetChart a)) => T v)
          (s.property.2.1.2 a z hz)
        erw [nativeOrdered_arrow_all_slots x d S hS hAb anchor A q a z hz] at hh
        exact hh
    · intro i z hz hp
      change P053.AlternatingPullbackSmooth.projection q (s.val i z) = 0
      rw [hSupp i z hz hp,map_zero]
    · intro i z hz
      change P053.AlternatingPullbackSmooth.projection q (s.val i z) = 0
      rw [s.property.2.2.2 i z hz,map_zero]
  map_add' s t := by
    apply Subtype.ext
    funext i z
    exact map_add (P053.AlternatingPullbackSmooth.projection q) _ _
  map_smul' c s := by
    apply Subtype.ext
    funext i z
    exact map_smul (P053.AlternatingPullbackSmooth.projection q) _ _

theorem readback (q : ℕ) (hq : q ≤ 1) (s : O q) (i : A.Chart) (z : A.Model)
    (v : Fin q → A.Model) :
    (toAlternating x d S hS hAb anchor A q hq s).val i z v = s.val i z v :=
  P053.FlatLowDegree.projection_apply q hq _ _

theorem ordered_inverse (q : ℕ) (hq : q ≤ 1) (s : O q) :
    alternatingCoreToOrdered (Ra q) (R q) (toAlternating x d S hS hAb anchor A q hq s) = s := by
  apply Subtype.ext
  funext i z
  apply ContinuousMultilinearMap.ext
  intro v
  exact readback x d S hS hAb anchor A q hq s i z v

theorem alternating_inverse (q : ℕ) (hq : q ≤ 1) (s : Q q) :
    toAlternating x d S hS hAb anchor A q hq (alternatingCoreToOrdered (Ra q) (R q) s) = s := by
  apply Subtype.ext
  funext i z
  exact P053.AlternatingPullbackSmooth.projection_readback q (s.val i z)

def equiv (q : ℕ) (hq : q ≤ 1) : (O q) ≃ₗ[ℝ] (Q q) where
  __ := toAlternating x d S hS hAb anchor A q hq
  invFun := alternatingCoreToOrdered (Ra q) (R q)
  left_inv := ordered_inverse x d S hS hAb anchor A q hq
  right_inv := alternating_inverse x d S hS hAb anchor A q hq

#print axioms toAlternating
#print axioms ordered_inverse
#print axioms alternating_inverse
#print axioms equiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatLowDegreeCore
end
