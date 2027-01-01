import P053AlternatingPullbackSmooth
import GeometryTargetChartCore

/-! A genuine alternating full-native core is recovered from a compact
ordered core whose actual chart values are alternating. The normalized
projection is proved to return the original value in every slot. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 150000
open Set Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.NativeAlternatingCoreFromOrdered
universe u v w
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  (B : NativeAdjointData A V) (q : ℕ)
  (Ro : NativeOrderedTensorData A V B q) (Ra : NativeAlternatingTensorData A V B q)
  {D : Type w} [AddCommGroup D] [Module ℝ D]
  (S : D →ₗ[ℝ] NativeCompactCore.Core A
    (fun i => NativeOrdered A.dimension q (V i)) Ro.toNativeLinearTransport)
  (halt : ∀ a i z, z ∈ A.domain i → ∃ t : NativeAlternating A.dimension q (V i),
    t.toContinuousMultilinearMap = (S a).val i z)

def field (a : D) (i : A.Chart) (z : A.Model) : NativeAlternating A.dimension q (V i) :=
  AlternatingPullbackSmooth.projection q ((S a).val i z)

include halt in
theorem field_readback (a : D) (i : A.Chart) (z : A.Model) :
    (field A V B q Ro S a i z).toContinuousMultilinearMap = (S a).val i z := by
  by_cases hz : z ∈ A.domain i
  · obtain ⟨t,ht⟩ := halt a i z hz
    change (AlternatingPullbackSmooth.projection q ((S a).val i z)).toContinuousMultilinearMap = _
    rw [← ht,AlternatingPullbackSmooth.projection_readback]
  · change (AlternatingPullbackSmooth.projection q ((S a).val i z)).toContinuousMultilinearMap = _
    rw [(S a).property.2.2.2 i z hz,map_zero]
    rfl

include halt in
theorem field_apply (a : D) (i : A.Chart) (z : A.Model) (v : Fin q → A.Model) :
    field A V B q Ro S a i z v = (S a).val i z v :=
  congrArg (fun t : NativeOrdered A.dimension q (V i) => t v)
    (field_readback A V B q Ro S halt a i z)

def core : D →ₗ[ℝ] NativeCompactCore.Core A
    (fun i => NativeAlternating A.dimension q (V i)) Ra.toNativeLinearTransport where
  toFun a := by
    let K := Classical.choose (NativeCompactCore.core_compactlySupported (S a))
    have hK := (Classical.choose_spec (NativeCompactCore.core_compactlySupported (S a))).1
    have hKsupport := (Classical.choose_spec (NativeCompactCore.core_compactlySupported (S a))).2
    refine NativeCompactCore.ofFamily (field A V B q Ro S a) ?_ ?_ K hK ?_ ?_
    · intro i
      exact (AlternatingPullbackSmooth.projection q).contDiff.comp_contDiffOn
        (NativeCompactCore.core_smooth (S a) i)
    · constructor
      · intro i k z hz
        apply ContinuousAlternatingMap.ext
        intro v
        change field A V B q Ro S a i (A.deck i k z) v = _
        rw [field_apply A V B q Ro S halt,Ra.deck_apply i k z hz,
          field_apply A V B q Ro S halt]
        have he := congrArg (fun t : NativeOrdered A.dimension q (V i) => t v)
          ((S a).property.2.1.1 i k z hz)
        exact he.trans (Ro.deck_apply i k z hz _ v)
      · intro f z hz
        apply ContinuousAlternatingMap.ext
        intro v
        change field A V B q Ro S a (A.targetChart f) (A.arrow f z) v = _
        rw [field_apply A V B q Ro S halt,Ra.overlap_apply f z hz,
          field_apply A V B q Ro S halt]
        have he := congrArg (fun t : NativeOrdered A.dimension q (V (A.targetChart f)) => t v)
          ((S a).property.2.1.2 f z hz)
        exact he.trans (Ro.overlap_apply f z hz _ v)
    · intro i z hz hp
      change AlternatingPullbackSmooth.projection q ((S a).val i z) = 0
      rw [hKsupport i z hz hp,map_zero]
    · intro i z hz
      change AlternatingPullbackSmooth.projection q ((S a).val i z) = 0
      rw [(S a).property.2.2.2 i z hz,map_zero]
  map_add' a b := by
    apply Subtype.ext
    funext i z
    change AlternatingPullbackSmooth.projection q ((S (a+b)).val i z) = _
    rw [S.map_add]
    exact (AlternatingPullbackSmooth.projection q).map_add _ _
  map_smul' c a := by
    apply Subtype.ext
    funext i z
    change AlternatingPullbackSmooth.projection q ((S (c • a)).val i z) = _
    rw [S.map_smul]
    exact (AlternatingPullbackSmooth.projection q).map_smul c _

include halt in
theorem core_readback (a : D) (i : A.Chart) (z : A.Model) :
    ((core A V B q Ro Ra S halt a).val i z).toContinuousMultilinearMap = (S a).val i z :=
  field_readback A V B q Ro S halt a i z

#print axioms core
#print axioms core_readback
end P053.NativeAlternatingCoreFromOrdered
