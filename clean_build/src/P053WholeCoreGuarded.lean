import P053RetainedScalarNative
import P053NativeGuardedProfile

/-! Finite internal refinement of the original core: every actual outer
cutoff lies inside the ORIGINAL eta=1 neighborhood. The original chi and eta
are retained in readbacks and support identities. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Filter
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053WholeCore
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.P002I02 Geometry.GG41Original Geometry.GG41Product
open GG39bOriginalNative GG39bOriginalWhole GG39bFixedGrid P053E28 P038.Cutoffs
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "A" => originalNativeAtlas S
local notation "chi" => scalar x d n S hn anchor B
local notation "eta" => largerGuard x d n S hn anchor B

theorem original_core_scalar_range (v : CoreIndex x d n S hn anchor B)
    (q : Completion.Ambient d.disk) : 0 ≤ chi (.inl v) q ∧ chi (.inl v) q ≤ 1 := by
  have h0 : 0 ≤ chi (.inl v) q := GG39bOriginalPartition.scalar_nonnegative x d n S hn B.D
    (sameBandLevels x d n S hn anchor B) v q
  have hv : (Sum.inl v : FamilyIndex x d n S hn anchor B) ∈
      P053E28OriginalWhole.pointIndices x d n S hn anchor B q := by
    simp [P053E28OriginalWhole.pointIndices]
  have hsq : chi (.inl v) q ^ 2 ≤ 1 := by
    calc
      chi (.inl v) q ^ 2 ≤ ∑ w ∈ P053E28OriginalWhole.pointIndices x d n S hn anchor B q,
        chi w q ^ 2 := Finset.single_le_sum
          (f := fun w : FamilyIndex x d n S hn anchor B => chi w q ^ 2)
          (fun w _ => sq_nonneg _) hv
      _ = 1 := P053E28OriginalWhole.point_square_sum x d n S hn anchor B q
  exact ⟨h0,by nlinarith⟩

def refinedChart (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) : (A).Chart := by
  letI := S.completion.ambientT2
  exact (GG39bNativeLocallyFinite.closures A (tsupport (eta (.inl v)))
    (largerGuard_compact x d n S hn anchor B (.inl v))).chart a

def guardedNested (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) :
    letI := S.completion.ambientT2
    NestedCutoffs A (refinedChart x d n S hn anchor B v a) (∅ : Set (A).Model) := by
  letI := S.completion.ambientT2
  exact _root_.P053.NativeGuardedProfile.nested A (refinedChart x d n S hn anchor B v a)
    (compactAtlasPartitionCutoff A (tsupport (eta (.inl v)))
      (largerGuard_compact x d n S hn anchor B (.inl v)) (originalNativeAtlas_lift_complete S) a)
    (chi (.inl v)) (eta (.inl v))
    (P053RetainedScalar.original_core_scalar_smooth x d n S hn anchor B v _)
    (original_core_scalar_range x d n S hn anchor B v)
    (guard_one_nhds x d n S hn anchor B (.inl v))

theorem guarded_inner_readback (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (z : (A).Model)
    (hz : z ∈ (A).domain (refinedChart x d n S hn anchor B v a)) :
    letI := S.completion.ambientT2
    (guardedNested x d n S hn anchor B v a).inner.value z =
      refinedChi x d n S hn anchor B v a ((A).projection (refinedChart x d n S hn anchor B v a) z) := by
  letI := S.completion.ambientT2
  rw [show (guardedNested x d n S hn anchor B v a).inner.value z =
    (compactAtlasPartitionCutoff A (tsupport (eta (.inl v)))
      (largerGuard_compact x d n S hn anchor B (.inl v)) (originalNativeAtlas_lift_complete S) a).value z *
        chi (.inl v) ((A).projection (refinedChart x d n S hn anchor B v a) z) from
    _root_.P053.NativeGuardedProfile.profile_on A _ _ _ z hz]
  rw [show (compactAtlasPartitionCutoff A (tsupport (eta (.inl v)))
      (largerGuard_compact x d n S hn anchor B (.inl v)) (originalNativeAtlas_lift_complete S) a).value z =
      innerChi x d n S hn anchor B v a ((A).projection (refinedChart x d n S hn anchor B v a) z) from
    compactAtlasNativeChi_readback A _ _ a z hz]
  exact mul_comm _ _

theorem guarded_outer_original_factor (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (z : (A).Model) :
    letI := S.completion.ambientT2
    (guardedNested x d n S hn anchor B v a).outer.value z =
      eta (.inl v) ((A).projection (refinedChart x d n S hn anchor B v a) z) *
        (guardedNested x d n S hn anchor B v a).outer.value z := by
  letI := S.completion.ambientT2
  exact _root_.P053.NativeGuardedProfile.outer_original_guard A _ _ _ _ _ _ _ z

theorem guarded_outer_support_original (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) :
    letI := S.completion.ambientT2
    (A).projection (refinedChart x d n S hn anchor B v a) ''
      (guardedNested x d n S hn anchor B v a).outer.carrier ⊆ tsupport (eta (.inl v)) := by
  letI := S.completion.ambientT2
  exact _root_.P053.NativeGuardedProfile.outer_support_original A _ _ _ _ _ _ _

theorem refinedChi_smooth (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (j : (A).Chart) :
    ContDiffOn ℝ ∞ (refinedChi x d n S hn anchor B v a ∘ (A).projection j) ((A).domain j) :=
  (P053RetainedScalar.original_core_scalar_smooth x d n S hn anchor B v j).mul
    (innerChi_smooth x d n S hn anchor B v a j)

theorem refinedEta_smooth (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (j : (A).Chart) :
    ContDiffOn ℝ ∞ (refinedEta x d n S hn anchor B v a ∘ (A).projection j) ((A).domain j) :=
  (P053RetainedScalar.original_core_guard_smooth x d n S hn anchor B v j).mul
    (innerEta_smooth x d n S hn anchor B v a j)

#print axioms guarded_inner_readback
#print axioms guarded_outer_original_factor
#print axioms guarded_outer_support_original
#print axioms refinedChi_smooth
#print axioms refinedEta_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053WholeCore
