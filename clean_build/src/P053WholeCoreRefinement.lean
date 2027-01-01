import P053E28WholeFamily
import P053E28Compact
import P053RetainedPacketLaws

/-! Internal finite refinement of each unchanged original GG39b core guard.
The actual original native atlas supplies the inner partition; regrouping
recovers every original outer square and leaves both original tails intact. -/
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
open GG39bOriginalNative GG39bOriginalWhole GG39bFixedGrid P053E28
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "A" => originalNativeAtlas S
local notation "chi" => scalar x d n S hn anchor B
local notation "eta" => largerGuard x d n S hn anchor B

abbrev InnerIndex (v : CoreIndex x d n S hn anchor B) :=
  letI := S.completion.ambientT2
  CompactAtlasIndex A (tsupport (eta (.inl v)))
    (largerGuard_compact x d n S hn anchor B (.inl v))

def innerChi (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) : Completion.Ambient d.disk → ℝ := by
  letI := S.completion.ambientT2
  exact compactAtlasChi A (tsupport (eta (.inl v)))
    (largerGuard_compact x d n S hn anchor B (.inl v)) a

def innerEta (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) : Completion.Ambient d.disk → ℝ := by
  letI := S.completion.ambientT2
  exact compactAtlasEta A (tsupport (eta (.inl v)))
    (largerGuard_compact x d n S hn anchor B (.inl v)) a

def refinedChi (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (q : Completion.Ambient d.disk) : ℝ :=
  chi (.inl v) q * innerChi x d n S hn anchor B v a q

def refinedEta (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (q : Completion.Ambient d.disk) : ℝ :=
  eta (.inl v) q * innerEta x d n S hn anchor B v a q

theorem original_scalar_in_guard (v : CoreIndex x d n S hn anchor B) :
    tsupport (chi (.inl v)) ⊆ tsupport (eta (.inl v)) := by
  intro q hq
  have h := ((guard_one_nhds x d n S hn anchor B (.inl v)).filter_mono
    (nhds_le_nhdsSet hq)).self_of_nhds
  exact subset_tsupport _ (by change eta (.inl v) q ≠ 0; rw [h]; exact one_ne_zero)

theorem inner_square_sum (v : CoreIndex x d n S hn anchor B)
    (q : Completion.Ambient d.disk) (hq : q ∈ tsupport (eta (.inl v))) :
    ∑ a, innerChi x d n S hn anchor B v a q ^ 2 = 1 := by
  letI := S.completion.ambientT2
  exact compactAtlasChi_square_sum A _ (largerGuard_compact x d n S hn anchor B (.inl v)) q hq

theorem refined_square_sum (v : CoreIndex x d n S hn anchor B)
    (q : Completion.Ambient d.disk) :
    ∑ a, refinedChi x d n S hn anchor B v a q ^ 2 = chi (.inl v) q ^ 2 := by
  by_cases h : chi (.inl v) q = 0
  · simp only [refinedChi,h,zero_mul,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
  · have hq := original_scalar_in_guard x d n S hn anchor B v (subset_tsupport _ h)
    simp only [refinedChi,mul_pow,← Finset.mul_sum,
      inner_square_sum x d n S hn anchor B v q hq,mul_one]

theorem refined_guard_one_nhds (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) :
    ∀ᶠ q in 𝓝ˢ (tsupport (refinedChi x d n S hn anchor B v a)),
      refinedEta x d n S hn anchor B v a q = 1 := by
  letI := S.completion.ambientT2
  apply eventually_nhdsSet_iff_forall.mpr
  intro q hq
  have ho := (guard_one_nhds x d n S hn anchor B (.inl v)).filter_mono
    (nhds_le_nhdsSet (tsupport_mul_subset_left hq))
  have hi := (compactAtlasEta_one_nhds A _
    (largerGuard_compact x d n S hn anchor B (.inl v)) a).filter_mono
      (nhds_le_nhdsSet (tsupport_mul_subset_right hq))
  filter_upwards [ho,hi] with z hz hzi
  exact (congrArg₂ (· * ·) hz hzi).trans (mul_one 1)

theorem innerChi_smooth (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (j : (originalNativeAtlas S).Chart) :
    ContDiffOn ℝ ∞ (innerChi x d n S hn anchor B v a ∘ (originalNativeAtlas S).projection j)
      ((originalNativeAtlas S).domain j) := by
  letI := S.completion.ambientT2
  exact compactAtlasChi_smooth A _ (largerGuard_compact x d n S hn anchor B (.inl v))
    (originalNativeAtlas_lift_complete S) a j

theorem innerEta_smooth (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (j : (originalNativeAtlas S).Chart) :
    ContDiffOn ℝ ∞ (innerEta x d n S hn anchor B v a ∘ (originalNativeAtlas S).projection j)
      ((originalNativeAtlas S).domain j) := by
  letI := S.completion.ambientT2
  exact compactAtlasEta_smooth A _ (largerGuard_compact x d n S hn anchor B (.inl v))
    (originalNativeAtlas_lift_complete S) a j

theorem whole_point_square_refined (q : Completion.Ambient d.disk) :
    (∑ v : CoreIndex x d n S hn anchor B,
      ∑ a, refinedChi x d n S hn anchor B v a q ^ 2) +
      (∑ ik ∈ ((Finset.univ : Finset (TailIndex x d n hn)).product
        (activeGrid (actualAttachedTime d.disk q))), chi (.inr ik) q ^ 2) = 1 := by
  simp only [refined_square_sum]
  have h := P053E28OriginalWhole.point_square_sum x d n S hn anchor B q
  simpa only [P053E28OriginalWhole.pointIndices,Finset.sum_disjSum] using h

#print axioms refined_square_sum
#print axioms refined_guard_one_nhds
#print axioms innerChi_smooth
#print axioms whole_point_square_refined
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053WholeCore
