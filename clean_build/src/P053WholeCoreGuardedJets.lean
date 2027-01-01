import P053WholeCoreGuarded
import P053NativeGuardedReadback

/-! Readbacks and finite jets of the actual internally refined core maps.
Every enlarged carrier and its jets stay in the original enlarged support. -/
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

theorem guarded_inner_coarse (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) :
    letI := S.completion.ambientT2
    coarseCutoff (guardedNested x d n S hn anchor B v a).inner =
      refinedChi x d n S hn anchor B v a := by
  letI := S.completion.ambientT2
  have h := _root_.P053.NativeGuardedProfile.inner_coarse A
    (refinedChart x d n S hn anchor B v a)
    (compactAtlasPartitionCutoff A (tsupport (eta (.inl v)))
      (largerGuard_compact x d n S hn anchor B (.inl v)) (originalNativeAtlas_lift_complete S) a)
    (chi (.inl v))
    (P053RetainedScalar.original_core_scalar_smooth x d n S hn anchor B v _)
    (original_core_scalar_range x d n S hn anchor B v)
  rw [compactAtlasPartition_coarse] at h
  exact h

theorem guarded_outer_jet_original (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (m : ℕ) (z : (A).Model) :
    letI := S.completion.ambientT2
    iteratedFDeriv ℝ m (guardedNested x d n S hn anchor B v a).outer.value z =
      iteratedFDeriv ℝ m (fun y => eta (.inl v)
        ((A).projection (refinedChart x d n S hn anchor B v a) y) *
        (guardedNested x d n S hn anchor B v a).outer.value y) z := by
  letI := S.completion.ambientT2
  exact _root_.P053.NativeGuardedProfile.outer_jet_original_guard A _ _ _ _ _ _ _ m z

theorem guarded_outer_jet_support_original (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (m : ℕ) :
    letI := S.completion.ambientT2
    (A).projection (refinedChart x d n S hn anchor B v a) ''
      tsupport (iteratedFDeriv ℝ m (guardedNested x d n S hn anchor B v a).outer.value) ⊆
      tsupport (eta (.inl v)) := by
  letI := S.completion.ambientT2
  exact _root_.P053.NativeGuardedProfile.outer_jet_support_original A _ _ _ _ _ _ _ m

theorem guarded_finite_jets (v : CoreIndex x d n S hn anchor B)
    (a : InnerIndex x d n S hn anchor B v) (m : ℕ) :
    letI := S.completion.ambientT2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : (A).Model,
      ‖iteratedFDeriv ℝ j (guardedNested x d n S hn anchor B v a).inner.value z‖ +
      ‖iteratedFDeriv ℝ j (guardedNested x d n S hn anchor B v a).middle.value z‖ +
      ‖iteratedFDeriv ℝ j (guardedNested x d n S hn anchor B v a).outer.value z‖ ≤ C := by
  letI := S.completion.ambientT2
  exact _root_.P053.NativeGuardedProfile.nested_finite_jets A _ _ _ _ _ _ _ m

theorem guarded_original_square (v : CoreIndex x d n S hn anchor B)
    (q : Completion.Ambient d.disk) :
    letI := S.completion.ambientT2
    ∑ a, coarseCutoff (guardedNested x d n S hn anchor B v a).inner q ^ 2 = chi (.inl v) q ^ 2 := by
  letI := S.completion.ambientT2
  simp only [guarded_inner_coarse]
  exact refined_square_sum x d n S hn anchor B v q

#print axioms guarded_inner_coarse
#print axioms guarded_outer_jet_original
#print axioms guarded_outer_jet_support_original
#print axioms guarded_finite_jets
#print axioms guarded_original_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053WholeCore
