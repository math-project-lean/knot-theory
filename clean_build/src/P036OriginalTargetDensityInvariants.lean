import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07CoefficientSmoothing

/-! Full native core invariants used by P036's density construction.
These results verify that the genuine SD projection and actual deck average
fix an existing compatible target core on every full uniformizer, including
its axis. They do not assert a smoothing approximation or A11 completion. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open NativeInvariantSmoothing
universe u v
variable {M : Type u} [TopologicalSpace M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
  (R2 : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)

theorem genuineProjection_fixes_full_core
    (s : ActualNativeCores.SelfDual A V B R2 H)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeSelfDualProjection A V H i x (s.val.val i x) = s.val.val i x := by
  unfold nativeSelfDualProjection
  rw [s.property i x hx, ← two_smul ℝ (s.val.val i x), smul_smul]
  norm_num

theorem actualDeckAverage_fixes_full_core
    (s : ActualNativeCores.SelfDual A V B R2 H)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeTensorAverage A V B 2 R2 i (s.val.val i) x = s.val.val i x := by
  exact nativeTensorAverage_fixes A V B 2 R2 i (s.val.val i)
    (fun g y hy => (NativeCompactCore.core_compatible s.val).1 i g y hy) x hx

theorem genuineAverageZero_fixes_full_core
    (s : ActualNativeCores.SelfDual A V B R2 H) (i : A.Chart) :
    nativeGenuineTensorAverageZero A V B H R2 i (s.val.val i) = s.val.val i := by
  classical
  funext x
  by_cases hx : x ∈ A.domain i
  · rw [nativeGenuineTensorAverageZero, if_pos hx, nativeGenuineTensorAverage,
      actualDeckAverage_fixes_full_core A V B R2 H s i x hx]
    exact genuineProjection_fixes_full_core A V B R2 H s i x hx
  · rw [nativeGenuineTensorAverageZero, if_neg hx,
      s.val.property.2.2.2 i x hx]

/-- The actual E07 operation is smooth on the full chart, not merely on
the complement of its isotropy axis. -/
theorem genuineAverageZero_full_smooth
    (s : ActualNativeCores.SelfDual A V B R2 H) (i : A.Chart) :
    ContDiffOn ℝ ∞
      (nativeGenuineTensorAverageZero A V B H R2 i (s.val.val i)) (A.domain i) :=
  nativeGenuineTensorAverageZero_smooth A V B H R2 i (s.val.val i)
    (NativeCompactCore.core_smooth s.val i)

/-- Existing overlap compatibility is retained by the literal projection
and average, with no new global positive-atlas premise. -/
theorem genuineAverageZero_full_overlap
    (s : ActualNativeCores.SelfDual A V B R2 H) (a : A.Arrow)
    (x : A.Model) (hx : x ∈ A.arrowDomain a) :
    nativeGenuineTensorAverageZero A V B H R2 (A.targetChart a)
        (s.val.val (A.targetChart a)) (A.arrow a x) =
      R2.overlap a x
        (nativeGenuineTensorAverageZero A V B H R2 (A.sourceChart a)
          (s.val.val (A.sourceChart a)) x) := by
  rw [genuineAverageZero_fixes_full_core A V B R2 H s,
    genuineAverageZero_fixes_full_core A V B R2 H s]
  exact (NativeCompactCore.core_compatible s.val).2 a x hx

theorem genuineAverageZero_common_support
    (R0 : NativeOrderedTensorData A V B 0)
    (s : ActualNativeCores.Target A V B R2 H R0) :
    ∃ K : Set M, IsCompact K ∧ ∀ i x, x ∈ A.domain i →
      A.projection i x ∉ K → s.1.val i x = 0 ∧
        nativeGenuineTensorAverageZero A V B H R2 i (s.2.val.val i) x = 0 := by
  obtain ⟨K,hK,h⟩ := ActualNativeCores.target_common_compact_support A V B R2 H R0 s
  refine ⟨K,hK,?_⟩
  intro i x hx hp
  rw [genuineAverageZero_fixes_full_core A V B R2 H s.2 i]
  exact h i x hx hp

#print axioms genuineProjection_fixes_full_core
#print axioms actualDeckAverage_fixes_full_core
#print axioms genuineAverageZero_fixes_full_core
#print axioms genuineAverageZero_full_smooth
#print axioms genuineAverageZero_full_overlap
#print axioms genuineAverageZero_common_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
