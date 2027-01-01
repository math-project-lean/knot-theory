import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06LocalizedNativePullback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open SC01
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N] [FiniteDimensional ℝ E']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable [IsManifold I ∞ M] [IsManifold J ∞ N]
variable (S : TopologicalSpace.Opens N) (f : N → M) (hf : ContMDiffOn J I ∞ f S)
variable (w : N → ℝ) (hw : ContMDiff J 𝓘(ℝ,ℝ) ∞ w)
variable (hzero : ∀ y ∉ S, ∀ᶠ v in 𝓝 y, w v = 0)
def weightedRaw (k : ℕ) (a : PointForms (M:=M) I k) : PointForms (M:=N) J k :=
  fun y => w y • (rawPullback I J f k a y)
theorem weighted_coordinate (k : ℕ) (a : PointForms (M:=M) I k) (p : N) (z : E') :
    nativeCoordinate J k (weightedRaw I J f w k a) p z =
      w ((extChartAt J p).symm z) • nativeCoordinate J k (rawPullback I J f k a) p z := rfl
include hw hf hzero in
theorem weightedNative_smooth (k : ℕ) (a : NativeSmooth (M:=M) I k) :
    weightedRaw I J f w k a.val ∈ NativeSmooth (M:=N) J k := by
  intro p z hz
  let e := extChartAt J p
  let y := e.symm z
  have hfun : nativeCoordinate J k (weightedRaw I J f w k a.val) p =
    fun u => w (e.symm u) • nativeCoordinate J k (rawPullback I J f k a.val) p u :=
      funext (weighted_coordinate I J f w k a.val p)
  rw [hfun]
  by_cases hy : y ∈ S
  · let q := f y
    have hdom : z ∈ locDomain I J f (S : Set N) p q := ⟨hz,hy,mem_extChartAt_source _⟩
    have hN : locDomain I J f (S : Set N) p q ∈ nhdsWithin z e.target :=
      (nhdsWithin_mono _ (extChartAt_target_subset_range p))
        (overlapDomain_mem_nhdsWithin J p (loc_preimage I J S.isOpen hf q) hdom)
    have hr := ((loc_raw_smooth I J S.isOpen hf p q k a) z hdom).mono_of_mem_nhdsWithin hN
    have hs : ContDiffOn ℝ ∞ (fun u => w (e.symm u)) e.target :=
      (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I:=J) (n:=∞) p)).contDiffOn
    exact (hs z hz).smul hr
  · have h := ((contMDiffOn_extChartAt_symm (I:=J) (n:=∞) p).continuousOn z hz).eventually (hzero y hy)
    have he : (fun u => w (e.symm u) • nativeCoordinate J k (rawPullback I J f k a.val) p u)
      =ᶠ[nhdsWithin z e.target] fun _ => 0 := by
      filter_upwards [h] with u hu; rw [hu]; ext v
      exact zero_smul ℝ (nativeCoordinate J k (rawPullback I J f k a.val) p u v)
    exact contDiffWithinAt_const.congr_of_eventuallyEq he (by
      change w y • _ = _; rw [((hzero y hy).self_of_nhds : w y = 0)]; ext v
      exact zero_smul ℝ (nativeCoordinate J k (rawPullback I J f k a.val) p z v))
def weightedNative (k : ℕ) : NativeSmooth (M:=M) I k →ₗ[ℂ] NativeSmooth (M:=N) J k where
  toFun a := ⟨_,weightedNative_smooth I J S f hf w hw hzero k a⟩
  map_add' a b := by
    apply Subtype.ext; funext p; ext v
    exact smul_add (w p) ((rawPullback I J f k a.val p) v) ((rawPullback I J f k b.val p) v)
  map_smul' c a := by
    apply Subtype.ext; funext p; ext v
    exact smul_comm (w p) c ((rawPullback I J f k a.val p) v)
#print axioms weightedNative_smooth
#print axioms weightedNative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
