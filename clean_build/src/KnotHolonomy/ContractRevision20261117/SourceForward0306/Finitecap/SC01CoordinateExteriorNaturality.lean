import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativePullbackCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01AlternatingPullbackSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable {f : N → M} (hf : ContMDiff J I ∞ f) (p : N) (q : M)
variable [IsManifold I ∞ M] [IsManifold J ∞ N]
local notation "e" => extChartAt J p
local notation "b" => extChartAt I q
local notation "U" => mapDomain I J f p q
local notation "C" => coordMap I J f p q
local notation "pb" => rawPullback I J f

include hf in
theorem nativePullback_local_smooth [FiniteDimensional ℝ E']
    (k : ℕ) (a : NativeSmooth (M := M) I k) :
    ContDiffOn ℝ ∞ (nativeCoordinate J k (pb k a.val) p) U := by
  have hC := coordMap_contDiffOn I J hf p q
  have hU := overlapDomain_unique J p (mapDomain_open_preimage I J hf q)
  exact (contDiffOn_alternatingPullback
    ((a.property q).comp hC (coordMap_maps I J (f := f) p q)) (hC.fderivWithin hU (by simp))).congr
    (fun _ hz => nativeCoordinate_rawPullback I J hf p q k a.val hz)

include hf in
theorem nativePullback_local_D_on_overlap
    (k : ℕ) (a : NativeSmooth (M := M) I k) (z : E') (hz : z ∈ U) :
    extDerivWithin (nativeCoordinate J k (pb k a.val) p) U z =
      (extDerivWithin (nativeCoordinate I k a.val q) (b).target (C z)).compContinuousLinearMap
        (fderivWithin ℝ C U z) := by
  have hU := overlapDomain_unique J p (mapDomain_open_preimage I J hf q)
  have hcl := overlapDomain_closureInterior J p (mapDomain_open_preimage I J hf q) hz
  have hC := coordMap_contDiffOn I J hf p q
  have ht := coordMap_maps I J (f := f) p q
  have heq : EqOn (nativeCoordinate J k (pb k a.val) p)
      (fun w => (nativeCoordinate I k a.val q (C w)).compContinuousLinearMap (fderivWithin ℝ C U w)) U :=
    fun w hw => nativeCoordinate_rawPullback I J hf p q k a.val hw
  rw [extDerivWithin_congr' heq hz]
  exact extDerivWithin_pullback ((a.property q _ (ht hz)).differentiableWithinAt (by simp))
    (hC _ hz) (by simp) hU hcl hz ht

include hf in
theorem nativePullback_local_D [FiniteDimensional ℝ E']
    (k : ℕ) (a : NativeSmooth (M := M) I k) (z : E') (hz : z ∈ U) :
    extDerivWithin (nativeCoordinate J k (pb k a.val) p) (e).target z =
      (extDerivWithin (nativeCoordinate I k a.val q) (b).target (C z)).compContinuousLinearMap
        (fderivWithin ℝ C U z) := by
  have hU : U ∈ nhdsWithin z (e).target :=
    (nhdsWithin_mono _ (extChartAt_target_subset_range p))
      (overlapDomain_mem_nhdsWithin J p (mapDomain_open_preimage I J hf q) hz)
  have hDiff := overlapDomain_unique J p (mapDomain_open_preimage I J hf q) z hz
  have ha := ((nativePullback_local_smooth I J hf p q k a z hz).mono_of_mem_nhdsWithin hU).differentiableWithinAt
    (by simp)
  have hfd := fderivWithin_subset (show U ⊆ (e).target from inter_subset_left) hDiff ha
  calc
    _ = extDerivWithin (nativeCoordinate J k (pb k a.val) p) U z := by
      unfold extDerivWithin
      rw [hfd]
    _ = _ := nativePullback_local_D_on_overlap I J hf p q k a z hz

#print axioms nativePullback_local_smooth
#print axioms nativePullback_local_D
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
