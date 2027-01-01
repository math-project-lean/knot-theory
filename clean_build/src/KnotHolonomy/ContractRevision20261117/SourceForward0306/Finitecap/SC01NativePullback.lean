import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeComplex
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N] [FiniteDimensional ℝ E']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable {f : N → M} (hf : ContMDiff J I ∞ f)
variable [IsManifold I ∞ M] [IsManifold J ∞ N]

include hf in
theorem nativePullback_smooth (k : ℕ) (a : NativeSmooth (M := M) I k) :
    rawPullback I J f k a.val ∈ NativeSmooth (M := N) J k := by
  intro p z hz
  let e := extChartAt J p
  let q := f (e.symm z)
  have hq := mem_extChartAt_source (I := I) q
  have hU : z ∈ mapDomain I J f p q := ⟨hz,hq⟩
  have hN : mapDomain I J f p q ∈ nhdsWithin z e.target :=
    (nhdsWithin_mono _ (extChartAt_target_subset_range p))
      (overlapDomain_mem_nhdsWithin J p (mapDomain_open_preimage I J hf q) hU)
  exact (nativePullback_local_smooth I J hf p q k a z hU).mono_of_mem_nhdsWithin hN

def nativeSmoothPullback (k : ℕ) :
    NativeSmooth (M := M) I k →ₗ[ℂ] NativeSmooth (M := N) J k :=
  ((rawPullback I J f k).comp (NativeSmooth (M := M) I k).subtype).codRestrict
    (NativeSmooth (M := N) J k) (nativePullback_smooth I J hf k)

theorem nativeD_pullback (k : ℕ) :
    (nativeD J k).comp (nativeSmoothPullback I J hf k) =
      (nativeSmoothPullback I J hf (k+1)).comp (nativeD I k) := by
  ext a : 1
  apply Subtype.ext
  funext p
  apply nativeCoordinate_center_injective J _ p
  let e := extChartAt J p
  let q := f p
  let z := e p
  have hps : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hps
  have hq : q ∈ (extChartAt I q).source := mem_extChartAt_source q
  have hsec : e.symm z = p := e.left_inv hps
  have hU : z ∈ mapDomain I J f p q := by
    refine ⟨hz, ?_⟩
    change f (e.symm z) ∈ (extChartAt I q).source
    rwa [hsec]
  change nativeCoordinate J (k+1) (nativeRawD J k (nativeSmoothPullback I J hf k a).val) p z =
      nativeCoordinate J (k+1) (rawPullback I J f (k+1) (nativeD I k a).val) p z
  rw [nativeCoordinate_nativeRawD J k _ p z hz, nativeCoordinate_rawPullback I J hf p q _ _ hU]
  change extDerivWithin (nativeCoordinate J k (rawPullback I J f k a.val) p) e.target z =
    (nativeCoordinate I (k+1) (nativeRawD I k a.val) q (coordMap I J f p q z)).compContinuousLinearMap _
  rw [nativeCoordinate_nativeRawD I k a q _ (coordMap_maps I J (f := f) p q hU)]
  exact nativePullback_local_D I J hf p q k a z hU

#print axioms nativeSmoothPullback
#print axioms nativeD_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
