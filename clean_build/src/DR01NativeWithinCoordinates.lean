import DR01NativePullbackWithin
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeDGlobal

/-!
# Entire source-chart readback for the original SC01 within pullback

The target chart may vary point by point.  Local target-chart results are
patched on their genuine relative neighborhoods to give one result on the
entire source coordinate domain.  The exterior derivative is SC01.nativeRawD.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.NativeWithin

open SC01

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

def coordinateDomain (R : Set N) (p : N) : Set E' :=
  (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' R

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
variable {R : Set N} {f : N → M} (hf : ContMDiffOn J I ∞ f R) (p : N) (q : M)

local notation "e" => extChartAt J p
local notation "b" => extChartAt I q
local notation "V" => coordinateDomain J R p
local notation "U" => mapDomainWithin I J R f p q

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem mapDomainWithin_subset_coordinateDomain : U ⊆ V :=
  fun _ hz => ⟨hz.1.1, hz.2⟩

omit [IsManifold I ∞ M] in
include hf in
theorem mapDomainWithin_mem_coordinateNhds {z : E'} (hz : z ∈ U) : U ∈ 𝓝[V] z := by
  have he : ContMDiffOn 𝓘(ℝ, E') J ∞ (e).symm V :=
    (contMDiffOn_extChartAt_symm p).mono (fun _ hv => hv.1)
  have hfe : ContinuousOn (f ∘ (e).symm) V :=
    (hf.comp he (fun _ hv => hv.2)).continuousOn
  have hzV : z ∈ V := ⟨hz.1.1, hz.2⟩
  have hpre : (e).symm ⁻¹' (f ⁻¹' (b).source) ∈ 𝓝[V] z :=
    (hfe z hzV).preimage_mem_nhdsWithin ((isOpen_extChartAt_source q).mem_nhds hz.1.2)
  have heq : U = V ∩ (e).symm ⁻¹' (f ⁻¹' (b).source) := by
    ext w
    simp [mapDomainWithin, coordinateDomain, SC01.mapDomain, SC01.overlapDomain,
      and_left_comm, and_comm]
  rw [heq]
  exact inter_mem self_mem_nhdsWithin hpre

include hf in
theorem nativePullbackWithin_coordinate_smooth [FiniteDimensional ℝ E']
    (hR : UniqueMDiffOn J R) (k : ℕ) (a : NativeSmooth (M := M) I k) :
    ContDiffOn ℝ ∞
      (nativeCoordinate J k (rawPullbackWithin I J R f k a.val) p) V := by
  intro z hz
  let q := f ((e).symm z)
  have hq : f ((e).symm z) ∈ (extChartAt I q).source := mem_extChartAt_source q
  have hzU : z ∈ mapDomainWithin I J R f p q := ⟨⟨hz.1, hq⟩, hz.2⟩
  have hU := mapDomainWithin_unique I J hf p q hR
  exact (nativePullbackWithin_local_smooth I J hf p q hU k a z hzU).mono_of_mem_nhdsWithin
    (mapDomainWithin_mem_coordinateNhds I J hf p q hzU)

include hf in
/-- The same original SC01 exterior derivative commutes with the within
pullback when read in any source chart.  Nothing about the desired homotopy
identity is assumed. -/
theorem nativePullbackWithin_coordinate_D [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hR : UniqueMDiffOn J R) (hclR : R ⊆ closure (interior R))
    (k : ℕ) (a : NativeSmooth (M := M) I k) {z : E'} (hz : z ∈ V) :
    extDerivWithin
      (nativeCoordinate J k (rawPullbackWithin I J R f k a.val) p) V z =
      nativeCoordinate J (k + 1)
        (rawPullbackWithin I J R f (k + 1) (nativeRawD I k a.val)) p z := by
  let q := f ((e).symm z)
  let Uq := mapDomainWithin I J R f p q
  have hq : f ((e).symm z) ∈ (extChartAt I q).source := mem_extChartAt_source q
  have hzU : z ∈ Uq := ⟨⟨hz.1, hq⟩, hz.2⟩
  have hU := mapDomainWithin_unique I J hf p q hR
  have hclU := mapDomainWithin_closureInterior I J hf p q hclR
  have hd := (nativePullbackWithin_coordinate_smooth I J hf p hR k a z hz).differentiableWithinAt
    (by simp)
  have hfd := fderivWithin_subset
    (mapDomainWithin_subset_coordinateDomain I J p q (R := R) (f := f))
    (hU z hzU) hd
  calc
    _ = extDerivWithin
        (nativeCoordinate J k (rawPullbackWithin I J R f k a.val) p) Uq z := by
      unfold extDerivWithin
      rw [hfd]
    _ = (extDerivWithin (nativeCoordinate I k a.val q) (extChartAt I q).target
          (SC01.coordMap I J f p q z)).compContinuousLinearMap
          (fderivWithin ℝ (SC01.coordMap I J f p q) Uq z) :=
      nativePullbackWithin_local_D_on_domain I J hf p q hU hclU k a hzU
    _ = _ := by
      rw [nativeCoordinate_rawPullbackWithin I J hf p q hU (k + 1)
        (nativeRawD I k a.val) hzU]
      rw [nativeCoordinate_nativeRawD I k a q _ (coordMapWithin_maps I J p q hzU)]

#print axioms nativePullbackWithin_coordinate_smooth
#print axioms nativePullbackWithin_coordinate_D

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.NativeWithin
