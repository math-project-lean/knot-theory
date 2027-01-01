import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeOverlapDomain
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

def mapDomain (f : N → M) (p : N) (q : M) :=
  overlapDomain J p (f ⁻¹' (extChartAt I q).source)

def coordMap (f : N → M) (p : N) (q : M) : E' → E :=
  extChartAt I q ∘ f ∘ (extChartAt J p).symm

include hf in
theorem mapDomain_open_preimage : IsOpen (f ⁻¹' (b).source) :=
  (isOpen_extChartAt_source q).preimage hf.continuous

theorem coordMap_maps : MapsTo (coordMap I J f p q) (mapDomain I J f p q) (b).target :=
  fun _ hz => (b).map_source hz.2

include hf in
theorem coordMap_contDiffOn :
    ContDiffOn ℝ ∞ (coordMap I J f p q) (mapDomain I J f p q) := by
  let U := mapDomain I J f p q
  have hs : ContMDiffOn 𝓘(ℝ,E') J ∞ (e).symm U :=
    (contMDiffOn_extChartAt_symm p).mono (fun _ hz => hz.1)
  have hfs : ContMDiffOn 𝓘(ℝ,E') I ∞ (f ∘ (e).symm) U := hf.comp_contMDiffOn hs
  have hb : ContMDiffOn I 𝓘(ℝ,E) ∞ b (b).source := by
    have hsrc : (b).source = (chartAt H q).source := by simp [extChartAt]
    rw [hsrc]
    exact contMDiffOn_extChartAt (I := I) (x := q) (n := ∞)
  exact (hb.comp hfs (fun _ hz => hz.2)).contDiffOn

include hf in
theorem coordMap_fderiv {z : E'} (hz : z ∈ mapDomain I J f p q) :
    fderivWithin ℝ (coordMap I J f p q) (mapDomain I J f p q) z =
      (mfderiv I 𝓘(ℝ,E) b (f ((e).symm z))).comp
        ((mfderiv J I f ((e).symm z)).comp
          (mfderivWithin 𝓘(ℝ,E') J (e).symm (range J) z)) := by
  let U := mapDomain I J f p q
  have hd : UniqueDiffWithinAt ℝ U z :=
    overlapDomain_unique J p (mapDomain_open_preimage I J hf q) z hz
  have hds : UniqueMDiffWithinAt 𝓘(ℝ,E') U z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hd
  have hm : MDifferentiableWithinAt 𝓘(ℝ,E') J (e).symm (range J) z :=
    mdifferentiableWithinAt_extChartAt_symm hz.1
  have h₁ : HasMFDerivWithinAt 𝓘(ℝ,E') J (e).symm U z
      (mfderivWithin 𝓘(ℝ,E') J (e).symm (range J) z) :=
    hm.hasMFDerivWithinAt.mono (fun _ hu => extChartAt_target_subset_range p hu.1)
  have h₂ := (hf.contMDiffAt : ContMDiffAt J I ∞ f ((e).symm z)).mdifferentiableAt (by simp)
  have hb : ContMDiffOn I 𝓘(ℝ,E) ∞ b (b).source := by
    have hsrc : (b).source = (chartAt H q).source := by simp [extChartAt]
    rw [hsrc]
    exact contMDiffOn_extChartAt (I := I) (x := q) (n := ∞)
  have h₃ := (hb.contMDiffAt ((isOpen_extChartAt_source q).mem_nhds hz.2)).mdifferentiableAt (by simp)
  have h := h₃.hasMFDerivAt.comp_hasMFDerivWithinAt z
    (h₂.hasMFDerivAt.comp_hasMFDerivWithinAt z h₁)
  have H := h.mfderivWithin hds
  rw [mfderivWithin_eq_fderivWithin] at H
  exact H

#print axioms coordMap_fderiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
