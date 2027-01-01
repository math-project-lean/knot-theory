import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativePullback
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open SC01
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable {f : N → M} {S : Set N} (hS : IsOpen S) (hf : ContMDiffOn J I ∞ f S) (p : N) (q : M)
variable [IsManifold I ∞ M] [IsManifold J ∞ N]
local notation "e" => extChartAt J p
local notation "b" => extChartAt I q


def locDomain (f : N → M) (S : Set N) (p : N) (q : M) :=
  overlapDomain J p (S ∩ f ⁻¹' (extChartAt I q).source)
local notation "Ldom" => locDomain I J f S p q
include hS hf in
theorem loc_preimage : IsOpen (S ∩ f ⁻¹' (extChartAt I q).source) :=
  hf.continuousOn.isOpen_inter_preimage hS (isOpen_extChartAt_source q)
theorem loc_maps : MapsTo (coordMap I J f p q) Ldom (b).target :=
  fun _ hz => (b).map_source hz.2.2
include hf in
theorem loc_contDiffOn :
    ContDiffOn ℝ ∞ (coordMap I J f p q) (locDomain I J f S p q) := by
  let U := locDomain I J f S p q
  have hs : ContMDiffOn 𝓘(ℝ,E') J ∞ (e).symm U :=
    (contMDiffOn_extChartAt_symm p).mono (fun _ hz => hz.1)
  have hfs : ContMDiffOn 𝓘(ℝ,E') I ∞ (f ∘ (e).symm) U := hf.comp hs (fun _ hz => hz.2.1)
  have hb : ContMDiffOn I 𝓘(ℝ,E) ∞ b (b).source := by
    have hsrc : (b).source = (chartAt H q).source := by simp [extChartAt]
    rw [hsrc]
    exact contMDiffOn_extChartAt (I := I) (x := q) (n := ∞)
  exact (hb.comp hfs (fun _ hz => hz.2.2)).contDiffOn

include hS hf in
theorem loc_fderiv {z : E'} (hz : z ∈ locDomain I J f S p q) :
    fderivWithin ℝ (coordMap I J f p q) (locDomain I J f S p q) z =
      (mfderiv I 𝓘(ℝ,E) b (f ((e).symm z))).comp
        ((mfderiv J I f ((e).symm z)).comp
          (mfderivWithin 𝓘(ℝ,E') J (e).symm (range J) z)) := by
  let U := locDomain I J f S p q
  have hd : UniqueDiffWithinAt ℝ U z :=
    overlapDomain_unique J p (loc_preimage I J hS hf q) z hz
  have hds : UniqueMDiffWithinAt 𝓘(ℝ,E') U z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hd
  have hm : MDifferentiableWithinAt 𝓘(ℝ,E') J (e).symm (range J) z :=
    mdifferentiableWithinAt_extChartAt_symm hz.1
  have h₁ : HasMFDerivWithinAt 𝓘(ℝ,E') J (e).symm U z
      (mfderivWithin 𝓘(ℝ,E') J (e).symm (range J) z) :=
    hm.hasMFDerivWithinAt.mono (fun _ hu => extChartAt_target_subset_range p hu.1)
  have h₂ := ((hf _ hz.2.1).contMDiffAt (hS.mem_nhds hz.2.1)).mdifferentiableAt (by simp)
  have hb : ContMDiffOn I 𝓘(ℝ,E) ∞ b (b).source := by
    have hsrc : (b).source = (chartAt H q).source := by simp [extChartAt]
    rw [hsrc]
    exact contMDiffOn_extChartAt (I := I) (x := q) (n := ∞)
  have h₃ := (hb.contMDiffAt ((isOpen_extChartAt_source q).mem_nhds hz.2.2)).mdifferentiableAt (by simp)
  have h := h₃.hasMFDerivAt.comp_hasMFDerivWithinAt z
    (h₂.hasMFDerivAt.comp_hasMFDerivWithinAt z h₁)
  have H := h.mfderivWithin hds
  rw [mfderivWithin_eq_fderivWithin] at H
  exact H

include hf hS in
theorem loc_rawCoordinate (k : ℕ) (a : PointForms (M := M) I k)
    {z : E'} (hz : z ∈ locDomain I J f S p q) :
    nativeCoordinate J k (rawPullback I J f k a) p z =
      (nativeCoordinate I k a q (coordMap I J f p q z)).compContinuousLinearMap
      (fderivWithin ℝ (coordMap I J f p q) (locDomain I J f S p q) z) := by
  let y := (e).symm z
  let w := b (f y)
  have hw : w ∈ (b).target := (b).map_source hz.2.2
  have hwy : (b).symm w = f y := (b).left_inv hz.2.2
  have hdf := loc_fderiv I J hS hf p q hz
  have hId' := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := q) hw
  change mfderivWithin 𝓘(ℝ,E) I (b).symm (range I) w ∘SL mfderiv I 𝓘(ℝ,E) b ((b).symm w) =
    ContinuousLinearMap.id ℝ (TangentSpace I ((b).symm w)) at hId'
  rw [hwy] at hId'
  let P := mfderivWithin 𝓘(ℝ,E') J (e).symm (range J) z
  let Q := mfderiv J I f y
  let A := mfderiv I 𝓘(ℝ,E) b (f y)
  let B := mfderivWithin 𝓘(ℝ,E) I (b).symm (range I) w
  ext v
  change ((a (f y)).compContinuousLinearMap Q).compContinuousLinearMap
      (P ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) v =
    ((a ((b).symm w)).compContinuousLinearMap
      (B ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm.toContinuousLinearMap)).compContinuousLinearMap
        (fderivWithin ℝ (coordMap I J f p q) (locDomain I J f S p q) z) v
  rw [hwy, hdf]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (a (f y))
  funext i
  -- TangentSpace is the original real model fiber; both coordinate
  -- identifications here are the canonical identity of the model space.
  change Q (P (v i)) = B (A (Q (P (v i))))
  exact (congrArg (fun L : TangentSpace I (f y) →L[ℝ] TangentSpace I (f y) =>
    L (Q (P (v i)))) hId').symm


include hf hS in
theorem loc_raw_smooth [FiniteDimensional ℝ E'] (k : ℕ) (a : NativeSmooth (M:=M) I k) :
    ContDiffOn ℝ ∞ (nativeCoordinate J k (rawPullback I J f k a.val) p) Ldom := by
  have hC := loc_contDiffOn I J hf p q
  have hu := overlapDomain_unique J p (loc_preimage I J hS hf q)
  exact (contDiffOn_alternatingPullback
    ((a.property q).comp hC (loc_maps I J (f:=f) (S:=S) p q)) (hC.fderivWithin hu (by simp))).congr
    (fun _ hz => loc_rawCoordinate I J hS hf p q k a.val hz)
#print axioms loc_raw_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
