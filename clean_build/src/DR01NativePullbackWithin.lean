import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01CoordinateExteriorNaturality
import DR01CylinderDomain

/-!
# SC01's original pullback in a source domain

This extends the original SC01 coordinate calculation to `ContMDiffOn` and
`mfderivWithin`.  Both the form carrier and the local exterior derivative are
the original SC01 objects.  The source domain is retained literally.

The geometric hypotheses about the coordinate domain (unique derivatives and
closure of its interior) have to be discharged for the actual time cylinder.
They do not assume any integral or homotopy identity.  This file alone does
not establish the actual DR01 contraction or its consumer.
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

/-- The same original coordinate overlap, restricted to the actual domain. -/
def mapDomainWithin (R : Set N) (f : N → M) (p : N) (q : M) : Set E' :=
  SC01.mapDomain I J f p q ∩ (extChartAt J p).symm ⁻¹' R

/-- Pullback on SC01's original pointwise carrier using `mfderivWithin R`. -/
def rawPullbackWithin (R : Set N) (f : N → M) (k : ℕ)
    (a : PointForms (M := M) I k) : PointForms (M := N) J k :=
  fun p => (a (f p)).compContinuousLinearMap (mfderivWithin J I f R p)

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
variable {R : Set N} {f : N → M} (hf : ContMDiffOn J I ∞ f R) (p : N) (q : M)

local notation "e" => extChartAt J p
local notation "b" => extChartAt I q
local notation "U" => mapDomainWithin I J R f p q
local notation "C" => SC01.coordMap I J f p q

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem coordMapWithin_maps : MapsTo C U (b).target :=
  fun _ hz => (b).map_source hz.1.2

omit [IsManifold I ∞ M] in
include hf in
theorem mapDomainWithin_unique (hR : UniqueMDiffOn J R) : UniqueDiffOn ℝ U := by
  have heq : U = (e).target ∩ (e).symm ⁻¹' (R ∩ f ⁻¹' (b).source) := by
    ext z
    simp [mapDomainWithin, SC01.mapDomain, SC01.overlapDomain, and_assoc, and_left_comm, and_comm]
  rw [heq]
  exact hR.uniqueDiffOn_inter_preimage p q hf.continuousOn

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
include hf in
theorem mapDomainWithin_closureInterior (hR : R ⊆ closure (interior R)) :
    U ⊆ closure (interior U) := by
  have hS := domain_preimage_open_subset_closure_interior hR hf.continuousOn
    (isOpen_extChartAt_source (I := I) q)
  intro z hz
  have hp := extChartAt_mem_closure_interior (I := J)
    (hS ⟨hz.2, hz.1.2⟩) ((e).map_target hz.1.1)
  rw [(e).right_inv hz.1.1] at hp
  simpa [mapDomainWithin, SC01.mapDomain, SC01.overlapDomain, preimage_inter,
    inter_assoc, inter_left_comm, inter_comm] using hp

include hf in
theorem coordMapWithin_contDiffOn : ContDiffOn ℝ ∞ C U := by
  have hs : ContMDiffOn 𝓘(ℝ, E') J ∞ (e).symm U :=
    (contMDiffOn_extChartAt_symm p).mono (fun _ hz => hz.1.1)
  have hfs : ContMDiffOn 𝓘(ℝ, E') I ∞ (f ∘ (e).symm) U :=
    hf.comp hs (fun _ hz => hz.2)
  have hb : ContMDiffOn I 𝓘(ℝ, E) ∞ b (b).source := by
    have hsrc : (b).source = (chartAt H q).source := by simp [extChartAt]
    rw [hsrc]
    exact contMDiffOn_extChartAt (I := I) (x := q) (n := ∞)
  exact (hb.comp hfs (fun _ hz => hz.1.2)).contDiffOn

include hf in
theorem coordMapWithin_fderiv (hU : UniqueDiffOn ℝ U) {z : E'} (hz : z ∈ U) :
    fderivWithin ℝ C U z =
      (mfderiv I 𝓘(ℝ, E) b (f ((e).symm z))).comp
        ((mfderivWithin J I f R ((e).symm z)).comp
          (mfderivWithin 𝓘(ℝ, E') J (e).symm (range J) z)) := by
  have hds : UniqueMDiffWithinAt 𝓘(ℝ, E') U z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hU z hz)
  have hm : MDifferentiableWithinAt 𝓘(ℝ, E') J (e).symm (range J) z :=
    mdifferentiableWithinAt_extChartAt_symm hz.1.1
  have h₁ : HasMFDerivWithinAt 𝓘(ℝ, E') J (e).symm U z
      (mfderivWithin 𝓘(ℝ, E') J (e).symm (range J) z) :=
    hm.hasMFDerivWithinAt.mono (fun _ hu => extChartAt_target_subset_range p hu.1.1)
  have h₂ := (hf ((e).symm z) hz.2).mdifferentiableWithinAt (by simp)
  have hb : ContMDiffOn I 𝓘(ℝ, E) ∞ b (b).source := by
    have hsrc : (b).source = (chartAt H q).source := by simp [extChartAt]
    rw [hsrc]
    exact contMDiffOn_extChartAt (I := I) (x := q) (n := ∞)
  have h₃ := (hb.contMDiffAt ((isOpen_extChartAt_source q).mem_nhds hz.1.2)).mdifferentiableAt
    (by simp)
  have h := h₃.hasMFDerivAt.comp_hasMFDerivWithinAt z
    (h₂.hasMFDerivWithinAt.comp z h₁ (fun _ hu => hu.2))
  have H := h.mfderivWithin hds
  rw [mfderivWithin_eq_fderivWithin] at H
  exact H

include hf in
theorem nativeCoordinate_rawPullbackWithin (hU : UniqueDiffOn ℝ U)
    (k : ℕ) (a : PointForms (M := M) I k) {z : E'} (hz : z ∈ U) :
    nativeCoordinate J k (rawPullbackWithin I J R f k a) p z =
      (nativeCoordinate I k a q (C z)).compContinuousLinearMap (fderivWithin ℝ C U z) := by
  let y := (e).symm z
  let w := b (f y)
  have hw : w ∈ (b).target := (b).map_source hz.1.2
  have hwy : (b).symm w = f y := (b).left_inv hz.1.2
  have hdf := coordMapWithin_fderiv I J hf p q hU hz
  have hId' := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := q) hw
  change mfderivWithin 𝓘(ℝ, E) I (b).symm (range I) w ∘SL
      mfderiv I 𝓘(ℝ, E) b ((b).symm w) =
    ContinuousLinearMap.id ℝ (TangentSpace I ((b).symm w)) at hId'
  rw [hwy] at hId'
  let P := mfderivWithin 𝓘(ℝ, E') J (e).symm (range J) z
  let Q := mfderivWithin J I f R y
  let A := mfderiv I 𝓘(ℝ, E) b (f y)
  let B := mfderivWithin 𝓘(ℝ, E) I (b).symm (range I) w
  ext v
  change ((a (f y)).compContinuousLinearMap Q).compContinuousLinearMap
      (P ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) v =
    ((a ((b).symm w)).compContinuousLinearMap
      (B ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm.toContinuousLinearMap)).compContinuousLinearMap
        (fderivWithin ℝ C U z) v
  rw [hwy, hdf]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (a (f y))
  funext i
  change Q (P (v i)) = B (A (Q (P (v i))))
  exact (congrArg (fun L : TangentSpace I (f y) →L[ℝ] TangentSpace I (f y) =>
    L (Q (P (v i)))) hId').symm

include hf in
theorem nativePullbackWithin_local_smooth [FiniteDimensional ℝ E']
    (hU : UniqueDiffOn ℝ U) (k : ℕ) (a : NativeSmooth (M := M) I k) :
    ContDiffOn ℝ ∞ (nativeCoordinate J k (rawPullbackWithin I J R f k a.val) p) U := by
  have hC := coordMapWithin_contDiffOn I J hf p q
  exact (contDiffOn_alternatingPullback
    ((a.property q).comp hC (coordMapWithin_maps I J p q))
    (hC.fderivWithin hU (by simp))).congr
      (fun _ hz => nativeCoordinate_rawPullbackWithin I J hf p q hU k a.val hz)

include hf in
theorem nativePullbackWithin_local_D_on_domain
    (hU : UniqueDiffOn ℝ U) (hcl : U ⊆ closure (interior U))
    (k : ℕ) (a : NativeSmooth (M := M) I k) {z : E'} (hz : z ∈ U) :
    extDerivWithin (nativeCoordinate J k (rawPullbackWithin I J R f k a.val) p) U z =
      (extDerivWithin (nativeCoordinate I k a.val q) (b).target (C z)).compContinuousLinearMap
        (fderivWithin ℝ C U z) := by
  have hC := coordMapWithin_contDiffOn I J hf p q
  have ht := coordMapWithin_maps I J p q (R := R) (f := f)
  have heq : EqOn (nativeCoordinate J k (rawPullbackWithin I J R f k a.val) p)
      (fun w => (nativeCoordinate I k a.val q (C w)).compContinuousLinearMap (fderivWithin ℝ C U w)) U :=
    fun w hw => nativeCoordinate_rawPullbackWithin I J hf p q hU k a.val hw
  rw [extDerivWithin_congr' heq hz]
  exact extDerivWithin_pullback ((a.property q _ (ht hz)).differentiableWithinAt (by simp))
    (hC _ hz) (by simp) hU (hcl hz) hz ht

#print axioms coordMapWithin_fderiv
#print axioms nativeCoordinate_rawPullbackWithin
#print axioms nativePullbackWithin_local_smooth
#print axioms nativePullbackWithin_local_D_on_domain
#print axioms mapDomainWithin_unique
#print axioms mapDomainWithin_closureInterior

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.NativeWithin
