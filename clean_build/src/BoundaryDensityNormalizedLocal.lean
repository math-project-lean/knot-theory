import BoundaryDensityOneSheet
import BoundaryDensityDeckBranches

/-! Adding the exact n original sheets cancels the one original factor n^-1. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff BigOperators
namespace P038.BoundaryDensity

 theorem continuousOn_preimage_inter_measurable
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {f : X → Y} {U : Set X} (hf : ContinuousOn f U)
    (hU : MeasurableSet U) {T : Set Y} (hT : MeasurableSet T) :
    MeasurableSet (f ⁻¹' T ∩ U) := by
  classical
  let g := U.piecewise f (fun _ => Classical.arbitrary Y)
  have hg : Measurable g := hf.measurable_piecewise continuous_const.continuousOn hU
  have he : f ⁻¹' T ∩ U = g ⁻¹' T ∩ U := by
    ext x
    by_cases hx : x ∈ U <;> simp [g,hx]
  rw [he]
  exact (hg hT).inter hU

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas BoundaryActualChartSelection
local notation "E3" => BoundaryI01Atlas.E3
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

def originalBoundaryNormalizedCoverMeasure
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) (s : Circle) : Measure E3 :=
  ((n : ℝ≥0∞)⁻¹) •
    ((volume.withDensity (fun x => ENNReal.ofReal (fullDensity (ASDGeometry.endKnot (K := K) side) s x))).restrict
      (nativeDomain S hS side s))

theorem normalizedBoundary_restrict_actual_branch
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (s : Circle) (z₀ : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
    (l : OpenPartialHomeomorph E3 S3)
    (he : EqOn l (fullProjection (ASDGeometry.endKnot (K := K) side) n s) l.source)
    (hSource : l.source ⊆ nativeDomain S hS side s)
    (hAway : ∀ x ∈ l.source, (splitModel x).2 ≠ 0)
    (hTarget : l.target ⊆ (regularProjectionPartial (ASDGeometry.endKnot (K := K) side) p).target) :
    (Measure.map (fullProjection (ASDGeometry.endKnot (K := K) side) n s)
      (originalBoundaryNormalizedCoverMeasure S hS side s)).restrict l.target =
      (physicalBoundaryMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)).restrict l.target := by
  classical
  let K' := ASDGeometry.endKnot (K := K) side
  letI : Nonempty S3 := ⟨K' 1⟩
  let f := fullProjection K' n s
  let V := nativeDomain S hS side s
  let eta := volume.withDensity (fun x => ENNReal.ofReal (fullDensity K' s x))
  let P := physicalBoundaryMeasure K' (n : ℝ)
  let Sht := fun g : ZMod n => fullDeck n hS.metric.1.ne' g '' l.source
  letI : NeZero n := ⟨hS.metric.1.ne'⟩
  have hV : MeasurableSet V := (nativeDomain_open S hS side s).measurableSet
  have hf : ContinuousOn f V := (fullProjection_continuous K' n s).mono
    (nativeDomain_subset S hS side s)
  have hfm : AEMeasurable f (originalBoundaryNormalizedCoverMeasure S hS side s) :=
    (hf.aemeasurable hV).smul_measure ((n : ℝ≥0∞)⁻¹)
  have hsub (g : ZMod n) : Sht g ⊆ V := by
    rintro x ⟨y,hy,rfl⟩
    exact nativeDomain_deck S hS side s g (hSource hy)
  have ⟨hDisj,hOpen,hPart⟩ := originalBoundarySheets_partition K' n hS.metric.1.ne' s V
    (nativeDomain_subset S hS side s)
    (fun g x hx => nativeDomain_deck S hS side s g hx) l he hSource hAway
  change (⋃ g, Sht g) = V ∩ f ⁻¹' l.target at hPart
  apply Measure.ext
  intro T hT
  have hTL : MeasurableSet (T ∩ l.target) := hT.inter l.open_target.measurableSet
  rw [Measure.restrict_apply hT,Measure.restrict_apply hT,
    Measure.map_apply_of_aemeasurable hfm hTL]
  change (((n : ℝ≥0∞)⁻¹) • eta.restrict V) (f ⁻¹' (T ∩ l.target)) = P (T ∩ l.target)
  rw [Measure.smul_apply,Measure.restrict_apply' hV]
  have hPieces : f ⁻¹' (T ∩ l.target) ∩ V = ⋃ g, (f ⁻¹' T ∩ Sht g) := by
    calc
      _ = f ⁻¹' T ∩ (V ∩ f ⁻¹' l.target) := by
        ext x
        simp only [Set.mem_inter_iff,Set.mem_preimage]
        tauto
      _ = _ := by rw [← hPart,Set.inter_iUnion]
  rw [hPieces,measure_iUnion]
  · have hSheet (g : ZMod n) : eta (f ⁻¹' T ∩ Sht g) = P (T ∩ l.target) := by
      let l' := boundaryDeckBranch n hS.metric.1.ne' l g
      have hs : l'.source ⊆ V := by
        rw [boundaryDeckBranch_source]
        exact hsub g
      have ht : l'.target ⊆ (regularProjectionPartial K' p).target := by
        rw [boundaryDeckBranch_target]
        exact hTarget
      have h' := fullProjection_oneSheet S hS side s z₀ p l'
        (boundaryDeckBranch_eq K' n hS.metric.1.ne' s l g he) hs
        (boundaryDeckBranch_away n hS.metric.1.ne' l g hAway) ht
      change Measure.map l' (eta.restrict l'.source) = P.restrict l'.target at h'
      have ha : (l' : E3 → S3) =ᵐ[eta.restrict l'.source] f := by
        filter_upwards [ae_restrict_mem l'.open_source.measurableSet] with x hx
        exact boundaryDeckBranch_eq K' n hS.metric.1.ne' s l g he hx
      rw [Measure.map_congr ha] at h'
      have hf' : AEMeasurable f (eta.restrict l'.source) :=
        (hf.mono hs).aemeasurable l'.open_source.measurableSet
      have hv := congrArg (fun m : Measure S3 => m T) h'
      rw [Measure.map_apply_of_aemeasurable hf' hT,
        Measure.restrict_apply' l'.open_source.measurableSet,Measure.restrict_apply hT] at hv
      simpa only [l',boundaryDeckBranch_source,boundaryDeckBranch_target] using hv
    simp_rw [hSheet]
    have hc : (∑' _ : ZMod n, P (T ∩ l.target)) = (n : ℝ≥0∞) * P (T ∩ l.target) := by
      simp [tsum_fintype,Finset.sum_const,nsmul_eq_mul,ZMod.card]
    rw [hc,smul_eq_mul,← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast hS.metric.1.ne') (by simp),one_mul]
  · intro i j hij
    exact (hDisj hij).mono inter_subset_right inter_subset_right
  · intro g
    exact continuousOn_preimage_inter_measurable (hf.mono (hsub g))
      (hOpen g).measurableSet hT

#print axioms normalizedBoundary_restrict_actual_branch
end P038.BoundaryDensity
