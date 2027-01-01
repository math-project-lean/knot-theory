import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09RestrictedCoordinateSplit
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09HalflineFubini
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09WithinDerivativeSupport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry GC01

theorem volume_restrict_Ici_eq_Ioi (a : ℝ) :
    (volume : Measure ℝ).restrict (Ici a) = volume.restrict (Ioi a) := by
  apply Measure.restrict_congr_set
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) a)
  filter_upwards [hne] with t ht
  change (a ≤ t) = (a < t)
  exact propext ⟨fun hl => lt_of_le_of_ne hl (Ne.symm ht), le_of_lt⟩

theorem nativeNormalDirectionalFTC (f : E4 → ℂ) (K : Set E4)
    (hK : IsCompact K) (hKS : K ⊆ filledHalfspace)
    (hD : UniqueDiffOn ℝ filledHalfspace) (hf : ContDiffOn ℝ ∞ f filledHalfspace)
    (hz : ∀ x ∈ filledHalfspace, x ∉ K → f x = 0)
    (R : ℝ) (hR : 0 ≤ R)
    (hBound : ∀ z ∈ K, EuclideanSpace.proj (0 : Fin 4) z < R) :
    (∫ z in filledHalfspace, fderivWithin ℝ f filledHalfspace z (filledFrame 0)) =
      -(∫ y : Fin 3 → ℝ, f (tangentialInsertCLM4 y)) := by
  let e := nativeCoordinateSplit 0
  let G := fun z => fderivWithin ℝ f filledHalfspace z (filledFrame 0)
  let g := fun q : ℝ × (Fin 3 → ℝ) => G (nativeLine 0 q.2 q.1)
  let a := fun q : ℝ × (Fin 3 → ℝ) => f (nativeLine 0 q.2 q.1)
  have hp := nativeNormalSplit_restrict
  rw [volume_restrict_Ici_eq_Ioi] at hp
  have hi : IntegrableOn G filledHalfspace volume :=
    withinDirectional_integrable volume filledHalfspace_measurable hK hKS hD f hf hz _
  have hg : Integrable g ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    ((hp.symm e).integrable_comp hi.aestronglyMeasurable).2 hi
  have he := (hp.symm e).integral_comp e.symm.measurableEmbedding G
  have hEq : (∫ z in filledHalfspace, G z) = ∫ p, g p ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    he.symm
  have hn (y : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t) : nativeLine 0 y t ∈ filledHalfspace := by
    change 0 ≤ EuclideanSpace.proj 0 (nativeLine 0 y t)
    rwa [nativeLine_projection_self]
  have hcon (y : Fin 3 → ℝ) : Continuous (nativeLine 0 y) :=
    continuous_iff_continuousAt.mpr (fun t => (nativeLine_deriv 0 y t).continuousAt)
  have hG : ContinuousOn G filledHalfspace :=
    ((hf.fderivWithin hD (m := ∞) (by simp)).continuousOn).clm_apply continuousOn_const
  have hzero (y : Fin 3 → ℝ) (t : ℝ) (ht : R ≤ t) : nativeLine 0 y t ∉ K := by
    intro hk
    have hb := hBound _ hk
    rw [nativeLine_projection_self] at hb
    exact (not_lt_of_ge ht) hb
  rw [hEq]
  have hm := productNormalFTC volume a g R hR
    (fun y => hf.continuousOn.comp ((hcon y).continuousOn) (fun _ ht => hn y _ ht.1))
    (fun y t ht => nativeLine_coefficient_deriv f 0 y t _
      ((hf.differentiableOn (by simp)) _ (hn y t ht.1.le)).hasFDerivWithinAt
      (by filter_upwards [Ioi_mem_nhds ht.1] with r hr using hn y r hr.le))
    (fun y => (hG.comp ((hcon y).continuousOn) (fun _ ht => hn y _ ht.1)).intervalIntegrable_of_Icc hR)
    hg (fun y => hz _ (hn y R hR) (hzero y R le_rfl))
    (fun y t ht => by
      change G (nativeLine 0 y t) = 0
      unfold G
      rw [withinDerivative_zero hK.isClosed hD f hz (hn y t (hR.trans ht.le)) (hzero y t ht.le)]
      rfl)
  simpa only [a,nativeLine_zero_time] using hm

#print axioms volume_restrict_Ici_eq_Ioi
#print axioms nativeNormalDirectionalFTC
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
