import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09RestrictedCoordinateSplit
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09TangentialLineFTC
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09WithinDerivativeSupport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry

theorem nativeTangentDirectionalFTC (f : E4 → ℂ) (K : Set E4)
    (hK : IsCompact K) (hKS : K ⊆ filledHalfspace)
    (hD : UniqueDiffOn ℝ filledHalfspace) (hf : ContDiffOn ℝ ∞ f filledHalfspace)
    (hz : ∀ x ∈ filledHalfspace, x ∉ K → f x = 0)
    (i : Fin 3) (R : ℝ) (hR : 0 ≤ R)
    (hBound : ∀ z ∈ K, |EuclideanSpace.proj i.succ z| < R) :
    (∫ z in filledHalfspace, fderivWithin ℝ f filledHalfspace z (filledFrame i.succ)) = 0 := by
  let e := nativeCoordinateSplit i.succ
  let G := fun z => fderivWithin ℝ f filledHalfspace z (filledFrame i.succ)
  let g := fun q : ℝ × (Fin 3 → ℝ) => G (nativeLine i.succ q.2 q.1)
  let ν := (volume : Measure (Fin 3 → ℝ)).restrict slicedHalfspace
  have hp := nativeTangentSplit_restrict i
  have hi : IntegrableOn G filledHalfspace volume :=
    withinDirectional_integrable volume filledHalfspace_measurable hK hKS hD f hf hz _
  have hg : Integrable g ((volume : Measure ℝ).prod ν) :=
    ((hp.symm e).integrable_comp hi.aestronglyMeasurable).2 hi
  have hEq : (∫ z in filledHalfspace, G z) = ∫ p, g p ∂((volume : Measure ℝ).prod ν) :=
    ((hp.symm e).integral_comp e.symm.measurableEmbedding G).symm
  rw [hEq,integral_prod_symm g hg]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem slicedHalfspace_measurable] with y hy
  have hn (t : ℝ) : nativeLine i.succ y t ∈ filledHalfspace := by
    change 0 ≤ EuclideanSpace.proj 0 (nativeLine i.succ y t)
    rw [nativeTangentLine_normal]
    exact hy
  have hc : Continuous (nativeLine i.succ y) :=
    continuous_iff_continuousAt.mpr (fun t => (nativeLine_deriv i.succ y t).continuousAt)
  have hG : ContinuousOn G filledHalfspace :=
    ((hf.fderivWithin hD (m := ∞) (by simp)).continuousOn).clm_apply continuousOn_const
  have hgLine : Continuous (fun t => G (nativeLine i.succ y t)) := hG.comp_continuous hc hn
  have hzero (t : ℝ) (ht : R ≤ |t|) : nativeLine i.succ y t ∉ K := by
    intro hk
    have hb := hBound _ hk
    rw [nativeLine_projection_self] at hb
    exact (not_lt_of_ge ht) hb
  have hgZero (t : ℝ) (ht : R ≤ |t|) : G (nativeLine i.succ y t) = 0 := by
    unfold G
    rw [withinDerivative_zero hK.isClosed hD f hz (hn t) (hzero t ht)]
    rfl
  have hgi : Integrable (fun t => G (nativeLine i.succ y t)) volume :=
    integrableOn_univ.mp <| integrableOn_of_chart_support volume univ (Icc (-R) R)
      MeasurableSet.univ isCompact_Icc (subset_univ _) _ hgLine.continuousOn
      (fun t _ ht => hgZero t (le_of_not_gt (fun hh => ht ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩)))
  exact tangent_line_ftc (fun t => f (nativeLine i.succ y t)) (fun t => G (nativeLine i.succ y t)) R hR
    ((hf.continuousOn.comp_continuous hc hn).continuousOn)
    (fun t _ => nativeLine_coefficient_deriv f i.succ y t _
      ((hf.differentiableOn (by simp)) _ (hn t)).hasFDerivWithinAt (Eventually.of_forall hn))
    (hgLine.intervalIntegrable (-R) R) hgi
    (hz _ (hn _) (hzero (-R) (by rw [abs_neg, abs_of_nonneg hR]))) (hz _ (hn _) (hzero R (by rw [abs_of_nonneg hR])))
    (fun t ht => hgZero t (le_of_not_gt (fun hh => ht ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩)))

#print axioms nativeTangentDirectionalFTC
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
