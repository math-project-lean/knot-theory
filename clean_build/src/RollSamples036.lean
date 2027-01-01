import QuietForms036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

variable (R : ι → Plane → Frame4)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

theorem roll_samples (h : energy_book C ρ R)
    (n : ℕ) (hn : 0 < n) (H : M → ℝ) (hc : Continuous H)
    (a b : NForm M 1) (q : ℝ) (F : ℕ → ℝ)
    (hm : sample_mass μ n H q (stream C R a b) F)
    (ha : ∀ c : ℝ, 0 < c → ConvexOn ℝ (Ici 0) (fun s => Real.exp (-c*s) * roll C R μ H q a s))
    (hb : ∀ c : ℝ, 0 < c → ConvexOn ℝ (Ici 0) (fun s => Real.exp (-c*s) * roll C R μ H q b s)) :
    slowBound F := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨fun s => (n:ℝ)⁻¹ * (roll C R μ H q a s + roll C R μ H q b s), ?_, ?_⟩
  · intro j
    let w := fun p => curtain (H p - (q+j))^2
    have hw : Continuous w := (curtain.continuous.comp (hc.sub continuous_const)).pow 2
    have hi (d : NForm M 1) (hd : ∀ p, field_pair C R d d p ≤ stream C R a b p) :
        Integrable (fun p => w p * field_pair C R d d p) μ := by
      apply (hm j).1.mono' (hw.mul (field_cont C ρ R h d d)).aestronglyMeasurable
      filter_upwards with p
      change ‖w p * field_pair C R d d p‖ ≤ _
      have wp : 0 ≤ w p := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg wp (field_nonneg C ρ R h d p))]
      exact mul_le_mul_of_nonneg_left (hd p) (sq_nonneg _)
    have ie := integral_add
      (hi a (fun p => le_add_of_nonneg_right (field_nonneg C ρ R h b p)))
      (hi b (fun p => le_add_of_nonneg_left (field_nonneg C ρ R h a p)))
    change (n:ℝ)⁻¹ * ((∫ p, w p * field_pair C R a a p ∂μ) + (∫ p, w p * field_pair C R b b p ∂μ)) = _
    rw [← ie]
    simp_rw [← mul_add]
    change (n:ℝ)⁻¹ * (∫ p, w p * stream C R a b p ∂μ) = _
    have he' : (∫ p, w p * stream C R a b p ∂μ) = (n:ℝ)*F j^2 := (hm j).2
    rw [he', inv_mul_cancel_left₀ hn'.ne']
  · intro c hc'
    have he : (fun s => Real.exp (-c*s) * ((n:ℝ)⁻¹ *
        (roll C R μ H q a s + roll C R μ H q b s))) =
        fun s => (n:ℝ)⁻¹ • (((fun s => Real.exp (-c*s) * roll C R μ H q a s) +
          (fun s => Real.exp (-c*s) * roll C R μ H q b s)) s) := by
      funext s
      simp only [smul_eq_mul, Pi.add_apply]
      ring
    rw [he]
    exact ((ha c hc').add (hb c hc')).smul (inv_nonneg.mpr hn'.le)

#print axioms roll_samples
end Knot036.Tail
end
