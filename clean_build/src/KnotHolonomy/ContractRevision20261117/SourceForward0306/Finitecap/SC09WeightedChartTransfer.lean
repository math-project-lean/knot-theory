import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ChartOverlapMeasure
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

theorem weightedChartTransfer
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e f : PartialEquiv X E) (w : X → ℝ)
    (he : MeasurableSet e.target) (hf : MeasurableSet f.target)
    (hU : MeasurableSet (overlapTarget e f)) (hV : MeasurableSet (overlapTarget f e))
    (D : E → E →L[ℝ] E)
    (hD : ∀ z ∈ overlapTarget e f,
      HasFDerivWithinAt (overlapChange e f) (D z) (overlapTarget e f) z)
    (s t : E → ℝ) (a b : E → ℂ)
    (hz₁ : ∀ z ∈ e.target, e.symm z ∉ f.source → w (e.symm z) • (s z • a z) = 0)
    (hz₂ : ∀ z ∈ f.target, f.symm z ∉ e.source → w (f.symm z) • (t z • b z) = 0)
    (hs : ∀ z ∈ overlapTarget e f, s z ^ 2 = 1)
    (ht : ∀ z ∈ overlapTarget e f, t (overlapChange e f z) ^ 2 = 1)
    (hp : ∀ z ∈ overlapTarget e f, 0 < t (overlapChange e f z) * (D z).det * s z)
    (ha : ∀ z ∈ overlapTarget e f, a z = (D z).det • b (overlapChange e f z)) :
    (∫ z in e.target, w (e.symm z) • (s z • a z) ∂μ) =
      ∫ z in f.target, w (f.symm z) • (t z • b z) ∂μ := by
  rw [integral_target_eq_overlap μ e f he hU _ hz₁, integral_target_eq_overlap μ f e hf hV _ hz₂,
    ← overlapChange_image e f]
  let A := fun z => w (e.symm z) • a z
  let B := fun z => w (f.symm z) • b z
  have hcoef (z : E) (hz : z ∈ overlapTarget e f) :
      A z = (D z).det • B (overlapChange e f z) := by
    have hY : f.symm (overlapChange e f z) = e.symm z := f.left_inv hz.2
    change w (e.symm z) • a z = (D z).det • (w (f.symm (overlapChange e f z)) • b (overlapChange e f z))
    rw [hY,ha z hz]
    exact smul_comm _ _ _
  have h := calibratedMeasurableTransfer μ (overlapChange e f) (overlapTarget e f)
    hU (overlapChange_injective e f) D hD s t A B hs ht hp hcoef
  have H₁ : (fun z => w (e.symm z) • (s z • a z)) = fun z => s z • A z :=
    funext (fun _ => smul_comm _ _ _)
  have H₂ : (fun z => w (f.symm z) • (t z • b z)) = fun z => t z • B z :=
    funext (fun _ => smul_comm _ _ _)
  rw [H₁,H₂]
  exact h.symm

#print axioms weightedChartTransfer
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
