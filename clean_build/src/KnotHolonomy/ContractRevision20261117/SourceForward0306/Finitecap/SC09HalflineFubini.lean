import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09HalflineFTC
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

/-- The true boundary term on the product halfspace, obtained from
one-sided differentiability, integration, and the outward sign. -/
theorem productNormalFTC {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (f g : ℝ × Y → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hf : ∀ y, ContinuousOn (fun t => f (t,y)) (Icc 0 R))
    (hg : ∀ y t, t ∈ Ioo 0 R → HasDerivAt (fun u => f (u,y)) (g (t,y)) t)
    (hi : ∀ y, IntervalIntegrable (fun t => g (t,y)) volume 0 R)
    (hgi : Integrable g ((volume.restrict (Ioi (0 : ℝ))).prod ν))
    (hEnd : ∀ y, f (R,y) = 0) (hTail : ∀ y t, R < t → g (t,y) = 0) :
    (∫ q, g q ∂(volume.restrict (Ioi (0 : ℝ))).prod ν) = -(∫ y, f (0,y) ∂ν) := by
  rw [integral_prod_symm g hgi, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with y
  exact halflineFTC (fun t => f (t,y)) (fun t => g (t,y)) R hR (hf y)
    (hg y) (hi y) (hEnd y) (hTail y)

#print axioms productNormalFTC
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
