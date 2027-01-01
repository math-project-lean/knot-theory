import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! L2 convergence of actual vector fields passes to every L2 test
pairing through the original L2 inner product. No pointwise convergence
or smoothness of the limit is required. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.L2WeakPairingLimit

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (mu : Measure X)

theorem memLp_two_inner_integrable {f g : X → V}
    (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    Integrable (fun x => inner ℝ (f x) (g x)) mu := by
  apply (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  exact ae_of_all _ (fun x => norm_inner_le_norm _ _)

theorem toLp_inner_eq {f g : X → V} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, inner ℝ (f x) (g x) ∂mu := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem tendsto_integral_inner_of_eLpNorm
    {f : ℕ → X → V} {F g : X → V}
    (hf : ∀ N, MemLp (f N) 2 mu) (hF : MemLp F 2 mu) (hg : MemLp g 2 mu)
    (hc : Tendsto (fun N => eLpNorm (f N-F) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, inner ℝ (f N x) (g x) ∂mu) atTop
      (𝓝 (∫ x, inner ℝ (F x) (g x) ∂mu)) := by
  have ht : Tendsto (fun N => (hf N).toLp (f N)) atTop (𝓝 (hF.toLp F)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact hc
  have hinner : Tendsto (fun N => inner ℝ ((hf N).toLp (f N)) (hg.toLp g)) atTop
      (𝓝 (inner ℝ (hF.toLp F) (hg.toLp g))) := ht.inner tendsto_const_nhds
  simpa only [toLp_inner_eq] using hinner

theorem weak_pairing_eq_of_L2_limits
    {f d : ℕ → X → V} {F D test testDerivative : X → V}
    (hf : ∀ N, MemLp (f N) 2 mu) (hd : ∀ N, MemLp (d N) 2 mu)
    (hF : MemLp F 2 mu) (hD : MemLp D 2 mu)
    (hTest : MemLp test 2 mu) (hTestDerivative : MemLp testDerivative 2 mu)
    (hfc : Tendsto (fun N => eLpNorm (f N-F) 2 mu) atTop (𝓝 0))
    (hdc : Tendsto (fun N => eLpNorm (d N-D) 2 mu) atTop (𝓝 0))
    (hweak : ∀ N, (∫ x, inner ℝ (d N x) (test x) ∂mu) =
      -(∫ x, inner ℝ (f N x) (testDerivative x) ∂mu)) :
    (∫ x, inner ℝ (D x) (test x) ∂mu) =
      -(∫ x, inner ℝ (F x) (testDerivative x) ∂mu) := by
  have hleft := tendsto_integral_inner_of_eLpNorm mu hd hD hTest hdc
  have hright := (tendsto_integral_inner_of_eLpNorm mu hf hF hTestDerivative hfc).neg
  exact tendsto_nhds_unique hleft (by simpa only [hweak] using hright)

#print axioms weak_pairing_eq_of_L2_limits
end KnotHolonomy.ContractRevision20261029.L2WeakPairingLimit
end
