import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09CompactSupportedIntegral
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem withinDerivative_zero {S K : Set X} (hK : IsClosed K)
    (hD : UniqueDiffOn ℝ S) (f : X → ℂ) (hz : ∀ x ∈ S, x ∉ K → f x = 0)
    {x : X} (hx : x ∈ S) (hn : x ∉ K) :
    fderivWithin ℝ f S x = 0 := by
  have hN : Kᶜ ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hn)
  have hE : f =ᶠ[𝓝[S] x] fun _ => (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin, hN] with y hy hny
    exact hz y hy hny
  have h0 : HasFDerivWithinAt (fun _ : X => (0:ℂ)) (0 : X →L[ℝ] ℂ) S x :=
    hasFDerivWithinAt_const _ _ _
  have z := h0.congr_of_eventuallyEq hE (hz x hx hn)
  exact z.fderivWithin (hD x hx)

theorem withinDirectional_integrable [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {S K : Set X}
    (hS : MeasurableSet S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hD : UniqueDiffOn ℝ S) (f : X → ℂ) (hf : ContDiffOn ℝ ∞ f S)
    (hz : ∀ x ∈ S, x ∉ K → f x = 0) (v : X) :
    IntegrableOn (fun x => fderivWithin ℝ f S x v) S μ := by
  have hc : ContinuousOn (fun x => fderivWithin ℝ f S x v) S :=
    ((hf.fderivWithin hD (m := ∞) (by simp)).continuousOn).clm_apply continuousOn_const
  exact integrableOn_of_chart_support μ S K hS hK hKS _ hc (fun x hx hn => by
    rw [withinDerivative_zero hK.isClosed hD f hz hx hn]
    rfl)

#print axioms withinDerivative_zero
#print axioms withinDirectional_integrable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
