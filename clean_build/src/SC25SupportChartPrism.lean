import SC25SupportRelative

/-! Controlled smoothing for homotopies given in one of the original
filled charts.  The changes from every input chart use the proved original
open-neighborhood chart extensions, including boundary points. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold P013SmoothPrism

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem original_chart_prism_extension
    {X : Type} [TopologicalSpace X]
    (p₀ : SC01.Filled x d n) (ι : C(X,SC01.Filled x d n))
    (h : C(unitInterval × X,X))
    (hsrc : letI := capFilledChartedSpace x d n hn
      ∀ y, ι y ∈ (extChartAt (𝓡∂4) p₀).source)
    (F : E4 × ℝ → E4) (hF : ContDiff ℝ ∞ F)
    (hread : letI := capFilledChartedSpace x d n hn
      ∀ q : unitInterval × X,
        F (extChartAt (𝓡∂4) p₀ (ι q.2),q.1.val) =
          extChartAt (𝓡∂4) p₀ (ι (h q))) :
    letI := capFilledChartedSpace x d n hn
    ChartPrismExtension (𝓡∂4) ι h := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro y t p hp
  obtain ⟨V,T,hV,hv,hT,hrT⟩ :=
    (halfspaceChartChangeExtensions (Y:=SC01.Filled x d n)) p p₀ (ι y) hp (hsrc y)
  let U : Set (E4 × ℝ) := Prod.fst ⁻¹' V
  let G : E4 × ℝ → E4 := fun z => F (T z.1,z.2)
  refine ⟨p₀,U,G,hV.preimage continuous_fst,hv,?_,?_⟩
  · intro z hz
    have hTz : ContMDiffAt 𝓘(ℝ,E4 × ℝ) 𝓘(ℝ,E4) ∞ (fun z : E4 × ℝ => T z.1) z :=
      (hT z.1 hz).comp z contDiffAt_fst.contMDiffAt
    exact (hF.contDiffAt.comp z
      ((contMDiffAt_iff_contDiffAt.mp hTz).prodMk contDiffAt_snd)).contMDiffAt
  · intro q hq hqU
    refine ⟨hsrc (h q),?_⟩
    change F (T (extChartAt (𝓡∂4) p (ι q.2)),q.1.val) = _
    rw [(hrT (ι q.2) hq hqU).2]
    exact hread q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
