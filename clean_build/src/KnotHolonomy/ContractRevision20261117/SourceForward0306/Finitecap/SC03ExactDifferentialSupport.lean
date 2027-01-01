import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedExteriorDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03CalibratedEuclideanStokes
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "C" => sc02Chart x d n hn

open Filter

theorem retainedD_support (k : ℕ) (a : Forms k) :
    retainedSupport x d n hn (k+1) (capComplexDLinear x d n hn k a) ⊆ retainedSupport x d n hn k a := by
  apply closure_minimal _ isClosed_closure
  intro p hp
  by_contra h
  letI := capInteriorEuclideanChartedSpace x d n hn
  let e := chartAt E4 p
  let z := e p
  have hz : z ∈ e.target := e.map_source (mem_chart_source E4 p)
  have h1 : {q : M | q ∉ retainedSupport x d n hn k a} ∈ 𝓝 p :=
    (retainedSupport_isClosed x d n hn k a).isOpen_compl.mem_nhds h
  have h2 : ContinuousAt e.symm z := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz)
  have h3 : e.symm z = p := e.left_inv (mem_chart_source E4 p)
  have he : retainedCoordinate x d n hn k a p =ᶠ[𝓝 z] (fun _ => 0) := by
    have h1' : {q : M | q ∉ retainedSupport x d n hn k a} ∈ 𝓝 (e.symm z) := h3.symm ▸ h1
    have H : ∀ᶠ u in 𝓝 z, e.symm u ∉ retainedSupport x d n hn k a := h2.eventually h1' 
    filter_upwards [H] with u hu
    apply retainedCoordinate_eq_zero
    by_contra hne
    exact hu (subset_closure hne)
  have hD : extDerivWithin (retainedCoordinate x d n hn k a p) e.target z = 0 := by
    have H : extDerivWithin (retainedCoordinate x d n hn k a p) e.target z =
        extDeriv (retainedCoordinate x d n hn k a p) z := by
      unfold extDerivWithin extDeriv
      rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hz)]
    rw [H,he.extDeriv_eq]
    ext v
    rw [extDeriv_apply (differentiableAt_const (c := (0 : E4 [⋀^Fin k]→L[ℝ] ℂ)))]
    simp
  apply hp
  change (extDerivWithin (retainedCoordinate x d n hn k a p) e.target z).compContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap ∘SL mfderiv I4 I4 e p) = 0
  rw [hD]
  rfl

def cutoffForm (k : ℕ) (a : Forms k) (w : M → ℝ)
    (hs : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 𝓘(ℝ,ℝ) ∞ w) : Forms k := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  refine ⟨fun q => w q • a.val q, ?_⟩
  intro p
  let e := chartAt E4 p
  have hw : ContDiffOn ℝ ∞ (w ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hs.comp_contMDiffOn (contMDiffOn_chart_symm (I := I4) (x := p)))
  exact hw.smul (retainedCoordinate_smooth x d n hn k a p)

theorem cutoffForm_coordinate (k : ℕ) (a : Forms k) (w : M → ℝ)
    (hs : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 𝓘(ℝ,ℝ) ∞ w)
    (p : M) (z : E4) :
    retainedCoordinate x d n hn k (cutoffForm x d n hn k a w hs) p z =
      w ((C p).symm z) • retainedCoordinate x d n hn k a p z := rfl

theorem cutoffForm_support (k : ℕ) (a : Forms k) (w : M → ℝ)
    (hs : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 𝓘(ℝ,ℝ) ∞ w) :
    retainedSupport x d n hn k (cutoffForm x d n hn k a w hs) ⊆
      retainedSupport x d n hn k a ∩ tsupport w := by
  apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
  intro p hp
  constructor
  · apply subset_closure
    intro hz
    apply hp
    change w p • a.val p = 0
    rw [hz]
    ext v
    change w p • (0 : ℂ) = 0
    exact smul_zero _
  · apply subset_closure
    intro hz
    apply hp
    change w p • a.val p = 0
    rw [hz]
    ext v
    change (0 : ℝ) • a.val p v = 0
    exact zero_smul _ _

#print axioms retainedD_support
#print axioms cutoffForm_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
