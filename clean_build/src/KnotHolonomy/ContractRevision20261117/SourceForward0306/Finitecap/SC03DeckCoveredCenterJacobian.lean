import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03DeckCoveredChartIdentity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapCoverChartReadback
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open ActualCapInteriorCyclicHcComplexRepresentation074 ActualCapInteriorCyclicSmoothAction075
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "C" => sc02Chart x d n hn
local notation "sgn" => sc02ChartSign x d n hn
local notation "σ" => capInteriorPositiveDeckHomeomorph x d n hn

theorem actualDeck_center_coordinate_germ (p : M) (a : CapCyclicComplementCover x d n)
    (hp : p.val = .inl a) :
    (fun z => C (σ p) (σ ((C p).symm z))) =ᶠ[𝓝 (C p p)] id := by
  let q := σ p
  let e := C p
  let f := C q
  letI := capInteriorEuclideanChartedSpace x d n hn
  have he : p ∈ e.source := mem_chart_source E4 p
  have hf : q ∈ f.source := mem_chart_source E4 q
  have hz : e p ∈ e.target := e.map_source he
  have hEp : e.symm (e p) = p := e.left_inv he
  have hq : q.val = .inl (capPositiveDeck x d n a) := by
    change capFilledPositiveDeck x d n p.val = _
    rw [hp]
    rfl
  have hcont := (Homeomorph.continuous σ).continuousAt.comp (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz))
  have hs : ∀ᶠ z in 𝓝 (e p), σ (e.symm z) ∈ f.source :=
    hcont.preimage_mem_nhds (f.open_source.mem_nhds (by simpa only [Function.comp_apply,hEp] using hf))
  filter_upwards [e.open_target.mem_nhds hz,hs] with z ht hst
  exact (actualDeck_cover_chart_and_sign x d n hn p q (e.symm z) (σ (e.symm z))
    a hp hq (e.map_target ht) hst rfl).1.trans (e.right_inv ht)

theorem actualDeck_center_signedJacobian_positive
    (p : M) (a : CapCyclicComplementCover x d n) (hp : p.val = .inl a) :
    0 < sgn (σ p) (C (σ p) (σ p)) *
       (fderiv ℝ (fun z => C (σ p) (σ ((C p).symm z))) (C p p)).det *
       sgn p (C p p) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  have hq : (σ p).val = .inl (capPositiveDeck x d n a) := by
    change capFilledPositiveDeck x d n p.val = _
    rw [hp]
    rfl
  have hS := (actualDeck_cover_chart_and_sign x d n hn p (σ p) p (σ p) a hp hq
    (mem_chart_source E4 p) (mem_chart_source E4 (σ p)) rfl).2
  rw [hS,(actualDeck_center_coordinate_germ x d n hn p a hp).fderiv_eq,fderiv_id]
  change 0 < sgn p (C p p) * (1 : E4 →L[ℝ] E4).det * sgn p (C p p)
  change 0 < sgn p (C p p) * LinearMap.det (1 : E4 →ₗ[ℝ] E4) * sgn p (C p p)
  change 0 < sgn p (C p p) * LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4) * sgn p (C p p)
  rw [LinearMap.det_id,mul_one,←pow_two,sc02ChartSign_square]
  norm_num

#print axioms actualDeck_center_coordinate_germ
#print axioms actualDeck_center_signedJacobian_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
