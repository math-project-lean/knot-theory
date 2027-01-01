import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualDeckTransitionCharts
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceActualCapCyclicCover
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "C" => sc02Chart x d n hn
local notation "sgn" => sc02ChartSign x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "σ" => capInteriorPositiveDeckHomeomorph x d n hn
local notation "Tσ" => nativeDeckTransition x d n hn σ

theorem actualDeckTransition_apply (p q : M) (z : E4) :
    Tσ p q z = C q (σ ((C p).symm z)) := rfl

theorem actualDeckTransition_signedJacobian_offAxis (p q : M) (z : E4)
    (hz : z ∈ (Tσ p q).source)
    (hreg : ((C p).symm z).val ∈ range (capCoverInclusion x d n)) :
    0 < sgn q (Tσ p q z) * (fderiv ℝ (Tσ p q) z).det * sgn p z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let e := C p
  let f := C q
  let r := e.symm z
  let s := σ r
  let a := C r
  let b := C s
  let A := e.symm.trans a
  let B := b.symm.trans f
  let K := Tσ r s
  let T := Tσ p q
  obtain ⟨u,hu⟩ := hreg
  have hu' : r.val = .inl u := hu.symm
  have hz' : z ∈ e.target ∧ s ∈ f.source := by
    change z ∈ T.source at hz
    rw [nativeDeckTransition_source] at hz
    exact hz
  have ha : r ∈ a.source := mem_chart_source E4 r
  have hb : s ∈ b.source := mem_chart_source E4 s
  have hzA : z ∈ A.source := ⟨hz'.1,ha⟩
  have hA : A z = a r := rfl
  have ha' : a.symm (A z) = r := a.left_inv ha
  have hKA : K (A z) = b s := by
    change b (σ (a.symm (A z))) = b s
    rw [ha']
  have hKA' : A z ∈ K.source := by
    change A z ∈ (Tσ r s).source
    rw [nativeDeckTransition_source]
    refine ⟨a.map_source ha,?_⟩
    change σ (a.symm (A z)) ∈ b.source
    rw [ha']
    exact hb
  have hB : K (A z) ∈ B.source := by
    rw [hKA]
    refine ⟨b.map_source hb,?_⟩
    change b.symm (b s) ∈ f.source
    rw [b.left_inv hb]
    exact hz'.2
  have heC : ContinuousAt (σ ∘ e.symm) z :=
    (Homeomorph.continuous σ).continuousAt.comp
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz'.1))
  have hEv : ∀ᶠ v in 𝓝 z, σ (e.symm v) ∈ b.source :=
    heC.preimage_mem_nhds (b.open_source.mem_nhds hb)
  have heq : (fun v : E4 => B (K (A v))) =ᶠ[𝓝 z] T := by
    filter_upwards [A.open_source.mem_nhds hzA,hEv] with v hvA hvb
    have hg : a.symm (A v) = e.symm v := a.left_inv hvA.2
    change f (b.symm (b (σ (a.symm (A v))))) = f (σ (e.symm v))
    rw [hg,b.left_inv hvb]
  have hAs : ContDiffOn ℝ ∞ A A.source :=
    contMDiffOn_iff_contDiffOn.mp (originalInterior_overlap_contMDiff x d n hn p r)
  have hAd := (hAs.contDiffAt (A.open_source.mem_nhds hzA)).differentiableAt (by simp)
  have hKd := ((actualDeckTransition_smooth x d n hn r s).contDiffAt (K.open_source.mem_nhds hKA')).differentiableAt (by simp)
  have hBs : ContDiffOn ℝ ∞ B B.source :=
    contMDiffOn_iff_contDiffOn.mp (originalInterior_overlap_contMDiff x d n hn s q)
  have hBd := (hBs.contDiffAt (B.open_source.mem_nhds hB)).differentiableAt (by simp)
  have hDeriv : fderiv ℝ T z = (fderiv ℝ B (K (A z))).comp
      ((fderiv ℝ K (A z)).comp (fderiv ℝ A z)) := by
    rw [←heq.fderiv_eq]
    exact (hBd.hasFDerivAt.comp z (hKd.hasFDerivAt.comp z hAd.hasFDerivAt)).fderiv
  have hS₁ := sc02ChartTransition_calibrated x d n hn p r z hzA
  have hS₂ := sc02ChartTransition_calibrated x d n hn s q (K (A z)) hB
  have hS₃ := actualDeck_center_signedJacobian_positive x d n hn r u hu'
  have hval : B (K (A z)) = T z := by
    rw [hKA]
    change f (b.symm (b s)) = f s
    rw [b.left_inv hb]
  change 0 < sgn r (A z) * (fderiv ℝ A z).det * sgn p z at hS₁
  change 0 < sgn q (B (K (A z))) * (fderiv ℝ B (K (A z))).det * sgn s (K (A z)) at hS₂
  change 0 < sgn s (b s) * (fderiv ℝ K (a r)).det * sgn r (a r) at hS₃
  rw [hval] at hS₂
  rw [←hKA,←hA] at hS₃
  change 0 < sgn q (T z) * (fderiv ℝ T z).det * sgn p z
  rw [hDeriv]
  change 0 < sgn q (T z) * LinearMap.det ((fderiv ℝ B (K (A z))).toLinearMap.comp
    ((fderiv ℝ K (A z)).toLinearMap.comp (fderiv ℝ A z).toLinearMap)) * sgn p z
  rw [LinearMap.det_comp,LinearMap.det_comp]
  have hpos := mul_pos (mul_pos hS₂ hS₃) hS₁
  convert hpos using 1
  ring_nf
  rw [sc02ChartSign_square,sc02ChartSign_square]
  ring

#print axioms actualDeckTransition_signedJacobian_offAxis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
