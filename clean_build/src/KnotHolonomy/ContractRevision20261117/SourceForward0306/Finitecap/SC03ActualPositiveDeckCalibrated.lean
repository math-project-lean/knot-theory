import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualDeckOffAxisAllFrames
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03NativeDeckJacobianNonzero
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03PartialChartDenseReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "C" => sc02Chart x d n hn
local notation "sgn" => sc02ChartSign x d n hn
local notation "σ" => capInteriorPositiveDeckHomeomorph x d n hn
local notation "T" => nativeDeckTransition x d n hn σ

/-- Exact positive generator preserves the actual calibrated SC02
orientation in every retained chart overlap, including the axis. -/
theorem actualDeckTransition_signedJacobian_positive (p q : M) :
    ∀ z ∈ (T p q).source,
      0 < sgn q (T p q z) * (fderiv ℝ (T p q) z).det * sgn p z := by
  let e := C p
  let f := C q
  let Ψ := T p q
  let U := Ψ.source
  let D := {z : E4 | z ∉ e.target ∨ (e.symm z).val ∈ range (capCoverInclusion x d n)}
  have hD : Dense D := partialChart_dense_preimage e (actualNativeRegular_dense x d n hn)
  have hS : U ⊆ e.target := by
    change (T p q).source ⊆ _
    rw [nativeDeckTransition_source]
    exact inter_subset_left
  have hF : MapsTo Ψ U f.target := fun z hz => (Ψ.map_source hz).1
  have h₁ : ContinuousOn (sgn q ∘ Ψ) U :=
    (sc02ChartSign_continuous x d n hn q).comp Ψ.continuousOn hF
  have h₂ : ContinuousOn (fun z => (fderiv ℝ Ψ z).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (((actualDeckTransition_smooth x d n hn p q).fderiv_of_isOpen (m := ∞) Ψ.open_source (by simp)).continuousOn)
  have h₃ : ContinuousOn (sgn p) U := (sc02ChartSign_continuous x d n hn p).mono hS
  apply nativeDeckSign_extend_product Ψ.open_source hD (sgn q ∘ Ψ)
    (sgn p) (fun z => (fderiv ℝ Ψ z).det) h₁ h₃ h₂
    (fun y _ => sc02ChartSign_square x d n hn q (Ψ y))
    (fun y _ => sc02ChartSign_square x d n hn p y)
    (actualDeckTransition_det_ne_zero x d n hn p q)
  intro y hy
  rcases hy.2 with hOut | hReg
  · exact (hOut (hS hy.1)).elim
  · exact actualDeckTransition_signedJacobian_offAxis x d n hn p q y hy.1 hReg

#print axioms actualDeckTransition_signedJacobian_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
