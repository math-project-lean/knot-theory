import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03DeckCoveredCenterJacobian
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open ActualCapInteriorCyclicHcComplexRepresentation074 ActualCapInteriorCyclicSmoothAction075
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "C" => sc02Chart x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "σ" => capInteriorPositiveDeckHomeomorph x d n hn

theorem retainedPositiveDeck_smooth :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff I4 I4 ∞ (σ : M → M) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let F := capInteriorCyclicDiffeomorph x d n hn (Multiplicative.ofAdd (1 : ZMod n))
  have hF : (F : M → M) = (σ : M → M) := by
    funext p
    change (capInteriorCyclicHomeomorphRepresentation x d n hn (Multiplicative.ofAdd (1 : ZMod n))) p = _
    rw [capInteriorCyclicHomeomorphRepresentation_positive]
  rw [←hF]
  exact F.contMDiff

theorem retainedPositiveDeck_inverse_smooth :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff I4 I4 ∞ (Homeomorph.symm σ : M → M) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let F := capInteriorCyclicDiffeomorph x d n hn (Multiplicative.ofAdd (1 : ZMod n))
  have hF : (F.symm : M → M) = (Homeomorph.symm σ : M → M) := by
    funext p
    change (capInteriorCyclicHomeomorphRepresentation x d n hn (Multiplicative.ofAdd (1 : ZMod n))).symm p = _
    rw [capInteriorCyclicHomeomorphRepresentation_positive]
  rw [←hF]
  exact F.symm.contMDiff

def nativeDeckTransition (f : M ≃ₜ M) (p q : M) : OpenPartialHomeomorph E4 E4 :=
  ((C p).symm.trans f.toOpenPartialHomeomorph).trans (C q)

theorem nativeDeckTransition_source (f : M ≃ₜ M) (p q : M) :
    (nativeDeckTransition x d n hn f p q).source = (C p).target ∩
      (fun z => f ((C p).symm z)) ⁻¹' (C q).source := by
  ext z
  change (z ∈ (C p).target ∧ (C p).symm z ∈ (Set.univ : Set M)) ∧
    f ((C p).symm z) ∈ (C q).source ↔ _
  simp

theorem nativeDeckTransition_contDiffOn (f : M ≃ₜ M) (p q : M)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ f) :
    ContDiffOn ℝ ∞ (nativeDeckTransition x d n hn f p q)
      (nativeDeckTransition x d n hn f p q).source := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let e := C p
  let g := C q
  let U := e.target ∩ (fun z => f (e.symm z)) ⁻¹' g.source
  rw [nativeDeckTransition_source]
  have he : ContMDiffOn I4 I4 ∞ e.symm U :=
    (contMDiffOn_chart_symm (I := I4) (n := ∞) (x := p)).mono inter_subset_left
  have hF : ContMDiffOn I4 I4 ∞ (f ∘ e.symm) U := hf.comp_contMDiffOn he
  have hg : ContMDiffOn I4 I4 ∞ g g.source := contMDiffOn_chart (I := I4) (n := ∞) (x := q)
  exact contMDiffOn_iff_contDiffOn.mp (hg.comp hF inter_subset_right)

theorem actualDeckTransition_smooth (p q : M) :
    ContDiffOn ℝ ∞ (nativeDeckTransition x d n hn σ p q)
      (nativeDeckTransition x d n hn σ p q).source :=
  nativeDeckTransition_contDiffOn x d n hn σ p q (retainedPositiveDeck_smooth x d n hn)

#print axioms retainedPositiveDeck_smooth
#print axioms retainedPositiveDeck_inverse_smooth
#print axioms actualDeckTransition_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
