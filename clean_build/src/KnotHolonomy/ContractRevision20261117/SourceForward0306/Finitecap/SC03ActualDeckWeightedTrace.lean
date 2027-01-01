import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualPositiveDeckCalibrated
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03DeckCompactScalarPullback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03MovedTraceTwoSupports
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "C" => sc02Chart x d n hn
local notation "sgn" => sc02ChartSign x d n hn
local notation "σ" => capInteriorPositiveDeckHomeomorph x d n hn
local notation "T" => nativeDeckTransition x d n hn σ
local notation "Pb" => nativeScalarPullback x d n hn σ (retainedPositiveDeck_smooth x d n hn)
local notation "Fsup" => actualTopFormSupport x d n hn

theorem actualPositiveWeightedTrace_core (a b : Top) (p q : M) (u v : M → ℝ)
    (hu : tsupport u ⊆ (C p).source) (hv : tsupport v ⊆ (C q).source)
    (hS : Fsup b.val ⊆ σ ⁻¹' Fsup a.val)
    (hcoef : ∀ z ∈ (T p q).source,
      originalTopCoefficient x d n hn b.val p z =
      (fderiv ℝ (T p q) z).det • originalTopCoefficient x d n hn a.val q (T p q z)) :
    chartTrace (C p) (u * (v ∘ σ)) (signedTopCoefficient x d n hn b.val p) =
    chartTrace (C q) (v * (u ∘ Homeomorph.symm σ)) (signedTopCoefficient x d n hn a.val q) := by
  let e := C p
  let f := C q
  let g := (Homeomorph.toOpenPartialHomeomorph σ).trans f
  have hTsrc : (e.symm.trans g).source = (T p q).source := by
    rw [nativeDeckTransition_source]
    ext y
    change (y ∈ e.target ∧ ((e.symm y ∈ (Set.univ : Set M)) ∧ σ (e.symm y) ∈ f.source)) ↔
      y ∈ e.target ∧ σ (e.symm y) ∈ f.source
    simp
  have hD (z : E4) (hz : z ∈ (e.symm.trans g).source) :
      HasFDerivAt (e.symm.trans g) (fderiv ℝ (e.symm.trans g) z) z := by
    rw [hTsrc] at hz
    exact (((actualDeckTransition_smooth x d n hn p q).contDiffAt
       ((T p q).open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact movedTrace_support_match e f σ u v
    (originalTopCoefficient x d n hn b.val p) (originalTopCoefficient x d n hn a.val q)
    (sgn p) (sgn q) (Fsup b.val) (Fsup a.val)
    (homeomorph_preimage_compact x d n hn a.property σ) hS hu hv
    (fun z _ => signedTopCoefficient_zero x d n hn b.val p z)
    (fun z _ => signedTopCoefficient_zero x d n hn a.val q z)
    hD (sc02ChartSign_square x d n hn p) (sc02ChartSign_square x d n hn q)
    (fun z hz => actualDeckTransition_signedJacobian_positive x d n hn p q z (hTsrc ▸ hz))
    (fun z hz => hcoef z (hTsrc ▸ hz))

theorem actualPositiveWeightedTrace (a : Top) (p q : M) (u v : M → ℝ)
    (hu : tsupport u ⊆ (C p).source) (hv : tsupport v ⊆ (C q).source) :
    chartTrace (C p) (u * (v ∘ σ))
      (signedTopCoefficient x d n hn (actualPositiveCompactPullback x d n hn a).val p) =
    chartTrace (C q) (v * (u ∘ Homeomorph.symm σ)) (signedTopCoefficient x d n hn a.val q) := by
  apply actualPositiveWeightedTrace_core x d n hn a _ p q u v hu hv
    (actualPositiveCompactPullback_support x d n hn a)
  intro z hz
  exact nativeTopCoefficient_pullback x d n hn σ p q z a.val (actualPositiveCompactPullback x d n hn a).val
    (retainedPositiveDeck_smooth x d n hn)
    (nativeScalarPullback_apply x d n hn σ (retainedPositiveDeck_smooth x d n hn) 4 a.val)
    hz

#print axioms actualPositiveWeightedTrace_core
#print axioms actualPositiveWeightedTrace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
