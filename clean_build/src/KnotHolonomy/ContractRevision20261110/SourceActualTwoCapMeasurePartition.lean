import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
import KnotHolonomy.ContractRevision20261109.SourceMeasurePartitionReconstruction
import Mathlib.Tactic.FinCases

/-! A literal measurable partition of the SAME compact two-cap X, obtained
from its disjoint cap images and the retained original remainder. This is
for direct gluing of already matched physical measures; it is not an
orbifold-smooth partition of unity and supplies no local elliptic estimate.
The final physical caller must supply the two actual cap measures and the
actual restricted S.measure, with proved seam equalities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
open Set Function Topology MeasureTheory
open scoped Topology ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMeasurePartition
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open SourceFiniteDensityMeasureGluing SourceMeasurePartitionReconstruction

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

/-- The fixed measurable structure is the Borel structure of the existing X. -/
instance actualTwoCapMeasurableSpace : MeasurableSpace (ActualTwoCapAttachment x d G) :=
  borel (ActualTwoCapAttachment x d G)

instance actualTwoCapBorelSpace : BorelSpace (ActualTwoCapAttachment x d G) := ⟨rfl⟩

def actualMeasureOutgoing : Set (ActualTwoCapAttachment x d G) :=
  range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl)

def actualMeasureIncoming : Set (ActualTwoCapAttachment x d G) :=
  range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr)

theorem actualMeasureOutgoing_open : IsOpen (actualMeasureOutgoing x d G) :=
  ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp IsOpenEmbedding.inl).isOpen_range

theorem actualMeasureIncoming_open : IsOpen (actualMeasureIncoming x d G) :=
  ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp IsOpenEmbedding.inr).isOpen_range

theorem actualMeasureCaps_disjoint : Disjoint (actualMeasureOutgoing x d G) (actualMeasureIncoming x d G) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp⟩ ⟨q,hq⟩
  have he := leftInclusion_injective (actualTwoCapOverlap x d G) (hp.trans hq.symm)
  cases he

variable (gamma : ℝ)

def actualMeasureCover (i : Fin 3) : Set (ActualTwoCapAttachment x d G) :=
  if i = 0 then actualMeasureOutgoing x d G
  else if i = 1 then actualMeasureIncoming x d G
  else range (retainedOriginalInclusion x d G gamma)

theorem actualMeasureCover_open (i : Fin 3) : IsOpen (actualMeasureCover x d G gamma i) := by
  fin_cases i
  · simpa [actualMeasureCover] using actualMeasureOutgoing_open x d G
  · simpa [actualMeasureCover] using actualMeasureIncoming_open x d G
  · simpa [actualMeasureCover] using
      (retainedOriginalInclusion_isOpenEmbedding x d G gamma).isOpen_range

/-- Index 2 takes precisely the remainder after the two disjoint caps. -/
def actualMeasureDensity (i : Fin 3) : ActualTwoCapAttachment x d G → ℝ≥0∞ :=
  if i = 0 then (actualMeasureOutgoing x d G).indicator (fun _ => 1)
  else if i = 1 then (actualMeasureIncoming x d G).indicator (fun _ => 1)
  else ((actualMeasureOutgoing x d G ∪ actualMeasureIncoming x d G)ᶜ).indicator (fun _ => 1)

theorem actualMeasureDensity_measurable (i : Fin 3) : Measurable (actualMeasureDensity x d G i) := by
  fin_cases i
  · exact measurable_const.indicator (actualMeasureOutgoing_open x d G).measurableSet
  · exact measurable_const.indicator (actualMeasureIncoming_open x d G).measurableSet
  · exact measurable_const.indicator
      (((actualMeasureOutgoing_open x d G).union (actualMeasureIncoming_open x d G)).measurableSet.compl)

theorem actualMeasureDensity_sum (z : ActualTwoCapAttachment x d G) :
    ∑ i : Fin 3, actualMeasureDensity x d G i z = 1 := by
  by_cases hp : z ∈ actualMeasureOutgoing x d G
  · have hm : z ∉ actualMeasureIncoming x d G :=
      fun hm => Set.disjoint_left.mp (actualMeasureCaps_disjoint x d G) hp hm
    simp [Fin.sum_univ_three,actualMeasureDensity,hp,hm]
  · by_cases hm : z ∈ actualMeasureIncoming x d G
    · simp [Fin.sum_univ_three,actualMeasureDensity,hp,hm]
    · simp [Fin.sum_univ_three,actualMeasureDensity,hp,hm]

theorem actualMeasureDensity_zero (hgamma : 0 < gamma) (i : Fin 3)
    (z : ActualTwoCapAttachment x d G) (hz : z ∉ actualMeasureCover x d G gamma i) :
    actualMeasureDensity x d G i z = 0 := by
  fin_cases i
  · simpa [actualMeasureDensity,actualMeasureCover] using
      indicator_of_notMem (show z ∉ actualMeasureOutgoing x d G from hz) (fun _ => (1 : ℝ≥0∞))
  · simpa [actualMeasureDensity,actualMeasureCover] using
      indicator_of_notMem (show z ∉ actualMeasureIncoming x d G from hz) (fun _ => (1 : ℝ≥0∞))
  · have hc : z ∈ actualMeasureOutgoing x d G ∪ actualMeasureIncoming x d G ∪
        range (retainedOriginalInclusion x d G gamma) := by
      rw [actualMeasureOutgoing, actualMeasureIncoming,
        actualTwoCap_shrunk_three_piece_cover x d G gamma hgamma]
      exact mem_univ z
    have hz0 : z ∉ range (retainedOriginalInclusion x d G gamma) := hz
    have hcap : z ∈ actualMeasureOutgoing x d G ∪ actualMeasureIncoming x d G := hc.resolve_right hz0
    change ((actualMeasureOutgoing x d G ∪ actualMeasureIncoming x d G)ᶜ).indicator
      (fun _ => (1 : ℝ≥0∞)) z = 0
    have hnot : z ∉ (actualMeasureOutgoing x d G ∪ actualMeasureIncoming x d G)ᶜ :=
      fun hn => hn hcap
    exact indicator_of_notMem hnot _

/-- The measures remain parameters only until the actual physical tuple
caller supplies them. No generic consistency premise is an input to SOURCE. -/
def actualThreePieceMeasure (nu : Fin 3 → Measure (ActualTwoCapAttachment x d G)) :
    Measure (ActualTwoCapAttachment x d G) :=
  finiteDensityMeasure nu id (actualMeasureDensity x d G)

theorem actualThreePieceMeasure_restrict (hgamma : 0 < gamma)
    (nu : Fin 3 → Measure (ActualTwoCapAttachment x d G)) (q : Fin 3)
    (hcompat : ∀ i, (nu i).restrict (actualMeasureCover x d G gamma q) =
      (nu q).restrict (actualMeasureCover x d G gamma i)) :
    (actualThreePieceMeasure x d G nu).restrict (actualMeasureCover x d G gamma q) = nu q :=
  finiteDensityMeasure_restrict nu (actualMeasureCover x d G gamma) id
    (actualMeasureDensity x d G) q
    (fun i => (actualMeasureCover_open x d G gamma i).measurableSet)
    (actualMeasureDensity_measurable x d G)
    (actualMeasureDensity_zero x d G gamma hgamma)
    (actualMeasureDensity_sum x d G) hcompat

theorem actualThreePieceMeasure_unique (hgamma : 0 < gamma)
    (nu : Fin 3 → Measure (ActualTwoCapAttachment x d G))
    (sigma : Measure (ActualTwoCapAttachment x d G))
    (hlocal : ∀ i, sigma.restrict (actualMeasureCover x d G gamma i) = nu i) :
    sigma = actualThreePieceMeasure x d G nu :=
  measure_eq_finiteDensityMeasure sigma nu (actualMeasureCover x d G gamma) id
    (actualMeasureDensity x d G)
    (fun i => (actualMeasureCover_open x d G gamma i).measurableSet)
    (actualMeasureDensity_measurable x d G)
    (actualMeasureDensity_zero x d G gamma hgamma)
    (actualMeasureDensity_sum x d G) hlocal

#print axioms actualMeasureCaps_disjoint
#print axioms actualMeasureDensity_sum
#print axioms actualMeasureDensity_zero
#print axioms actualThreePieceMeasure_restrict
#print axioms actualThreePieceMeasure_unique
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMeasurePartition
