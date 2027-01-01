import KnotHolonomy.ContractRevision20261020.PositiveWeightLiftLocalization

/-!
The literal end time near its exact boundary t = 1.

This file attaches the time function to the original quotient and to every
supplied adapted normal chart.  Its ordinary smoothness is derived from the
given actual open end embeddings and immersions, with no replacement time
coordinate.  Orbifold smoothness across the normal axis is a subsequent
metric consequence; it is not claimed by the ordinary chart statements here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} (d : ImmersedDisk K)

/-- No cutoff occurs in this identity: it reads the original attached time
on the entire original positive-time end. -/
theorem actualAttachedTime_openEnd_all (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    actualAttachedTime d (ASDGeometry.openEndMap (d := d) side p) = p.2.val := by
  cases side <;> rfl

/-- The original open surface end, with the same side convention as openEndMap. -/
def actualOpenSurfaceEnd (side : Bool) :
    Circle × Completion.PositiveTime → Completion.Surface d :=
  if side then Completion.outerOpenSurfaceEnd d else Completion.innerOpenSurfaceEnd d

/-- Its ambient image is the same surface map already fixed in Completion. -/
theorem actualOpenSurfaceEnd_ambient (side : Bool)
    (p : Circle × Completion.PositiveTime) :
    Completion.surfaceMap d (actualOpenSurfaceEnd d side p) =
      ASDGeometry.openEndMap (d := d) side
        ((if side then K p.1 else unknotRepresentative p.1), p.2) := by
  cases side with
  | false =>
      exact Completion.surfaceMap_innerEnd d (p.1, Completion.positiveTimeToEndTime p.2)
  | true =>
      exact Completion.surfaceMap_outerEnd d (p.1, Completion.positiveTimeToEndTime p.2)

theorem actualAttachedTime_openSurfaceEnd (side : Bool)
    (p : Circle × Completion.PositiveTime) :
    actualAttachedTime d (Completion.surfaceMap d (actualOpenSurfaceEnd d side p)) =
      p.2.val := by
  rw [actualOpenSurfaceEnd_ambient]
  exact actualAttachedTime_openEnd_all d side _

variable {d} (G : Completion.Geometry d)

theorem actualOpenSurfaceEnd_contMDiff (side : Bool) :
    letI := G.surfaceCharts
    ContMDiff Completion.surfaceEndModel (𝓡 2) ∞
      (actualOpenSurfaceEnd d side) := by
  letI := G.surfaceCharts
  cases side with
  | false => exact G.innerOpenSurfaceEnd_immersion.contMDiff
  | true => exact G.outerOpenSurfaceEnd_immersion.contMDiff

theorem actualAttachedTime_contMDiff_on_openEnd (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : actualEndOpen G side => actualAttachedTime d q.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have ht : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (fun p : UnitS3 × Completion.PositiveTime => p.2.val) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ))
      (U := Completion.positiveTimeOpen)).comp contMDiff_snd
  have hs := ht.comp (actualEndHomeomorph_symm_contMDiff G side)
  apply hs.congr
  intro q
  change actualAttachedTime d q.val = ((actualEndHomeomorph G side).symm q).2.val
  rw [← actualEndHomeomorph_apply_symm_val G side q]
  exact actualAttachedTime_openEnd_all d side _

/-- In particular this applies to every point with actual time exactly 1. -/
theorem actualAttachedTime_contMDiffAt_of_pos {q : Completion.Ambient d}
    (ht : 0 < actualAttachedTime d q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (actualAttachedTime d) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨side, p, hp⟩ := exists_actualOpenEnd_of_attachedTime_pos d q ht
  let qo : actualEndOpen G side := ⟨q, ⟨p, hp⟩⟩
  have hs := (actualAttachedTime_contMDiff_on_openEnd G side).contMDiffAt (x := qo)
  exact contMDiffAt_subtype_iff.mp hs

/-- The actual time read in the original ordinary adapted normal chart. -/
def actualNormalChartTime (C : ASDGeometry.AdaptedNormalChart G) : Model 4 → ℝ :=
  actualAttachedTime d ∘ C.chart

theorem actualNormalChartTime_contDiffAt (C : ASDGeometry.AdaptedNormalChart G)
    {z : Model 4} (hz : z ∈ C.chart.source)
    (ht : 0 < actualNormalChartTime G C z) :
    ContDiffAt ℝ ∞ (actualNormalChartTime G C) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ((actualAttachedTime_contMDiffAt_of_pos G ht).comp z
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz))).contDiffAt

/-- Ordinary smoothness on the full positive-time part of this exact chart,
including its divisor and the exact t = 1 level. -/
theorem actualNormalChartTime_contDiffOn (C : ASDGeometry.AdaptedNormalChart G) :
    ContDiffOn ℝ ∞ (actualNormalChartTime G C)
      {z | z ∈ C.chart.source ∧ 0 < actualNormalChartTime G C z} := by
  intro z hz
  exact (actualNormalChartTime_contDiffAt G C hz.1 hz.2).contDiffWithinAt

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
