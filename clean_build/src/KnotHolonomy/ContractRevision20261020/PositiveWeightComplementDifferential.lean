import KnotHolonomy.ContractRevision20261020.PositiveWeightPositiveTimeDerivative

/-!
Exact original open-complement differential and literal end-time differential.
The inclusion inverse in ASDGeometry is its actual inverse: this is proved
from the restricted original chart, with genuine tangent model casts.  The
result evaluates d(time) on the original endVector, not on a substitute frame.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualComplement_inclusion_contMDiff :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact contMDiff_subtype_val

theorem actualComplement_mfderiv_inclusion (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q =
      ((tangentSpaceCastModel (𝓡 4) q.val).symm.toContinuousLinearMap).comp
        (tangentSpaceCastModel (𝓡 4) q).toContinuousLinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hm := ((actualComplement_inclusion_contMDiff G) q).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt (𝓡 4) (𝓡 4) q
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) =ᶠ[
        𝓝 ((extChartAt (𝓡 4) q) q)] id := by
    change (fun z : Model 4 => (chartAt (Model 4) q)
      ((chartAt (Model 4) q).symm z)) =ᶠ[𝓝 ((chartAt (Model 4) q) q)] id
    have ht : (chartAt (Model 4) q) q ∈ (chartAt (Model 4) q).target :=
      (chartAt (Model 4) q).map_source (mem_chart_source (Model 4) q)
    filter_upwards [(chartAt (Model 4) q).open_target.mem_nhds ht] with z hz
    exact (chartAt (Model 4) q).right_inv hz
  have hd : fderivWithin ℝ
      (writtenInExtChartAt (𝓡 4) (𝓡 4) q
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)) (range (𝓡 4))
          ((extChartAt (𝓡 4) q) q) = ContinuousLinearMap.id ℝ (Model 4) := by
    rw [show range (𝓡 4) = univ by simp,
      fderivWithin_univ, hw.fderiv_eq, fderiv_id]
  unfold mfderiv
  rw [ite_eq_left hm, hd]
  ext v
  rfl

theorem actualComplement_inclusion_isInvertible (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualComplement_mfderiv_inclusion G q]
  exact ⟨(tangentSpaceCastModel (𝓡 4) q).trans
    (tangentSpaceCastModel (𝓡 4) q.val).symm, rfl⟩

def actualComplementTime : ASDGeometry.Complement G → ℝ :=
  actualAttachedTime d ∘ Subtype.val

theorem actualComplementTime_continuous : Continuous (actualComplementTime G) :=
  (actualAttachedTime_continuous d).comp continuous_subtype_val

theorem actualComplementTime_contMDiffAt {q : ASDGeometry.Complement G}
    (ht : 0 < actualComplementTime G q) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (actualComplementTime G) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualAttachedTime_contMDiffAt_of_pos G ht).comp q
    (actualComplement_inclusion_contMDiff G q)

theorem actualComplementTime_endPoint (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    actualComplementTime G (ASDGeometry.endPoint G side p hp) = p.2.val :=
  actualAttachedTime_openEnd_all d side p

theorem actualEndTime_mvfderiv (p : UnitS3 × Completion.PositiveTime)
    (u : TangentSpace Completion.ambientEndModel p) :
    mvfderiv Completion.ambientEndModel
      (fun q : UnitS3 × Completion.PositiveTime => q.2.val) p u = u.2 := by
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply, actualEndTime_mfderiv]
  rfl

/-- Exact derivative on the SAME original endVector, for the entire positive
end.  In particular no sign is lost: both original collars use outward time. -/
theorem actualComplementTime_endVector (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (u : TangentSpace Completion.ambientEndModel p) :
    mvfderiv (𝓡 4) (actualComplementTime G) (ASDGeometry.endPoint G side p hp)
      (ASDGeometry.endVector G side p hp u) = u.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  have ht : 0 < actualAttachedTime d q.val := by
    change 0 < actualAttachedTime d (ASDGeometry.openEndMap (d := d) side p)
    rw [actualAttachedTime_openEnd_all d side p]
    exact p.2.property
  have hT := (actualAttachedTime_contMDiffAt_of_pos G ht).mdifferentiableAt (by simp)
  have hi := (actualComplement_inclusion_contMDiff G q).mdifferentiableAt (by simp)
  have hend : MDifferentiableAt Completion.ambientEndModel (𝓡 4)
      (ASDGeometry.openEndMap (d := d) side) p :=
    ((actualOpenEnd_isImmersion G side).contMDiff.contMDiffAt (x := p)).mdifferentiableAt (by simp)
  have he : actualAttachedTime d ∘ ASDGeometry.openEndMap (d := d) side =
      (fun r : UnitS3 × Completion.PositiveTime => r.2.val) := by
    funext r
    exact actualAttachedTime_openEnd_all d side r
  have hc : mvfderiv Completion.ambientEndModel
      (actualAttachedTime d ∘ ASDGeometry.openEndMap (d := d) side) p u =
      mvfderiv (𝓡 4) (actualAttachedTime d) q.val
        (mfderiv Completion.ambientEndModel (𝓡 4)
          (ASDGeometry.openEndMap (d := d) side) p u) :=
    congrArg (fun L => L u) (mvfderiv_comp p hT hend)
  rw [he, actualEndTime_mvfderiv] at hc
  change mvfderiv (𝓡 4)
    (actualAttachedTime d ∘ (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)) q
      ((mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q).inverse
          (mfderiv Completion.ambientEndModel (𝓡 4)
            (ASDGeometry.openEndMap (d := d) side) p u)) = _
  rw [mvfderiv_comp q hT hi, ContinuousLinearMap.comp_apply,
    (actualComplement_inclusion_isInvertible G q).self_apply_inverse]
  exact hc.symm

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
