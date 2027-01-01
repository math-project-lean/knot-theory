import KnotHolonomy.ContractRevision20261020.PositiveWeightNormalDilationAxis

/-!
The literal differential of the original PositiveTime open inclusion.
Its preferred chart is the restriction of the identity chart of ℝ.  This
proves the identity from that actual chart, without introducing a separate
coordinate or assuming a differential formula for a subtype map.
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

theorem actualPositiveTime_mfderiv_val (t : Completion.PositiveTime)
    (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) t v = v := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (Subtype.val : Completion.PositiveTime → ℝ) := contMDiff_subtype_val
  have hm := (hs t).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) t
      (Subtype.val : Completion.PositiveTime → ℝ) =ᶠ[
        𝓝 ((extChartAt 𝓘(ℝ, ℝ) t) t)] id := by
    change (fun x : ℝ => ((chartAt ℝ t).symm x).val) =ᶠ[𝓝 t.val] id
    have ht : t.val ∈ (chartAt ℝ t).target :=
      (chartAt ℝ t).map_source (mem_chart_source ℝ t)
    filter_upwards [(chartAt ℝ t).open_target.mem_nhds ht] with x hx
    change (chartAt ℝ t) ((chartAt ℝ t).symm x) = x
    exact (chartAt ℝ t).right_inv hx
  have hd : fderivWithin ℝ
      (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) t
        (Subtype.val : Completion.PositiveTime → ℝ)) (range 𝓘(ℝ, ℝ))
          ((extChartAt 𝓘(ℝ, ℝ) t) t) = ContinuousLinearMap.id ℝ ℝ := by
    rw [show range 𝓘(ℝ, ℝ) = univ by simp,
      fderivWithin_univ, hw.fderiv_eq, fderiv_id]
  unfold mfderiv
  rw [ite_eq_left hm, hd]
  rfl

/-- The original end product's second component is precisely the
differential of its literal attached time. -/
theorem actualEndTime_mfderiv (p : UnitS3 × Completion.PositiveTime)
    (u : TangentSpace Completion.ambientEndModel p) :
    mfderiv Completion.ambientEndModel 𝓘(ℝ, ℝ)
      (fun q : UnitS3 × Completion.PositiveTime => q.2.val) p u = u.2 := by
  have he : (fun q : UnitS3 × Completion.PositiveTime => q.2.val) =
      (Subtype.val : Completion.PositiveTime → ℝ) ∘ Prod.snd := rfl
  rw [he, mfderiv_comp p
    ((contMDiff_subtype_val (U := Completion.positiveTimeOpen) (n := ∞)
      p.2).mdifferentiableAt (by simp))
    ((contMDiffAt_snd (n := ∞)).mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mfderiv_snd]
  exact actualPositiveTime_mfderiv_val p.2 u.2

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
