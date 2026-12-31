import KnotHolonomy.ProofExecution20261113.OriginalOneCylinderDifferentialReadsAllFourNativeFrameDirections

noncomputable section
open Set Filter Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false
open OriginalOneCylinderDifferentialReadsAllFourNativeFrameDirections

namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameInverseCylinderChartCarriesTheFourEndDirections

universe u

/-- The selected inverse transports all the chart vectors back at once.
The inverse laws are differentiated on their respective open domains. -/
theorem the_very_same_inverse_cylinder_chart_carries_the_four_end_directions :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ e : Bool,
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ,F)
    let B := Y × T
    let J := Completion.ambientEndModel
    let j := actualEndMap G e
    let v := actualBoundaryCylinderDirection (K := K) e (ν : ℝ) 1
    ∀ σ : Y → Model 3, ContMDiff (𝓡 3) (𝓡 3) ∞ σ →
    let Λ := fun p : B => (p.2.val, σ p.1)
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let D := Ioi (1 : ℝ) ×ˢ range σ
    IsOpen (range σ) →
    ∀ κ : F → B, ContMDiffOn I J ∞ κ D →
    (∀ z ∈ D, Λ (κ z) = z) →
    (∀ p : B, 1 < p.2.val → κ (Λ p) = p) →
    (∀ i, Continuous (E i)) ∧
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) ∧
    ∀ p : B, 1 < p.2.val →
      (mfderiv J I Λ p).IsInvertible ∧
      ∀ i : Fin 4,
        mfderiv I J κ (Λ p) (E i p.1) = v p i ∧
        mfderiv I (𝓡 4) (j ∘ κ) (Λ p) (E i p.1) =
          actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface G e p) 1 i := by
  intro K disk ν omega S hν e G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B J j v σ hσ Λ E D hσopen κ hκ hR hL
  obtain ⟨hc, hfirst, hΛ, hread⟩ :=
    one_cylinder_differential_reads_all_four_native_frame_directions S hν e σ hσ
  refine ⟨hc, hfirst, ?_⟩
  intro p hp
  have hD : IsOpen D := isOpen_Ioi.prod hσopen
  have hz : Λ p ∈ D := ⟨hp, p.1, rfl⟩
  have hn : D ∈ 𝓝 (Λ p) := hD.mem_nhds hz
  have hκd : MDifferentiableAt I J κ (Λ p) :=
    (hκ.mdifferentiableOn (by simp)).mdifferentiableAt hn
  have hΛd : MDifferentiableAt J I Λ p := hΛ.mdifferentiableAt (by simp)
  have hkp : κ (Λ p) = p := hL p hp
  have hleft : κ ∘ Λ =ᶠ[𝓝 p] id := by
    have ht : Continuous (fun q : B => q.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hnear : ∀ᶠ q : B in 𝓝 p, 1 < q.2.val :=
      ht.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)
    filter_upwards [hnear] with q hq
    exact hL q hq
  have hright : Λ ∘ κ =ᶠ[𝓝 (Λ p)] id := by
    filter_upwards [hn] with z hz'
    exact hR z hz'
  let d := mfderiv J I Λ p
  let b := mfderiv I J κ (Λ p)
  have hbd : b.comp d = ContinuousLinearMap.id ℝ _ := by
    have h := mfderiv_comp p hκd hΛd
    rw [hleft.mfderiv_eq, mfderiv_id] at h
    apply ContinuousLinearMap.ext
    intro w
    exact (DFunLike.congr_fun h w).symm
  have hdb : d.comp b = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro w
    have h := mfderiv_comp_apply_of_eq (x := Λ p) (y := p) hΛd hκd hkp w
    rw [hright.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse hdb hbd, ?_⟩
  intro i
  have he : d (v p i) = E i p.1 := (hread p i).1
  have hb : b (E i p.1) = v p i := by
    rw [← he]
    exact DFunLike.congr_fun hbd (v p i)
  refine ⟨hb, ?_⟩
  have hj : MDifferentiableAt J (𝓡 4) j p :=
    (actualEndMap_smooth G e).mdifferentiableAt (by simp)
  calc
    mfderiv I (𝓡 4) (j ∘ κ) (Λ p) (E i p.1) =
        mfderiv J (𝓡 4) j p (b (E i p.1)) :=
      mfderiv_comp_apply_of_eq (x := Λ p) (y := p) hj hκd hkp (E i p.1)
    _ = mfderiv J (𝓡 4) j p (v p i) := by rw [hb]
    _ = _ := (hread p i).2

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ e : Bool,
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ,F)
    let B := Y × T
    let J := Completion.ambientEndModel
    let j := actualEndMap G e
    let v := actualBoundaryCylinderDirection (K := K) e (ν : ℝ) 1
    ∀ σ : Y → Model 3, ContMDiff (𝓡 3) (𝓡 3) ∞ σ →
    let Λ := fun p : B => (p.2.val, σ p.1)
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let D := Ioi (1 : ℝ) ×ˢ range σ
    IsOpen (range σ) →
    ∀ κ : F → B, ContMDiffOn I J ∞ κ D →
    (∀ z ∈ D, Λ (κ z) = z) →
    (∀ p : B, 1 < p.2.val → κ (Λ p) = p) →
    (∀ i, Continuous (E i)) ∧
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) ∧
    ∀ p : B, 1 < p.2.val →
      (mfderiv J I Λ p).IsInvertible ∧
      ∀ i : Fin 4,
        mfderiv I J κ (Λ p) (E i p.1) = v p i ∧
        mfderiv I (𝓡 4) (j ∘ κ) (Λ p) (E i p.1) =
          actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface G e p) 1 i := the_very_same_inverse_cylinder_chart_carries_the_four_end_directions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameInverseCylinderChartCarriesTheFourEndDirections
