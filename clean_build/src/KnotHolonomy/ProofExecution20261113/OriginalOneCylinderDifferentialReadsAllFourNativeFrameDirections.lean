import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCylinderDifferentialReadsAllFourNativeFrameDirections

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The first coordinate in the target is a real number. Its only
nonconstant factor is the inclusion of the open positive time axis. -/
private theorem time_smooth (K : Representative) (e : Bool) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun p : EndBase K e × ↥Completion.PositiveTime => p.2.val) := by
  have ht : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞
      (Subtype.val : ↥Completion.PositiveTime → ℝ) :=
    contMDiff_subtype_val (U := Completion.PositiveTime)
  exact ht.comp contMDiff_snd

private theorem space_smooth (e : Bool)
    (σ : EndBase K e → Model 3) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ) :
    ContMDiff Completion.ambientEndModel (𝓡 3) ∞
      (fun p : EndBase K e × ↥Completion.PositiveTime => σ p.1) := by
  exact hσ.comp contMDiff_fst

/-- The chart has target the self-charted normed space, even though its
source has the boundary-first product structure. -/
private theorem chart_smooth (e : Bool)
    (σ : EndBase K e → Model 3) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ × Model 3) ∞
      (fun p : EndBase K e × ↥Completion.PositiveTime => (p.2.val, σ p.1)) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (time_smooth K e).prodMk (space_smooth e σ hσ)

/-- The open inclusion uses the identity in the original tangent
coordinates. In particular its derivative has no time rescaling. -/
private theorem time_derivative (e : Bool)
    (p : EndBase K e × ↥Completion.PositiveTime)
    (w : TangentSpace Completion.ambientEndModel p) :
    mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ)
      (fun q : EndBase K e × ↥Completion.PositiveTime => q.2.val) p w = w.2 := by
  let T := ↥Completion.PositiveTime
  let B := EndBase K e × T
  have hπ : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,ℝ)
      (Prod.snd : B → T) p := mdifferentiableAt_snd
  have hι : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (Subtype.val : T → ℝ) p.2 :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞)
      (U := Completion.PositiveTime)).mdifferentiableAt (by simp)
  change mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ)
    ((Subtype.val : T → ℝ) ∘ (Prod.snd : B → T)) p w = w.2
  rw [mfderiv_comp_apply p hι hπ w,
    actual_open_subtype_inclusion_derivative Completion.PositiveTime p.2, mfderiv_snd]
  rfl

private theorem space_derivative (e : Bool)
    (σ : EndBase K e → Model 3) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ)
    (p : EndBase K e × ↥Completion.PositiveTime)
    (w : TangentSpace Completion.ambientEndModel p) :
    mfderiv Completion.ambientEndModel (𝓡 3)
      (fun q : EndBase K e × ↥Completion.PositiveTime => σ q.1) p w =
      mfderiv (𝓡 3) (𝓡 3) σ p.1 w.1 := by
  let B := EndBase K e × ↥Completion.PositiveTime
  have hπ : MDifferentiableAt Completion.ambientEndModel (𝓡 3)
      (Prod.fst : B → EndBase K e) p := mdifferentiableAt_fst
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) σ p.1 :=
    hσ.mdifferentiableAt (by simp)
  change mfderiv Completion.ambientEndModel (𝓡 3)
    (σ ∘ (Prod.fst : B → EndBase K e)) p w = _
  rw [mfderiv_comp_apply p hd hπ w, mfderiv_fst]
  rfl

/-- This identity holds on every tangent vector before the four native
directions are inserted. -/
private theorem chart_derivative (e : Bool)
    (σ : EndBase K e → Model 3) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ)
    (p : EndBase K e × ↥Completion.PositiveTime)
    (w : TangentSpace Completion.ambientEndModel p) :
    mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ × Model 3)
      (fun q : EndBase K e × ↥Completion.PositiveTime => (q.2.val, σ q.1)) p w =
      (w.2, mfderiv (𝓡 3) (𝓡 3) σ p.1 w.1) := by
  have ht := (time_smooth K e).mdifferentiableAt (x := p) (by simp)
  have hs := (space_smooth e σ hσ).mdifferentiableAt (x := p) (by simp)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMk ht hs]
  exact Prod.ext (time_derivative e p w) (space_derivative e σ hσ p w)

/-- Evaluate the same differential on native sections before restricting
to a time slice. No chart inverse is necessary for this continuity. -/
private theorem continuous_chart_direction (e : Bool)
    (hν : 0 < (ν : ℝ))
    (σ : EndBase K e → Model 3) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ)
    (i : Fin 4) :
    let B := EndBase K e × ↥Completion.PositiveTime
    let Λ := fun p : B => (p.2.val, σ p.1)
    Continuous (fun p : B =>
      mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ × Model 3) Λ p
        (actualBoundaryCylinderDirection (K := K) e (ν : ℝ) 1 p i)) := by
  intro B Λ
  let J := Completion.ambientEndModel
  let I := 𝓘(ℝ,ℝ × Model 3)
  let X : B → TangentBundle J B := fun p =>
    ⟨p, actualBoundaryCylinderDirection (K := K) e (ν : ℝ) 1 p i⟩
  have hX : Continuous X :=
    (actual_boundary_cylinder_direction_is_jointly_native_smooth
      (K := K) e hν.ne' 1 i).continuous
  have hD : Continuous (tangentMap J I Λ) :=
    (chart_smooth e σ hσ).continuous_tangentMap (by simp)
  have hPair := (tangentBundleModelSpaceHomeomorph I).continuous.comp (hD.comp hX)
  exact continuous_snd.comp hPair

/-- Read the time-independent value of a direction by restricting its
continuous representative to a single section of the actual cylinder. -/
private theorem restrict_to_time_two (e : Bool)
    (hν : 0 < (ν : ℝ))
    (σ : EndBase K e → Model 3) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ)
    (i : Fin 4) (W : EndBase K e → ℝ × Model 3)
    (hW : ∀ p : EndBase K e × ↥Completion.PositiveTime,
      mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ × Model 3)
        (fun q : EndBase K e × ↥Completion.PositiveTime => (q.2.val, σ q.1)) p
        (actualBoundaryCylinderDirection (K := K) e (ν : ℝ) 1 p i) = W p.1) :
    Continuous W := by
  let t : ↥Completion.PositiveTime := ⟨2, by change (0 : ℝ) < 2; norm_num⟩
  let s : EndBase K e → EndBase K e × ↥Completion.PositiveTime := fun y => (y,t)
  have hs : Continuous s := continuous_id.prodMk continuous_const
  have hc := (continuous_chart_direction e hν σ hσ i).comp hs
  exact hc.congr (fun y => hW (s y))

/-- Preimage of the temporal slot in the actual native cylinder.
The spatial component vanishes by linearity, even for a singular σ. -/
private theorem temporal_slot (e : Bool) (ν : ℕ)
    (σ : EndBase K e → Model 3) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ)
    (p : EndBase K e × ↥Completion.PositiveTime) :
    mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ × Model 3)
      (fun q : EndBase K e × ↥Completion.PositiveTime => (q.2.val, σ q.1)) p
      (actualBoundaryCylinderDirection (K := K) e (ν : ℝ) 1 p 0) =
      ((1,0) : ℝ × Model 3) := by
  rw [chart_derivative e σ hσ p]
  simp only [actualBoundaryCylinderDirection, Fin.cons_zero, map_zero]

/-- The source puts the cone first, whereas the model target puts it
second. The spatial vector is evaluated at the original boundary point. -/
private theorem spatial_slot (e : Bool) (ν : ℕ)
    (σ : EndBase K e → Model 3) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ)
    (p : EndBase K e × ↥Completion.PositiveTime) (k : Fin 3) :
    mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ × Model 3)
      (fun q : EndBase K e × ↥Completion.PositiveTime => (q.2.val, σ q.1)) p
      (actualBoundaryCylinderDirection (K := K) e (ν : ℝ) 1 p k.succ) =
      ((0, mfderiv (𝓡 3) (𝓡 3) σ p.1
        (patchedConeFrame (ASDGeometry.endKnot (K := K) e)
          (ν : ℝ) 1 p.1 k)) : ℝ × Model 3) := by
  rw [chart_derivative e σ hσ p]
  simp only [actualBoundaryCylinderDirection, Fin.cons_succ]

/-- The boundary point recovered by the original off-surface proof has
exactly the original subtype value. -/
private theorem recovered_boundary_point
    (G : Completion.Geometry disk) (e : Bool)
    (p : EndBase K e × ↥Completion.PositiveTime) :
    ASDGeometry.endBoundaryPoint G e (p.1.val, p.2)
      (actual_boundary_cylinder_is_off_surface G e p) = p.1 := by
  apply Subtype.ext
  rfl

/-- Compare the native vector with the metric frame at its actual end
point. The linear map is the derivative of the given end inclusion. -/
private theorem native_frame_read
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (p : EndBase K e × ↥Completion.PositiveTime) (i : Fin 4) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv Completion.ambientEndModel (𝓡 4) (actualEndMap G e) p
        (actualBoundaryCylinderDirection (K := K) e (ν : ℝ) 1 p i) =
      actualEndMetricFrame S e (p.1.val, p.2)
        (actual_boundary_cylinder_is_off_surface G e p) 1 i := by
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualEndMap_derivative_is_original_endVector G e p]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [G, actualBoundaryCylinderDirection, actualEndMetricFrame, Fin.cons_zero]
  · simp only [G, actualBoundaryCylinderDirection, actualEndMetricFrame, Fin.cons_succ]
    exact congrArg
      (fun y : EndBase K e =>
        ASDGeometry.endVector S.completion e (p.1.val, p.2)
          (actual_boundary_cylinder_is_off_surface S.completion e p)
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k, 0))
      (recovered_boundary_point S.completion e p).symm

/-- A single chart differential reads the four original directions. The
model vectors depend only on the boundary variable, while the other
differential takes values in the metric frame at the full end point. -/
theorem one_cylinder_differential_reads_all_four_native_frame_directions :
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
    (∀ i, Continuous (E i)) ∧
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) ∧
    ContMDiff J I ∞ Λ ∧
    ∀ (p : B) (i : Fin 4),
      mfderiv J I Λ p (v p i) = E i p.1 ∧
      mfderiv J (𝓡 4) j p (v p i) =
        actualEndMetricFrame S e (p.1.val, p.2)
          (actual_boundary_cylinder_is_off_surface G e p) 1 i := by
  intro K disk ν omega S hν e G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B J j v σ hσ Λ E
  have hread : ∀ (p : B) (i : Fin 4),
      mfderiv J I Λ p (v p i) = E i p.1 := by
    intro p i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [E, Fin.cons_zero]
      exact temporal_slot e ν σ hσ p
    · simp only [E, Fin.cons_succ]
      exact spatial_slot e ν σ hσ p k
  have hc : ∀ i, Continuous (E i) := by
    intro i
    exact restrict_to_time_two e hν σ hσ i (E i) (fun p => hread p i)
  have hfirst : ∀ i y, (E i y).1 = if i = 0 then 1 else 0 := by
    intro i y
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [E]
    · simp [E]
  refine ⟨hc, hfirst, chart_smooth e σ hσ, ?_⟩
  intro p i
  exact ⟨hread p i, native_frame_read S e p i⟩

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
    (∀ i, Continuous (E i)) ∧
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) ∧
    ContMDiff J I ∞ Λ ∧
    ∀ (p : B) (i : Fin 4),
      mfderiv J I Λ p (v p i) = E i p.1 ∧
      mfderiv J (𝓡 4) j p (v p i) =
        actualEndMetricFrame S e (p.1.val, p.2)
          (actual_boundary_cylinder_is_off_surface G e p) 1 i := one_cylinder_differential_reads_all_four_native_frame_directions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCylinderDifferentialReadsAllFourNativeFrameDirections
