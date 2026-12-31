import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes

universe u

open private completed_height_smooth_on_original_end from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The cut at one uses a strict inequality on each of the two cylinders. -/
private theorem retained_iff (G : Completion.Geometry disk) (q : ASDGeometry.Complement G) :
    q ∈ nativeCore G ↔ actualCompletedHeight disk q.val ≤ 1 := by
  constructor
  · intro h
    by_contra! ht
    obtain ⟨e, p, hp, he⟩ := actual_completed_height_above_core_is_on_an_original_end
      disk 1 (by norm_num) q.val ht
    apply h
    cases e
    · exact Or.inl ⟨p, hp, he⟩
    · exact Or.inr ⟨p, hp, he⟩
  · intro ht h
    have avoid (e : Bool) : q ∉ nativeEndRegion G e := by
      rintro ⟨p, hp, he⟩
      change ASDGeometry.openEndMap (d := disk) e p = q.val at he
      rw [← he, actualCompletedHeight_openEnd] at ht
      exact (not_lt_of_ge ht) hp
    rcases h with h | h
    · exact avoid false h
    · exact avoid true h

private theorem constant_germ (disk : ImmersedDisk K)
    (g : ℝ → ℝ) (a : ℝ) (ha : ∀ t ≤ (5 : ℝ) / 4, g t = a)
    (x : Completion.Ambient disk) (hx : actualCompletedHeight disk x < 5 / 4) :
    ∀ᶠ y in 𝓝 x, g (actualCompletedHeight disk y) = a := by
  have ho : IsOpen {y | actualCompletedHeight disk y < 5 / 4} :=
    isOpen_lt (actualCompletedHeight_continuous disk) continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy
  exact ha _ (le_of_lt hy)

/-- Smoothness at a seam uses only the plateau. On either open end the
height is a smooth inverse coordinate for the given completion. -/
private theorem smooth_profile (G : Completion.Geometry disk)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (a : ℝ)
    (ha : ∀ t ≤ (5 : ℝ) / 4, g t = a) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (g ∘ actualCompletedHeight disk) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro x
  by_cases h : actualCompletedHeight disk x < 5 / 4
  · exact (contMDiffAt_const (c := a)).congr_of_eventuallyEq
      (constant_germ disk g a ha x h)
  have ht : 1 < actualCompletedHeight disk x := by linarith
  obtain ⟨e, p, _, he⟩ := actual_completed_height_above_core_is_on_an_original_end
    disk 1 (by norm_num) x ht
  let E := ASDGeometry.openEndMap (d := disk) e
  have hx : x ∈ range E := ⟨p, he⟩
  have hOpen : Topology.IsOpenEmbedding E := by
    unfold E
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hOn : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (g ∘ actualCompletedHeight disk) (range E) :=
    hg.contMDiff.comp_contMDiffOn (completed_height_smooth_on_original_end G e)
  exact (hOn x hx).contMDiffAt (hOpen.isOpen_range.mem_nhds hx)

/-- At points on the axis the full-axis time theorem gives smoothness of
the scalar coordinate on the cover. Continuity of the uniformizing map
suffices in the lower region. -/
private theorem smooth_lift (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (a : ℝ)
    (ha : ∀ t ≤ (5 : ℝ) / 4, g t = a)
    (s : Completion.Surface disk) :
    let G := S.completion
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let F := ASDGeometry.uniformizingMap G ν C
    ContDiffOn ℝ ∞ ((g ∘ actualCompletedHeight disk) ∘ F) U := by
  intro G C U F
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let H := actualCompletedHeight disk
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  have hF : ContinuousOn F U :=
    C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases h : H (F z) < 5 / 4
  · have hFz : ContinuousAt F z := (hF z hz).continuousAt (hU.mem_nhds hz)
    have he := hFz.tendsto.eventually (constant_germ disk g a ha (F z) h)
    exact (contDiffAt_const (c := a)).congr_of_eventuallyEq he
  have ht : 1 < H (F z) := by linarith
  obtain ⟨e, p, hp, he⟩ := actual_completed_height_above_core_is_on_an_original_end
    disk 1 (by norm_num) (F z) ht
  let E := ASDGeometry.openEndMap (d := disk) e
  let O := U ∩ F ⁻¹' (E '' {w : UnitS3 × Completion.PositiveTime | 1 < w.2.val})
  obtain ⟨_, _, hOpen, hTime, _, _⟩ :=
    OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
      S hG s e
  have hzo : z ∈ O := ⟨hz, p, hp, he⟩
  have hTimeO : ContDiffOn ℝ ∞ (H ∘ F) O := hTime
  have hLift : ContDiffOn ℝ ∞ (g ∘ (H ∘ F)) O := hg.comp_contDiffOn hTimeO
  exact (hLift z hzo).contDiffAt ((show IsOpen O from hOpen).mem_nhds hzo)

private theorem time_velocity (p : UnitS3 × Completion.PositiveTime)
    (v : TangentSpace Completion.ambientEndModel p) :
    let T := fun z : UnitS3 × Completion.PositiveTime => z.2.val
    (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) T p v : ℝ) = v.2 := by
  intro T
  have hi : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) p.2 :=
    (contMDiff_subtype_val (U := Completion.positiveTimeOpen)
      (I := 𝓘(ℝ,ℝ)) (n := ∞) p.2).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,ℝ)
      (Prod.snd : UnitS3 × Completion.PositiveTime → Completion.PositiveTime) p :=
    mdifferentiableAt_snd
  have h := mfderiv_comp p hi hs
  rw [actual_open_subtype_inclusion_derivative, mfderiv_snd] at h
  exact DFunLike.congr_fun h v

/-- Evaluate first on a general product tangent. The sign enters only
when this tangent is selected from the physical frame. -/
private theorem profile_velocity (G : Completion.Geometry disk)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (e : Bool) (p : UnitS3 × Completion.PositiveTime)
    (v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := ASDGeometry.openEndMap (d := disk) e
    let f := g ∘ actualCompletedHeight disk
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f →
    (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) f (E p)
      (mfderiv Completion.ambientEndModel (𝓡 4) E p v) : ℝ) =
      v.2 * deriv g p.2.val := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E f hf
  let T := fun z : UnitS3 × Completion.PositiveTime => z.2.val
  have hT : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞ T :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).comp contMDiff_snd
  have hE : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ E := by
    unfold E
    cases e
    · exact G.innerOpenEnd_immersion.contMDiff
    · exact G.outerOpenEnd_immersion.contMDiff
  have he : f ∘ E = g ∘ T := by
    funext z
    exact congrArg g (actualCompletedHeight_openEnd disk e z)
  have h₁ := mfderiv_comp p ((hf (E p)).mdifferentiableAt (by simp))
    ((hE p).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp p ((hg.contMDiff (T p)).mdifferentiableAt (by simp))
    ((hT p).mdifferentiableAt (by simp))
  rw [he, h₂, mfderiv_eq_fderiv] at h₁
  have h := (DFunLike.congr_fun h₁ v).symm
  have hv : (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) T p v : ℝ) = v.2 :=
    time_velocity p v
  have scalar (x y : ℝ) : fderiv ℝ g x y = y * deriv g x := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul]
  exact h.trans ((congrArg (fderiv ℝ g p.2.val) hv).trans (scalar p.2.val v.2))

/-- The transition term has support away from the seam. For nonzero
values both inequalities are strict, including at the upper cut. -/
private theorem transition_support (disk : ImmersedDisk K)
    (f : Completion.Ambient disk → ℝ)
    (ha : ∀ y, actualCompletedHeight disk y ≤ 5 / 4 → f y = 0)
    (hb : ∀ y, 7 / 4 ≤ actualCompletedHeight disk y → f y = 0) :
    let M := Completion.Ambient disk
    let H := actualCompletedHeight disk
    IsCompact {y : M | H y ∈ Icc (5 / 4) (7 / 4)} ∧
    tsupport f ⊆ {y : M | H y ∈ Icc (5 / 4) (7 / 4)} ∧
    ∀ y : M, f y ≠ 0 → H y ∈ Ioo (5 / 4) (7 / 4) := by
  intro M H
  let A := {y : M | H y ∈ Icc (5 / 4) (7 / 4)}
  have hA : IsClosed A :=
    isClosed_Icc.preimage (actualCompletedHeight_continuous disk)
  have hB : IsCompact {y : M | H y ≤ 7 / 4} :=
    actualCompletedHeight_sublevel_isCompact disk (7 / 4) (by norm_num)
  have hsub : A ⊆ {y : M | H y ≤ 7 / 4} := fun _ hy => hy.2
  have hval (y : M) (hy : f y ≠ 0) : H y ∈ Ioo (5 / 4) (7 / 4) :=
    ⟨lt_of_not_ge (fun h => hy (ha y h)), lt_of_not_ge (fun h => hy (hb y h))⟩
  refine ⟨hB.of_isClosed_subset hA hsub, closure_minimal ?_ hA, hval⟩
  intro y hy
  exact ⟨(hval y hy).1.le, (hval y hy).2.le⟩

/-- Both profiles are supported in the same compact sublevel, including
the singular surface. The ambient derivatives apply on the whole end. -/
theorem physical_cutoff_and_derivative_lift_across_both_axes :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let G := S.completion
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let H := actualCompletedHeight disk
    let ℓ := fun y : M => 1 - χ (H y)
    let ρ := fun y : M => χ' (H y)
    let B := {y : M | H y ≤ 7 / 4}
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ℓ ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ρ ∧
    IsCompact B ∧ tsupport ℓ ⊆ B ∧ tsupport ρ ⊆ B ∧
    (IsCompact {y : M | H y ∈ Icc (5 / 4) (7 / 4)} ∧
      tsupport ρ ⊆ {y : M | H y ∈ Icc (5 / 4) (7 / 4)} ∧
      ∀ y : M, ρ y ≠ 0 → H y ∈ Ioo (5 / 4) (7 / 4)) ∧
    (∀ y : M, ℓ y ∈ Icc (0 : ℝ) 1) ∧
    (∀ y : M, H y ≤ 5 / 4 → ℓ y = 1 ∧ ρ y = 0) ∧
    (∀ y : M, 7 / 4 ≤ H y → ℓ y = 0 ∧ ρ y = 0) ∧
    (∀ q : P, q ∈ nativeCore G ↔ H q.val ≤ 1) ∧
    (∀ q ∈ nativeCore G, ∀ᶠ y in 𝓝 q.val, ℓ y = 1 ∧ ρ y = 0) ∧
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let F := ASDGeometry.uniformizingMap G ν C
      ContDiffOn ℝ ∞ (ℓ ∘ F) U ∧ ContDiffOn ℝ ∞ (ρ ∘ F) U ∧
      (∀ a : ℤ, EqOn ((ℓ ∘ F) ∘ ASDAdjoint.deckCoordinates ν a) (ℓ ∘ F) U ∧
        EqOn ((ρ ∘ F) ∘ ASDAdjoint.deckCoordinates ν a) (ρ ∘ F) U) ∧
      ∀ z ∈ U, 7 / 4 ≤ H (F z) → ℓ (F z) = 0 ∧ ρ (F z) = 0) ∧
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      let E := ASDGeometry.openEndMap (d := disk) e
      H (E p) = p.2.val ∧ ℓ (E p) = 1 - χ p.2.val ∧ ρ (E p) = χ' p.2.val ∧
      ∀ v : TangentSpace Completion.ambientEndModel p,
        let w := mfderiv Completion.ambientEndModel (𝓡 4) E p v
        (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) ℓ (E p) w : ℝ) = -(v.2 * χ' p.2.val) ∧
        (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) ρ (E p) w : ℝ) = v.2 * deriv χ' p.2.val := by
  intro K disk ν omega S hG χ χ' hχ hd _hc hbox hlo hhi G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro H ℓ ρ B
  let g := fun t : ℝ => 1 - χ t
  have hg : ContDiff ℝ ∞ g := contDiff_const.sub hχ
  have hderiv : deriv χ = χ' := funext fun t => (hd t).deriv
  have hχ' : ContDiff ℝ ∞ χ' := hderiv ▸ (contDiff_infty_iff_deriv.mp hχ).2
  have hgl (t : ℝ) (ht : t ≤ 5 / 4) : g t = 1 := by
    change 1 - χ t = 1
    rw [(hlo t ht).1, sub_zero]
  have hrl (t : ℝ) (ht : t ≤ 5 / 4) : χ' t = 0 := (hlo t ht).2
  have hl : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ℓ :=
    smooth_profile G g hg 1 hgl
  have hr : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ρ :=
    smooth_profile G χ' hχ' 0 hrl
  have hB : IsCompact B :=
    actualCompletedHeight_sublevel_isCompact disk (7 / 4) (by norm_num)
  have high (y : M) (hy : 7 / 4 ≤ H y) : ℓ y = 0 ∧ ρ y = 0 := by
    obtain ⟨ha, hb⟩ := hhi (H y) hy
    refine ⟨?_, hb⟩
    change 1 - χ (H y) = 0
    rw [ha, sub_self]
  have hsupp (f : M → ℝ) (hz : ∀ y : M, 7 / 4 ≤ H y → f y = 0) :
      tsupport f ⊆ B := by
    refine closure_minimal ?_ hB.isClosed
    intro y hy
    change H y ≤ 7 / 4
    exact le_of_not_gt fun h => hy (hz y h.le)
  have hnear (q : P) (hq : q ∈ nativeCore G) :
      ∀ᶠ y in 𝓝 q.val, ℓ y = 1 ∧ ρ y = 0 := by
    have ht : H q.val < 5 / 4 :=
      lt_of_le_of_lt ((retained_iff G q).mp hq) (by norm_num)
    exact (constant_germ disk g 1 hgl q.val ht).and
      (constant_germ disk χ' 0 hrl q.val ht)
  refine ⟨hl, hr, hB, hsupp ℓ (fun y hy => (high y hy).1),
    hsupp ρ (fun y hy => (high y hy).2),
    transition_support disk ρ (fun y hy => hrl (H y) hy) (fun y hy => (high y hy).2), ?_,
    fun y hy => ⟨hgl _ hy, hrl _ hy⟩, high, retained_iff G, hnear, ?_, ?_⟩
  · intro y
    obtain ⟨ha, hb⟩ := hbox (H y)
    change 0 ≤ 1 - χ (H y) ∧ 1 - χ (H y) ≤ 1
    exact ⟨sub_nonneg.mpr hb, sub_le_self _ ha⟩
  · intro s C U F
    refine ⟨smooth_lift S hG g hg 1 hgl s,
      smooth_lift S hG χ' hχ' 0 hrl s, ?_, fun z _ hz => high (F z) hz⟩
    intro a
    exact ⟨fun z hz => congrArg ℓ ((S.atlas.charts s).deck_base a z hz),
      fun z hz => congrArg ρ ((S.atlas.charts s).deck_base a z hz)⟩
  · intro e p E
    have ht : H (E p) = p.2.val := actualCompletedHeight_openEnd disk e p
    refine ⟨ht, congrArg g ht, congrArg χ' ht, ?_⟩
    intro v w
    refine ⟨?_, profile_velocity G χ' hχ' e p v hr⟩
    have hdg : deriv g p.2.val = -(χ' p.2.val) :=
      ((hd p.2.val).const_sub 1).deriv
    exact (profile_velocity G g hg e p v hl).trans (by rw [hdg, mul_neg])

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes
