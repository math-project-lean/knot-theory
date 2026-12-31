import KnotHolonomy.ProofExecution20261113.OriginalTheSamePuncturedBallHasADeckInvariantPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalTheSameAxisBallProvidesAPhysicalPrimitiveAtTheAmbientCenter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 230000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle Matrix InnerProductSpace BigOperators
open OriginalTheSignedAxesSupplyTheSameColumnCurvature
open OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential
open OriginalTheSamePuncturedBallHasADeckInvariantPrimitive
open private pulledCoefficient_apply from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePuncturedBallHasADeckInvariantPrimitive
open private open_image_of_chart_window lift_of_point_in_window from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameAxisBallProvidesAPhysicalPrimitiveAtTheAmbientCenter
open private actual_axis_ball_branch from
  KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoOrbifoldRowsSupplyTheActualAxisPotential

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

private theorem physical_potential_from_the_same_punctured_reads (ν : ℕ) (hν : 0 < ν)
    (C : ASDGeometry.AdaptedNormalChart G) (α : Coefficient G)
    (B : Set (Model 4)) (hB : IsOpen B) (f : Model 4 → ℂ) :
    let _E := Model 4
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let Boff : Set D := {z | z.val ∈ B}
    let φ := ASDAdjoint.coverPoint ν C
    let _j := ASDAdjoint.coverTangent ν C
    let V := φ '' Boff
    let a := pulledCoefficient ν C α
    (∀ z : D, z ∈ Boff → ContDiffAt ℝ ∞ f z.val ∧ HasFDerivAt f (a z.val) z.val) →
    (∀ z w : D, z ∈ Boff → w ∈ Boff → φ z = φ w → f z.val = f w.val) →
    ∃ u : P → ℂ, ∀ q ∈ V,
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ u q ∧ mfderiv (𝓡 4) 𝓘(ℝ,ℂ) u q = α q := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E P D Boff φ j V a hf hsame
  let uLoc (q : P) : ℂ := if hq : q ∈ V then f (Classical.choose hq).val else 0
  have hValue (z : D) (hz : z ∈ Boff) : uLoc (φ z) = f z.val := by
    have hq : φ z ∈ V := ⟨z,hz,rfl⟩
    let w : D := Classical.choose hq
    have hw := Classical.choose_spec hq
    change (if h : φ z ∈ V then f (Classical.choose h).val else 0) = _
    rw [dite_eq_left hq]
    exact hsame w z hw.1 hz hw.2
  have hLocal (z : D) (hz : z ∈ Boff) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ uLoc (φ z) ∧
      (∀ v : E, mfderiv (𝓡 4) 𝓘(ℝ,ℂ) uLoc (φ z) (j z v) = a z.val v) ∧
      Function.Surjective (j z) := by
    obtain ⟨e,L,hL,hzL,hLD,hLB,hLE,he,hForward,hBack,hTangent,hSurj⟩ :=
      actual_axis_ball_branch G (Nat.ne_of_gt hν) C B hB z hz
    have hPoint : e z.val = φ z := he z hzL
    have hInverse : e.symm (φ z) = z.val := by rw [← hPoint, e.left_inv (hLE hzL)]
    have hOpenImg := e.isOpen_image_of_subset_source hL hLE
    have hImgMem : φ z ∈ e '' L := ⟨z.val,hzL,hPoint⟩
    have hGerm : uLoc =ᶠ[𝓝 (φ z)] f ∘ e.symm := by
      filter_upwards [hOpenImg.mem_nhds hImgMem] with y hy
      obtain ⟨x,hx,rfl⟩ := hy
      let w : D := ⟨x,hLD hx⟩
      change uLoc (e x) = f (e.symm (e x))
      rw [e.left_inv (hLE hx), he w hx]
      exact hValue w (hLB hx)
    have hSmoothLift : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f (e.symm (φ z)) := by
      rw [hInverse]
      exact (hf z hz).1.contMDiffAt
    have hSmoothAt : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ uLoc (φ z) :=
      (hSmoothLift.comp (φ z) hBack).congr_of_eventuallyEq hGerm
    have hPullGerm : (uLoc ∘ e) =ᶠ[𝓝 z.val] f := by
      filter_upwards [hL.mem_nhds hzL] with x hx
      let w : D := ⟨x,hLD hx⟩
      change uLoc (e x) = f x
      rw [he w hx]
      exact hValue w (hLB hx)
    refine ⟨hSmoothAt,?_,hSurj⟩
    intro v
    have hUdet : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) uLoc (e z.val) := by
      rw [hPoint]
      exact hSmoothAt.mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply z.val hUdet (hForward.mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
    rw [mfderiv_eq_fderiv, hPullGerm.fderiv_eq, (hf z hz).2.fderiv,
      hTangent v, hPoint] at hc
    exact hc.symm
  refine ⟨uLoc,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨(hLocal z hz).1,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (hLocal z hz).2.2 v
  exact ((hLocal z hz).2.1 w).trans (pulledCoefficient_apply ν C α z w)

private theorem axis_window :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : Coefficient G) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ := ASDAdjoint.coverPoint ν C
    let a := pulledCoefficient ν C α
    let o := C.chart.symm (Completion.surfaceMap disk s)
    ∀ W : Set (Model 4), IsOpen W → o ∈ W → W ⊆ U →
      (∀ z : D, z.val ∈ W → exactNear α (φ z)) →
      ∀ M : ℝ, 0 ≤ M → (∀ z : D, z.val ∈ W → ‖a z.val‖ ≤ M) →
      ∃ (O : Set (Completion.Ambient disk)) (f : P → ℂ),
        IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
        ∀ q : P, q.val ∈ O →
          ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f q ∧ mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q = α q := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν α s C U D φ a o W hW hwo hWU hl M hm hb
  have hCenter :=
    @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
      K disk ν omega S s
  have hAxis : ASDGeometry.normalProjection o = 0 := hCenter.2.1
  have hImage : ASDGeometry.uniformizingMap G ν C o = Completion.surfaceMap disk s :=
    hCenter.2.2.1
  obtain ⟨R,r₀,hr₀,hR,hfix,hRadius⟩ :=
    OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive.the_same_original_axis_ball_scalar_one_forms_have_their_actual_local_primitive.{u}
      S hν s o (hWU hwo) hAxis
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.isOpen_iff.mp hW o hwo
  let r := min r₁ r₀
  have hr : 0 < r := lt_min hr₁ hr₀
  let B := Metric.ball o r
  have hBW : B ⊆ W := (Metric.ball_subset_ball (min_le_left r₁ r₀)).trans h₁
  have hBU : B ⊆ U := hBW.trans hWU
  obtain ⟨_,_,_,hOrbit,_⟩ := hRadius r hr (min_le_right r₁ r₀)
  obtain ⟨f,hf,hdeck⟩ :=
    the_same_punctured_ball_has_a_deck_invariant_primitive (S.atlas.charts s)
      hν α o hAxis r hr hBU R hR hfix W hW hBW hl M hm hb
  have hsame (z w : D) (hz : z.val ∈ B) (hw : w.val ∈ B) (he : φ z = φ w) :
      f z.val = f w.val := by
    obtain ⟨k,hk⟩ := hOrbit z w hz hw he
    have hinv := hdeck k z hz
    rw [hk] at hinv
    exact hinv.symm
  obtain ⟨u,hu⟩ := physical_potential_from_the_same_punctured_reads ν hν C α B
    Metric.isOpen_ball f hf hsame
  refine ⟨ASDGeometry.uniformizingMap G ν C '' B,u,
    open_image_of_chart_window G ν hν C B Metric.isOpen_ball hBU,
    ⟨o,Metric.mem_ball_self hr,hImage⟩,?_⟩
  intro q hq
  obtain ⟨z,hz,he⟩ := lift_of_point_in_window G ν C B hBU q hq
  exact hu q ⟨z,hz,he⟩

theorem axis_potential_from_the_two_orbifold_rows :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ a b : ASDAdjoint.CovariantTensor E 1,
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 b →
    ∀ (α : Coefficient G) (O : Set (Completion.Ambient disk))
      (s : Completion.Surface disk) (D : ℝ), 0 ≤ D → IsOpen O →
      Completion.surfaceMap disk s ∈ O →
      (∀ q : P, q.val ∈ O → exactNear α q ∧
        ∀ v : Direction G q, ‖α q v‖ ≤ D * ‖(a q - b q) (fun _ => v)‖) →
      ∃ (V : Set (Completion.Ambient disk)) (f : P → ℂ),
        IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧ V ⊆ O ∧
        ∀ q : P, q.val ∈ V →
          ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f q ∧ mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q = α q := by
  intro K disk ν omega S G P E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν a b hoa hob α O s D hd hO hs hα
  let T := S.atlas.charts s
  let C := T.chart
  let U := ASDGeometry.uniformizingSource G ν C
  let Y := ASDAdjoint.OffAxisSource (G := G) ν C
  let φ := ASDAdjoint.coverPoint ν C
  let Φ := ASDGeometry.uniformizingMap G ν C
  let j := ASDAdjoint.coverTangent ν C
  let o := C.chart.symm (Completion.surfaceMap disk s)
  have hCenter :=
    @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
      K disk ν omega S s
  have ho : o ∈ U := hCenter.1
  have hΦo : Φ o = Completion.surfaceMap disk s := hCenter.2.2.1
  obtain ⟨fa,ha,hra,_⟩ := hoa s
  obtain ⟨fb,hb,hrb,_⟩ := hob s
  let N := fun y : Model 4 => ‖fa y‖ + ‖fb y‖
  let M := N o + 1
  have hM : 0 ≤ M := by unfold M N; positivity
  have hN : ContinuousOn N U := by
    have hfa : ContinuousOn fa U := ha.continuousOn
    have hfb : ContinuousOn fb U := hb.continuousOn
    have hn := continuous_norm (E := ContinuousMultilinearMap ℝ
      (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel)
    have hna : ContinuousOn (fun y => ‖fa y‖) U := hn.comp_continuousOn hfa
    have hnb : ContinuousOn (fun y => ‖fb y‖) U := hn.comp_continuousOn hfb
    exact hna.add hnb
  have hΦ : ContinuousOn Φ U :=
    C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hy => hy)
  have hu : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  let W := (U ∩ Φ ⁻¹' O) ∩ (U ∩ N ⁻¹' Set.Iio M)
  have hw : IsOpen W := (hΦ.isOpen_inter_preimage hu hO).inter
    (hN.isOpen_inter_preimage hu isOpen_Iio)
  have hwo : o ∈ W :=
    ⟨⟨ho,show Φ o ∈ O from hΦo.symm ▸ hs⟩,ho,show N o < N o + 1 by linarith⟩
  have hbound (z : Y) (hz : z.val ∈ W) : ‖pulledCoefficient ν C α z.val‖ ≤ D * M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hd hM)
    intro w
    have hq : (φ z).val ∈ O := hz.1.2
    have hrow (t : ASDAdjoint.CovariantTensor E 1)
        (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel)
        (hr : ∀ (p : Y) (v : Fin 1 → Model 4), f p.val v =
          T.fiberIsometry p (t (φ p) (fun i => j p (v i)))) :
        ‖t (φ z) (fun _ => j z w)‖ ≤ ‖f z.val‖ * ‖w‖ := by
      let v := fun _ : Fin 1 => w
      have h := (f z.val).le_opNorm v
      rw [hr,LinearIsometryEquiv.norm_map] at h
      simpa [v] using h
    rw [pulledCoefficient_apply]
    refine ((hα (φ z) hq).2 (j z w)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd
    have hNm : N z.val ≤ M := (show N z.val < M from hz.2.2).le
    calc
      _ ≤ ‖a (φ z) (fun _ => j z w)‖ + ‖b (φ z) (fun _ => j z w)‖ :=
        norm_sub_le _ _
      _ ≤ ‖fa z.val‖ * ‖w‖ + ‖fb z.val‖ * ‖w‖ :=
        add_le_add (hrow a fa hra) (hrow b fb hrb)
      _ = N z.val * ‖w‖ := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hNm (norm_nonneg _)
  obtain ⟨V,f,hV,hVs,hf⟩ :=
    axis_window S hν α s W hw hwo (fun _ hx => hx.1.1)
      (fun z hz => (hα (φ z) hz.1.2).1) (D*M) (mul_nonneg hd hM) hbound
  exact ⟨V ∩ O,f,hV.inter hO,⟨hVs,hs⟩,Set.inter_subset_right,fun q hq => hf q hq.1⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ a b : ASDAdjoint.CovariantTensor E 1,
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 b →
    ∀ (α : Coefficient G) (O : Set (Completion.Ambient disk))
      (s : Completion.Surface disk) (D : ℝ), 0 ≤ D → IsOpen O →
      Completion.surfaceMap disk s ∈ O →
      (∀ q : P, q.val ∈ O → exactNear α q ∧
        ∀ v : Direction G q, ‖α q v‖ ≤ D * ‖(a q - b q) (fun _ => v)‖) →
      ∃ (V : Set (Completion.Ambient disk)) (f : P → ℂ),
        IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧ V ⊆ O ∧
        ∀ q : P, q.val ∈ V →
          ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f q ∧ mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q = α q := axis_potential_from_the_two_orbifold_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoOrbifoldRowsSupplyTheActualAxisPotential
