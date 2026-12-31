import KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndChartValuesDescendToTheSameGlobalSection
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalPoincare

noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.FlatCorrespondence
open scoped _root_.Topology Manifold ContDiff Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive
universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2310 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := Model 4;
  ∀ (hν : 0 < ν) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ : D → P := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let deck := ASDAdjoint.deckCoordinates ν;
    ∀ (x₀ : E), x₀ ∈ U → ASDGeometry.normalProjection x₀ = 0 →
      ∃ (R : ℤ → E ≃ₗᵢ[ℝ] E) (r₀ : ℝ), 0 < r₀ ∧
        (∀ (k : ℤ) (x : E), R k x = deck k x) ∧
        (∀ k : ℤ, R k x₀ = x₀) ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ →
          let B := Metric.ball x₀ r;
          let Boff : Set D := {z | z.val ∈ B};
          let V : Set P := φ '' Boff;
          Metric.closedBall x₀ r ⊆ U ∧ IsOpen V ∧
          (∀ (k : ℤ) (x : E), R k x ∈ B ↔ x ∈ B) ∧
          (∀ z w : D, z ∈ Boff → w ∈ Boff → φ z = φ w →
            ∃ k : ℤ, R k z.val = w.val) ∧
          ∀ (a : E → E →L[ℝ] ℝ),
            ContDiffOn ℝ ∞ a B →
            (∀ x ∈ B, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) →
            (∀ (k : ℤ) (x : E), x ∈ B → ∀ v : E, a (R k x) (R k v) = a x v) →
            let f := segmentPrimitive a x₀;
            f x₀ = 0 ∧ ContDiffOn ℝ ∞ f B ∧
            (∀ x ∈ B, HasFDerivAt f (a x) x) ∧
            (∀ (k : ℤ) (x : E), x ∈ B → f (R k x) = f x) ∧
            (∀ (g : E → ℝ), g x₀ = 0 →
              (∀ x ∈ B, HasFDerivAt g (a x) x) → EqOn g f B) ∧
            ∃ uLoc : P → ℝ,
              ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ uLoc V ∧
              (∀ z : D, z ∈ Boff → uLoc (φ z) = f z.val) ∧
              (∀ z : D, z ∈ Boff → ∀ v : E,
                mfderiv (𝓡 4) 𝓘(ℝ,ℝ) uLoc (φ z) (j z v) = a z.val v) ∧
              (∀ (aOrig : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
                (∀ z : D, z ∈ Boff → ∀ v : E, a z.val v = aOrig (φ z) (j z v)) →
                ∀ q ∈ V, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) uLoc q = aOrig q) ∧
              (∀ u' : P → ℝ, (∀ z : D, z ∈ Boff → u' (φ z) = f z.val) → EqOn u' uLoc V)

set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open private actual_fiber_is_one_deck_orbit from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndChartValuesDescendToTheSameGlobalSection

private theorem literal_deck_fixes_axis_coord (ν : ℕ) (k : ℤ) (x : Model 4)
    (hx : ASDGeometry.normalProjection x = 0) : ASDAdjoint.deckCoordinates ν k x = x := by
  have hSplit :
      ASDGeometry.tangentialProjection x + ASDGeometry.normalInclusion (ASDGeometry.normalProjection x) = x := by
    ext i
    fin_cases i <;> simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
      ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [ASDAdjoint.deckCoordinates, hx, map_zero, map_zero, add_zero]
  simpa only [hx, map_zero, add_zero] using hSplit

private theorem actual_axis_normalized_primitive_unique
    {B : Set (Model 4)} (hB : IsOpen B) (hConvex : Convex ℝ B)
    {x₀ : Model 4} (hx₀ : x₀ ∈ B)
    {a : Model 4 → Model 4 →L[ℝ] ℝ} {f g : Model 4 → ℝ}
    (hf₀ : f x₀ = 0) (hg₀ : g x₀ = 0)
    (hf : ∀ y ∈ B, HasFDerivAt f (a y) y)
    (hg : ∀ y ∈ B, HasFDerivAt g (a y) y) : EqOn g f B := by
  have hd (y : Model 4) (hy : y ∈ B) :
      HasFDerivAt (fun t => g t - f t) (0 : Model 4 →L[ℝ] ℝ) y := by
    simpa only [sub_self, Pi.sub_apply] using! (hg y hy).sub (hf y hy)
  intro x hx
  have hEq := hB.is_const_of_fderiv_eq_zero hConvex.isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).fderiv) hx hx₀
  exact sub_eq_zero.mp (by simpa only [hg₀, hf₀, sub_zero] using hEq)

private theorem actual_axis_ball_branch
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G)
    (B : Set (Model 4)) (hB : IsOpen B) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ := ASDAdjoint.coverPoint ν C
    let j := ASDAdjoint.coverTangent ν C
    ∀ z : D, z.val ∈ B →
      ∃ (e : OpenPartialHomeomorph (Model 4) P) (L : Set (Model 4)),
        IsOpen L ∧ z.val ∈ L ∧ L ⊆ D ∧ L ⊆ B ∧ L ⊆ e.source ∧
        (∀ w : D, w.val ∈ L → e w.val = φ w) ∧
        ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e z.val ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e.symm (φ z) ∧
        (∀ v : Model 4, mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) = j z v) ∧
        Function.Surjective (j z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P D φ j z hz
  obtain ⟨e, hzSource, hPoint, hForward, hBack⟩ :=
    original_complement_uniformizing_map_smooth_local_inverse G hν C z
  let L := e.source ∩ (D ∩ B)
  have hL : IsOpen L := e.open_source.inter ((original_off_axis_source_isOpen G ν C).inter hB)
  have hzL : z.val ∈ L := ⟨hzSource, z.property, hz⟩
  have hAmbient : (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G ν C := by
    filter_upwards [hL.mem_nhds hzL] with x hx
    exact congrArg Subtype.val (hPoint ⟨x,hx.2.1⟩ hx.1)
  have hDer := original_complement_cover_mfderiv_eq_native_coverTangent G ν C z e hForward hAmbient
  refine ⟨e, L, hL, hzL, fun _ h => h.2.1, fun _ h => h.2.2, fun _ h => h.1,
    fun w h => hPoint w h.1, hForward, hBack, hDer, ?_⟩
  have hInv := original_smooth_local_coordinate_mfderiv_invertible e z.val hzSource hForward
    (show ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e.symm (e z.val) by rwa [hPoint z hzSource])
  obtain ⟨d, hd⟩ := hInv
  intro w
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val) (d.symm w)
  refine ⟨v, (hDer v).symm.trans ?_⟩
  change (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e z.val)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val) (d.symm w))) = w
  rw [ContinuousLinearEquiv.symm_apply_apply, ← hd]
  exact d.apply_symm_apply w

/-- The actual segment primitive of the same closed axis-chart one-form
descends to its original physical open image with the literal native derivative. -/
theorem the_same_original_axis_ball_scalar_one_forms_have_their_actual_local_primitive :
    ExpectedWholeB2310.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E hν s C U D φ j deck x₀ hx₀ hxAxis
  have hActualDeck :=
    KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  obtain ⟨Δ, _, _, hInteger, _, _⟩ := hActualDeck.2.2.2
  have hExists (k : ℤ) : ∃ O : E ≃ₗᵢ[ℝ] E, ∀ x : E, O x = deck k x := by
    obtain ⟨γ, hγ, _⟩ := hInteger k
    exact ⟨γ.val.1, hγ⟩
  choose R hR using hExists
  have hFixed (k : ℤ) : R k x₀ = x₀ :=
    (hR k x₀).trans (literal_deck_fixes_axis_coord ν k x₀ hxAxis)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp
    (ASDGeometry.uniformizingSource_isOpen G ν C) x₀ hx₀
  let r₀ : ℝ := ε / 2
  refine ⟨R, r₀, half_pos hε, hR, hFixed, ?_⟩
  intro r hr hrr B Boff V
  have hClosed : Metric.closedBall x₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (hrr.trans_lt (half_lt_self hε))).trans hεU
  have hB : IsOpen B := Metric.isOpen_ball
  have hxB : x₀ ∈ B := Metric.mem_ball_self hr
  have hBall (k : ℤ) (x : E) : R k x ∈ B ↔ x ∈ B := by
    change dist (R k x) x₀ < r ↔ dist x x₀ < r
    have hDist : dist (R k x) x₀ = dist x x₀ := by
      simpa only [hFixed k] using (R k).isometry.dist_eq x x₀
    rw [hDist]
  have hOrbit (z w : D) (_hz : z ∈ Boff) (_hw : w ∈ Boff) (h : φ z = φ w) :
      ∃ k : ℤ, R k z.val = w.val := by
    obtain ⟨k,hk⟩ := actual_fiber_is_one_deck_orbit hν C z w h.symm
    exact ⟨k,(hR k z.val).trans hk.symm⟩
  have hImage (e : OpenPartialHomeomorph E P) (L : Set E)
      (hLD : L ⊆ D) (hLB : L ⊆ B) (he : ∀ w : D, w.val ∈ L → e w.val = φ w) :
      e '' L ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    let w : D := ⟨x,hLD hx⟩
    exact ⟨w,hLB hx,(he w hx).symm⟩
  have hOpenV : IsOpen V := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨e,L,hL,hzL,hLD,hLB,hLE,he,_,_,_,_⟩ :=
      actual_axis_ball_branch G (Nat.ne_of_gt hν) C B hB z hz
    have hOpen : IsOpen (e '' L) := e.isOpen_image_of_subset_source hL hLE
    have hMem : φ z ∈ e '' L := ⟨z.val,hzL,he z hzL⟩
    exact mem_of_superset (hOpen.mem_nhds hMem) (hImage e L hLD hLB he))
  refine ⟨hClosed,hOpenV,hBall,hOrbit,?_⟩
  intro a ha hClosedForm hEquiv f
  have hf₀ : f x₀ = 0 := by
    simp [f]
  have hConvex : Convex ℝ B := convex_ball x₀ r
  have hSmooth : ContDiffOn ℝ ∞ f B :=
    segmentPrimitive_contDiffOn hConvex hB a ha hClosedForm hxB
  have hDer (x : E) (hx : x ∈ B) : HasFDerivAt f (a x) x :=
    segmentPrimitive_hasFDerivAt hConvex hB a (ha.differentiableOn (by simp)) hClosedForm hxB hx
  have hUnique (g : E → ℝ) (hg₀ : g x₀ = 0) (hg : ∀ x ∈ B, HasFDerivAt g (a x) x) :
      EqOn g f B :=
    actual_axis_normalized_primitive_unique hB hConvex hxB hf₀ hg₀ hDer hg
  have hInvariant (k : ℤ) (x : E) (hx : x ∈ B) : f (R k x) = f x := by
    have hBase : (f ∘ R k) x₀ = 0 := by simp only [Function.comp_apply,hFixed,hf₀]
    refine hUnique (f ∘ R k) hBase ?_ hx
    intro y hy
    let L := (R k).toContinuousLinearEquiv.toContinuousLinearMap
    have hCoeff : (a (R k y)).comp L = a y := by
      ext v
      exact hEquiv k y hy v
    have hc := (hDer (R k y) ((hBall k y).mpr hy)).comp y L.hasFDerivAt
    change HasFDerivAt (f ∘ L) (a y) y
    rwa [hCoeff] at hc
  let uLoc (q : P) : ℝ := if hq : q ∈ V then f (Classical.choose hq).val else 0
  have hValue (z : D) (hz : z ∈ Boff) : uLoc (φ z) = f z.val := by
    have hq : φ z ∈ V := ⟨z,hz,rfl⟩
    let w : D := Classical.choose hq
    have hw := Classical.choose_spec hq
    obtain ⟨k,hk⟩ := hOrbit z w hz hw.1 hw.2.symm
    change (if h : φ z ∈ V then f (Classical.choose h).val else 0) = _
    rw [dite_eq_left hq]
    change f w.val = _
    rw [← hk]
    exact hInvariant k z.val hz
  have hLocal (z : D) (hz : z ∈ Boff) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ uLoc (φ z) ∧
      (∀ v : E, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) uLoc (φ z) (j z v) = a z.val v) ∧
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
    have hSmoothLift : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f (e.symm (φ z)) := by
      rw [hInverse]
      exact ((hSmooth z.val hz).contDiffAt (hB.mem_nhds hz)).contMDiffAt
    have hSmoothAt : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ uLoc (φ z) :=
      (hSmoothLift.comp (φ z) hBack).congr_of_eventuallyEq hGerm
    have hPullGerm : (uLoc ∘ e) =ᶠ[𝓝 z.val] f := by
      filter_upwards [hL.mem_nhds hzL] with x hx
      let w : D := ⟨x,hLD hx⟩
      change uLoc (e x) = f x
      rw [he w hx]
      exact hValue w (hLB hx)
    refine ⟨hSmoothAt,?_,hSurj⟩
    intro v
    have hUdet : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) uLoc (e z.val) := by
      rw [hPoint]
      exact hSmoothAt.mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply z.val hUdet (hForward.mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
    rw [mfderiv_eq_fderiv, hPullGerm.fderiv_eq, (hDer z.val hz).fderiv,
      hTangent v, hPoint] at hc
    exact hc.symm
  refine ⟨hf₀,hSmooth,hDer,hInvariant,hUnique, uLoc, ?_, hValue, ?_, ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hLocal z hz).1.contMDiffWithinAt
  · exact fun z hz => (hLocal z hz).2.1
  · rintro aOrig hOrig _ ⟨z,hz,rfl⟩
    ext v
    obtain ⟨w,rfl⟩ := (hLocal z hz).2.2 v
    exact ((hLocal z hz).2.1 w).trans (hOrig z hz w)
  · rintro u' hu _ ⟨z,hz,rfl⟩
    exact (hu z hz).trans (hValue z hz).symm

end KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive
