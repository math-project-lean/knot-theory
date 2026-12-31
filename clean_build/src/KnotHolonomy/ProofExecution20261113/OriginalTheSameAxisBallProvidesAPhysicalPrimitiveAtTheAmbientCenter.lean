import KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameAxisBallProvidesAPhysicalPrimitiveAtTheAmbientCenter

universe u

private theorem open_image_of_chart_window
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G)
    (B : Set (Model 4)) (hB : IsOpen B)
    (hBU : B ⊆ ASDGeometry.uniformizingSource G ν C) :
    IsOpen (ASDGeometry.uniformizingMap G ν C '' B) := by
  let normal := ASDGeometry.normalUniformizingCoordinates ν
  obtain ⟨_, _, hOpen, _, _⟩ :=
    OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
      ν hν
  have hSource : normal '' B ⊆ C.chart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hBU hz
  have h := C.chart.isOpen_image_of_subset_source (hOpen B hB) hSource
  change IsOpen ((fun z : Model 4 => C.chart (normal z)) '' B)
  rw [← Set.image_image]
  exact h

private theorem lift_of_point_in_window
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (B : Set (Model 4)) (hBU : B ⊆ ASDGeometry.uniformizingSource G ν C)
    (q : ASDGeometry.Complement G)
    (hq : q.val ∈ ASDGeometry.uniformizingMap G ν C '' B) :
    ∃ z : ASDAdjoint.OffAxisSource (G := G) ν C,
      z.val ∈ B ∧ ASDAdjoint.coverPoint ν C z = q := by
  obtain ⟨x, hx, heq⟩ := hq
  have hOff : x ∈ ASDAdjoint.OffAxisSource (G := G) ν C := by
    refine ⟨hBU hx, ?_⟩
    rw [heq]
    exact q.property
  exact ⟨⟨x, hOff⟩, hx, Subtype.ext heq⟩

theorem the_same_axis_ball_provides_a_physical_primitive_at_the_ambient_center :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart
    let _U := ASDGeometry.uniformizingSource G ν C
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ : D → P := ASDAdjoint.coverPoint ν C
    let j := ASDAdjoint.coverTangent ν C
    let deck := ASDAdjoint.deckCoordinates ν
    let E := Model 4
    let x₀ := C.chart.symm (Completion.surfaceMap disk s)
    ∀ r₁ : ℝ, 0 < r₁ →
    let W := Metric.ball x₀ r₁
    ∀ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W →
    (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) →
    (∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v) →
    (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v)) →
    ∃ (O : Set (Completion.Ambient disk)) (u : P → ℝ),
      IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
      ∀ q : P, q.val ∈ O →
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u q ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u q = α q := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν α s C U D φ j deck E x₀ r₁ hr₁ W a ha hClosed hDeck hRead
  have hCenter :=
    @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
      K disk ν omega S s
  have hx : x₀ ∈ U := hCenter.1
  have hAxis : ASDGeometry.normalProjection x₀ = 0 := hCenter.2.1
  have hImage : ASDGeometry.uniformizingMap G ν C x₀ = Completion.surfaceMap disk s :=
    hCenter.2.2.1
  obtain ⟨R, r₀, hr₀, hR, _, hRadius⟩ :=
    OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive.the_same_original_axis_ball_scalar_one_forms_have_their_actual_local_primitive.{u}
      S hν s x₀ hx hAxis
  let r := min r₁ r₀
  have hr : 0 < r := lt_min hr₁ hr₀
  let B := Metric.ball x₀ r
  let Boff : Set D := {z | z.val ∈ B}
  let V : Set P := φ '' Boff
  have hBW : B ⊆ W := Metric.ball_subset_ball (min_le_left r₁ r₀)
  obtain ⟨hBall, hOpenV, _, _, hPrimitive⟩ :=
    hRadius r hr (min_le_right r₁ r₀)
  have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hBall
  have hEquiv (k : ℤ) (x : E) (hxB : x ∈ B) (v : E) :
      a (R k x) (R k v) = a x v := by
    rw [hR k x, hR k v]
    exact hDeck k x (hBW hxB) v
  obtain ⟨_, _, _, _, _, uLoc, hSmooth, _, _, hDifferential, _⟩ :=
    hPrimitive a (ha.mono hBW) (fun x hxB => hClosed x (hBW hxB)) hEquiv
  have hOriginal (z : D) (hz : z ∈ Boff) (v : E) :
      a z.val v = α (φ z) (j z v) :=
    hRead z (hBW hz) v
  have hDiff := hDifferential α hOriginal
  refine ⟨ASDGeometry.uniformizingMap G ν C '' B, uLoc,
    open_image_of_chart_window G ν hν C B Metric.isOpen_ball hBU,
    ⟨x₀, Metric.mem_ball_self hr, hImage⟩, ?_⟩
  intro q hq
  obtain ⟨z, hz, heq⟩ := lift_of_point_in_window G ν C B hBU q hq
  have hqV : q ∈ V := ⟨z, hz, heq⟩
  exact ⟨(hSmooth q hqV).contMDiffAt (hOpenV.mem_nhds hqV), hDiff q hqV⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart
    let _U := ASDGeometry.uniformizingSource G ν C
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ : D → P := ASDAdjoint.coverPoint ν C
    let j := ASDAdjoint.coverTangent ν C
    let deck := ASDAdjoint.deckCoordinates ν
    let E := Model 4
    let x₀ := C.chart.symm (Completion.surfaceMap disk s)
    ∀ r₁ : ℝ, 0 < r₁ →
    let W := Metric.ball x₀ r₁
    ∀ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W →
    (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) →
    (∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v) →
    (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v)) →
    ∃ (O : Set (Completion.Ambient disk)) (u : P → ℝ),
      IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
      ∀ q : P, q.val ∈ O →
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u q ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u q = α q := the_same_axis_ball_provides_a_physical_primitive_at_the_ambient_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameAxisBallProvidesAPhysicalPrimitiveAtTheAmbientCenter
