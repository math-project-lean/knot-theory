import KnotHolonomy.ProofExecution20261113.OriginalTheSameAxisBallProvidesAPhysicalPrimitiveAtTheAmbientCenter
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalPrimitivesCanBeChosenOneAmbientCenterAtATime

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualInteriorAndAxisPrimitivesGiveOnePhysicalDifferential

universe u

theorem the_actual_interior_and_axis_primitives_give_one_physical_differential :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let D := ASDAdjoint.OffAxisSource (G := G) ν C
      let φ : D → P := ASDAdjoint.coverPoint ν C
      let j := ASDAdjoint.coverTangent ν C
      let deck := ASDAdjoint.deckCoordinates ν
      let E := Model 4
      let x₀ := C.chart.symm (Completion.surfaceMap disk s)
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball x₀ r₁
      ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v) ∧
        (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν α hInterior hAxis
  refine OriginalPhysicalPrimitivesCanBeChosenOneAmbientCenterAtATime.physical_primitives_can_be_chosen_one_ambient_center_at_a_time.{u}
    S α ?_
  intro y
  by_cases hy : y ∈ Set.range (Completion.surfaceMap disk)
  · obtain ⟨s, rfl⟩ := hy
    obtain ⟨r₁, hr₁, a, ha, hClosed, hDeck, hRead⟩ := hAxis s
    exact OriginalTheSameAxisBallProvidesAPhysicalPrimitiveAtTheAmbientCenter.the_same_axis_ball_provides_a_physical_primitive_at_the_ambient_center.{u}
      S hν α s r₁ hr₁ a ha hClosed hDeck hRead
  · let q : P := ⟨y, hy⟩
    obtain ⟨V, uLoc, hV, hq, hLoc⟩ := hInterior q
    refine ⟨(Subtype.val : P → Completion.Ambient disk) '' V, uLoc,
      G.complementOpen.isOpen.isOpenMap_subtype_val V hV, ⟨q, hq, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨z, hz, heq⟩ := hx
    have hxV : x ∈ V := (Subtype.ext heq : z = x) ▸ hz
    exact hLoc x hxV

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let D := ASDAdjoint.OffAxisSource (G := G) ν C
      let φ : D → P := ASDAdjoint.coverPoint ν C
      let j := ASDAdjoint.coverTangent ν C
      let deck := ASDAdjoint.deckCoordinates ν
      let E := Model 4
      let x₀ := C.chart.symm (Completion.surfaceMap disk s)
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball x₀ r₁
      ∃ a : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ a W ∧
        (∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        (∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v) ∧
        (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v))) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := the_actual_interior_and_axis_primitives_give_one_physical_differential.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualInteriorAndAxisPrimitivesGiveOnePhysicalDifferential
