import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalPrimitivesNeedOnlyTheLocalAxisCharts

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
open OriginalPhysicalPrimitivesNeedOnlyTheLocalAxisCharts

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualComplementUsesTheUnbranchedAxisChartBasis

universe u v

private theorem normal_zero_iff (z : Model 4) :
    ASDGeometry.normalProjection z = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  have hc : ASDGeometry.normalProjection z = WithLp.toLp 2 ![z 2, z 3] := by
    ext i
    fin_cases i <;> simp [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left]
  rw [hc]
  constructor
  · intro h
    have h₀ := congrFun (congrArg WithLp.ofLp h) (0 : Fin 2)
    have h₁ := congrFun (congrArg WithLp.ofLp h) (1 : Fin 2)
    exact ⟨by simpa using h₀, by simpa using h₁⟩
  · rintro ⟨h₂, h₃⟩
    ext i
    fin_cases i <;> simp [h₂, h₃]

private theorem actual_axis_basis
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let A : Set (Completion.Ambient disk) := G.complementOpen
    ∀ x ∉ A, ∀ U : Set (Completion.Ambient disk), IsOpen U → x ∈ U →
      ∃ (W : Set (Completion.Ambient disk)) (c : Model 4) (r : ℝ)
        (φ : Model 4 → Completion.Ambient disk),
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
        (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
         ContinuousOn φ B ∧ φ '' B = W ∩ A) := by
  intro G A x hx U hU hxU
  change ¬ x ∉ Set.range (Completion.surfaceMap disk) at hx
  obtain ⟨s, hs⟩ := not_not.mp hx
  let D := (S.atlas.charts s).chart
  let C := D.chart
  have ht : x ∈ C.target := hs ▸ S.atlas.covers_surface s
  let c := C.symm x
  have hc : c ∈ C.source := C.map_target ht
  have he : C c = x := C.right_inv ht
  have hsurf (z : Model 4) (hz : z ∈ C.source) :
      C z ∈ Set.range (Completion.surfaceMap disk) ↔ ASDGeometry.normalProjection z = 0 :=
    (D.surface_iff z hz).trans (normal_zero_iff z).symm
  have haxis : ASDGeometry.normalProjection c = 0 :=
    (hsurf c hc).mp ⟨s, hs.trans he.symm⟩
  have hm : c ∈ C.source ∩ C ⁻¹' U := ⟨hc, show C c ∈ U from he.symm ▸ hxU⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (C.isOpen_inter_preimage hU) c hm
  have hsrc : Metric.ball c r ⊆ C.source := fun _ hz => (hb hz).1
  refine ⟨C '' Metric.ball c r, c, r, C, C.isOpen_image_of_subset_source
    Metric.isOpen_ball hsrc, ⟨c, Metric.mem_ball_self hr, he⟩, ?_, haxis, hr, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hb hz).2
  · refine ⟨C.continuousOn.mono (fun _ hz => hsrc hz.1), ?_⟩
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h => hn ((hsurf z (hsrc hz)).mp h)⟩
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, ⟨hz, fun h => hy ((hsurf z (hsrc hz)).mpr h)⟩, rfl⟩

theorem the_actual_complement_uses_the_unbranched_axis_chart_basis :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    ∀ {ι : Type v} (O : ι → Set (Completion.Ambient disk)) (p : ι → P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : P → ℝ, ∀ i (x : P), x.val ∈ O i →
      ∃ b : ℝ, ∀ᶠ y in 𝓝 x, F y = p i y + b := by
  intro K disk ν omega S G P ι O p ho hc hdiff
  obtain ⟨F, hF⟩ := physical_primitives_need_only_the_local_axis_charts.{v}
    disk (ι := ι) G.complementOpen G.complementOpen.isOpen
    (actual_axis_basis S) O p ho hc hdiff
  refine ⟨F, ?_⟩
  intro i x hx
  refine ⟨F x - p i x, ?_⟩
  filter_upwards [hF i x hx] with y hy
  calc
    F y = (p i y - p i x) + F x := sub_eq_iff_eq_add.mp hy
    _ = p i y + (F x - p i x) := by abel

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    ∀ {ι : Type v} (O : ι → Set (Completion.Ambient disk)) (p : ι → P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : P → ℝ, ∀ i (x : P), x.val ∈ O i →
      ∃ b : ℝ, ∀ᶠ y in 𝓝 x, F y = p i y + b := the_actual_complement_uses_the_unbranched_axis_chart_basis.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualComplementUsesTheUnbranchedAxisChartBasis
