import KnotHolonomy.ProofExecution20261113.OriginalStratifiedLiftPairsAdmitCountablyManyActualBufferedChanges
import KnotHolonomy.ProofExecution20261113.OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalStratifiedLiftPairsAdmitCountablyManyActualBufferedChanges
open OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularAndAxisTargetsKeepCountablyManyActualChangesAtAllLifts

universe u v

open private tangential_apply normalInclusion_apply normalProjection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

private theorem fixed_above_axis
    (ν : ℕ) (z : Model 4)
    (h2 : ASDGeometry.normalUniformizingCoordinates ν z 2 = 0)
    (h3 : ASDGeometry.normalUniformizingCoordinates ν z 3 = 0) :
    ASDGeometry.normalUniformizingCoordinates ν z = z := by
  let v := NormalCone.coverMap ν (ASDGeometry.normalProjection z)
  change (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion v) 2 = 0 at h2
  change (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion v) 3 = 0 at h3
  simp only [PiLp.add_apply, (tangential_apply z).2.2.1,
    (normalInclusion_apply v).2.2.1, zero_add] at h2
  simp only [PiLp.add_apply, (tangential_apply z).2.2.2,
    (normalInclusion_apply v).2.2.2, zero_add] at h3
  have hv : v = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · exact h2
    · exact h3
  have hp : ASDGeometry.normalProjection z = 0 := by
    apply norm_eq_zero.mp
    calc
      ‖ASDGeometry.normalProjection z‖ = ‖v‖ :=
        (NormalCone.coverMap_norm ν _).symm
      _ = 0 := norm_eq_zero.mpr hv
  have heq : v = ASDGeometry.normalProjection z := hv.trans hp.symm
  change ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion v = z
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion v) 0 = z 0
    simp only [PiLp.add_apply, (tangential_apply z).1,
      (normalInclusion_apply v).1, add_zero]
  · change (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion v) 1 = z 1
    simp only [PiLp.add_apply, (tangential_apply z).2.1,
      (normalInclusion_apply v).2.1, add_zero]
  · change (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion v) 2 = z 2
    simp only [PiLp.add_apply, (tangential_apply z).2.2.1,
      (normalInclusion_apply v).2.2.1, zero_add]
    rw [heq, (normalProjection_apply z).1]
  · change (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion v) 3 = z 3
    simp only [PiLp.add_apply, (tangential_apply z).2.2.2,
      (normalInclusion_apply v).2.2.2, zero_add]
    rw [heq, (normalProjection_apply z).2]

private theorem injective_above_surface
    {Knot : Representative} {disk : ImmersedDisk Knot}
    (G : Completion.Geometry disk) (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    InjOn (ASDGeometry.uniformizingMap G ν C)
      {z | z ∈ ASDGeometry.uniformizingSource G ν C ∧
        ASDGeometry.uniformizingMap G ν C z ∈ range (Completion.surfaceMap disk)} := by
  let f := ASDGeometry.normalUniformizingCoordinates ν
  have hfix (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G ν C)
      (hs : ASDGeometry.uniformizingMap G ν C z ∈ range (Completion.surfaceMap disk)) :
      f z = z := by
    obtain ⟨h2, h3⟩ := (C.surface_iff (f z) hz).mp hs
    exact fixed_above_axis ν z h2 h3
  intro z hz w hw heq
  have hsame : f z = f w := C.chart.injOn hz.1 hw.1 heq
  exact (hfix z hz.1 hz.2).symm.trans (hsame.trans (hfix w hw.1 hw.2))

private theorem injective_near_off_axis_lift
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (z : Model 4) (hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν
      (S.atlas.charts s).chart) :
    ∃ U : Set (Model 4), IsOpen U ∧ z ∈ U ∧
      InjOn (ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart) U := by
  let G := S.completion
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let C := (S.atlas.charts s).chart
  let D := ASDAdjoint.OffAxisSource (G := G) ν C
  let p := ASDAdjoint.coverPoint ν C
  let z₀ : ↥D := ⟨z, hz⟩
  let a := p z₀
  let χ := extChartAt (𝓡 4) a
  have ha : a ∈ χ.source := mem_extChartAt_source (I := 𝓡 4) a
  obtain ⟨F, hzF, hD, _, _, _, hread⟩ :=
    (the_same_fixed_ordinary_target_admits_both_the_original_ordinary_and_the_off_axis_physical_changes
      S a univ isOpen_univ).2 s univ z₀ isOpen_univ (mem_univ _) ha (mem_univ _)
  refine ⟨F.source, F.open_source, hzF, ?_⟩
  intro x hx y hy heq
  let x₀ : ↥D := ⟨x, (hD hx).1⟩
  let y₀ : ↥D := ⟨y, (hD hy).1⟩
  have hxy : p x₀ = p y₀ := Subtype.ext heq
  apply F.injOn hx hy
  calc
    F x = χ (p x₀) := (hread x₀ hx).2.1
    _ = χ (p y₀) := congrArg χ hxy
    _ = F y := (hread y₀ hy).2.1.symm

theorem every_actual_regular_or_axis_target_keeps_the_full_countable_family_of_matching_lifts :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    ∀ {A : Type v} (j : I) (β : E4 ≃ₜ E4)
      (p : E4 → Completion.Ambient disk) (F : A → OpenPartialHomeomorph E4 E4) (good : A → Prop),
    let B : Set E4 := Metric.ball 0 (1 / 8 : ℝ)
    let q := proj j ∘ β
    β '' B ⊆ valid j →
    (∀ x ∈ B, ∀ y ∈ B, p x = q y →
      ∃ a : A, good a ∧ x ∈ (F a).source ∧ F a x = y ∧
        ∀ z ∈ (F a).source, p z = q (F a z)) →
    let O := fun i : A × E4 × ℝ => Metric.ball i.2.1 (2 * i.2.2)
    let K := fun i : A × E4 × ℝ => Metric.closedBall i.2.1 i.2.2
    ∃ D : Set (A × E4 × ℝ), D.Countable ∧
      (∀ i ∈ D, good i.1 ∧ 0 < i.2.2 ∧ IsOpen (O i) ∧ IsCompact (K i) ∧ K i ⊆ O i ∧
        closure (O i) ⊆ B ∩ (F i.1).source ∧ F i.1 '' closure (O i) ⊆ B ∧
        ∀ z ∈ (F i.1).source, p z = q (F i.1 z)) ∧
      (∀ x ∈ B, ∀ y ∈ B, p x = q y →
        ∃ i ∈ D, x ∈ interior (K i) ∧ F i.1 x = y) ∧
      ∀ Z : Set E4, IsCompact Z → Z ⊆ B → (∀ x ∈ Z, ∃ y ∈ B, p x = q y) →
        ∃ J : Finset (A × E4 × ℝ), (↑J : Set (A × E4 × ℝ)) ⊆ D ∧
          ∀ x ∈ Z, ∃ i ∈ J, x ∈ interior (K i) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C valid proj A j β p F good B q hvalid hchange
  let axis := fun x : Completion.Ambient disk => x ∈ range (Completion.surfaceMap disk)
  have hlocal (i : I) (z : Model 4) (hz : z ∈ valid i) :
      ∃ U : Set (Model 4), IsOpen U ∧ z ∈ U ∧
        InjOn (proj i) {w | w ∈ U ∩ valid i ∧ (axis (proj i w) ↔ axis (proj i z))} := by
    cases i with
    | inl a =>
      let χ := extChartAt (𝓡 4) a
      refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
      intro x hx y hy heq
      have hxχ : x ∈ χ.target := hx.1.2
      have hyχ : y ∈ χ.target := hy.1.2
      have hinv : χ.symm x = χ.symm y := Subtype.ext heq
      exact (χ.right_inv hxχ).symm.trans ((congrArg χ hinv).trans (χ.right_inv hyχ))
    | inr s =>
      by_cases haxis : axis (proj (Sum.inr s) z)
      · refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
        intro x hx y hy heq
        have hxaxis := hx.2.mpr haxis
        have hyaxis := hy.2.mpr haxis
        exact injective_above_surface G ν (C s)
          ⟨hx.1.2, hxaxis⟩ ⟨hy.1.2, hyaxis⟩ heq
      · have hoff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s) := ⟨hz, haxis⟩
        obtain ⟨U, hU, hzU, hinj⟩ := injective_near_off_axis_lift S s z hoff
        refine ⟨U, hU, hzU, ?_⟩
        intro x hx y hy heq
        exact hinj hx.1.1 hy.1.1 heq
  have hβ (x : E4) (hx : x ∈ B) : β x ∈ valid j :=
    hvalid ⟨x, hx, rfl⟩
  have hinj : ∀ y ∈ B, ∃ W : Set E4, IsOpen W ∧ y ∈ W ∧
      InjOn q {z | z ∈ W ∩ B ∧ (axis (q z) ↔ axis (q y))} := by
    intro y hy
    obtain ⟨U, hU, hyU, hi⟩ := hlocal j (β y) (hβ y hy)
    refine ⟨β ⁻¹' U, hU.preimage β.continuous, hyU, ?_⟩
    intro x hx z hz hxz
    apply β.injective
    exact hi ⟨⟨hx.1.1, hβ x hx.1.2⟩, hx.2⟩ ⟨⟨hz.1.1, hβ z hz.1.2⟩, hz.2⟩ hxz
  exact one_countable_family_of_genuine_local_graphs_reads_every_pair_and_finitely_covers_each_compact_source
    p q axis F good hinj hchange

end KnotHolonomy.ProofExecution20261113.OriginalRegularAndAxisTargetsKeepCountablyManyActualChangesAtAllLifts
