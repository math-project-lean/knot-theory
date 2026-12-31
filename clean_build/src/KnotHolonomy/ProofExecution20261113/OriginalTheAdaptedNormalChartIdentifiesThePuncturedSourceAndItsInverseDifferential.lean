import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
open Set Filter Function Bundle Manifold Module MeasureTheory
open scoped Classical Topology ContDiff Manifold BigOperators Bundle Matrix MeasureTheory ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential

variable {K : Representative} {d : ImmersedDisk K}

private theorem smooth_restriction (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (τ : Model 4 → ASDGeometry.Complement G)
    (W : Set (Model 4))
    (hw : IsOpen W) (hs : W ⊆ C.chart.source)
    (hv : ∀ z ∈ W, (τ z).val = C.chart z) :
    let V := {q : ASDGeometry.Complement G | q.val ∈ C.chart.target}
    let σ := fun q : ASDGeometry.Complement G => C.chart.symm q.val
    IsOpen V ∧
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ τ W ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ σ V := by
  intro V σ
  let _ := G.ambientCharts
  have ho : IsOpen V := C.chart.open_target.preimage
    (continuous_subtype_val : Continuous (Subtype.val : G.complementOpen → _))
  have hτ (z) (hz : z ∈ W) : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ τ z := by
    apply (ContMDiffAt.subtypeVal_comp_iff (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
      G.complementOpen τ z).mp
    apply (C.smooth.contMDiffAt
      (C.chart.open_source.mem_nhds (hs hz))).congr_of_eventuallyEq
    filter_upwards [hw.mem_nhds hz] with y hy
    exact hv y hy
  have hσ (p) (hp : p ∈ V) : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ σ p :=
    (contMDiffAt_subtype_iff (U := G.complementOpen) (f := C.chart.symm)
      (x := p)).mpr (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hp))
  exact ⟨ho, fun z hz => (hτ z hz).contMDiffWithinAt,
    fun p hp => (hσ p hp).contMDiffWithinAt⟩

private theorem inclusion_chain_rule (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (τ : Model 4 → ASDGeometry.Complement G)
    (y : Model 4) (hs : y ∈ C.chart.source) (hn : ¬ (y 2 = 0 ∧ y 3 = 0))
    (hd : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y)
    (he : (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ∘ τ
      =ᶠ[𝓝 y] C.chart) :
    ∀ v : Model 4, HEq (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v))
      (ASDGeometry.normalChartVector G C y hs hn v) := by
  intro v
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let ι : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  have hι : MDifferentiableAt (𝓡 4) (𝓡 4) ι (τ y) :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞)
      (U := G.complementOpen)).mdifferentiableAt (x := τ y) (by simp)
  have hval : mfderiv (𝓡 4) (𝓡 4) ι (τ y) = ContinuousLinearMap.id ℝ (Model 4) :=
    original_complement_inclusion_derivative_is_identity G (τ y)
  have hder : mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart y := by
    have hcomp := mfderiv_comp y hι hd
    rw [hval] at hcomp
    exact hcomp.symm.trans (he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4))
  apply heq_of_eq
  rw [hder]
  exact (original_complement_inclusion_inverse_is_identity G
    (ASDGeometry.normalChartPoint G C y hs hn)
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v))).symm

private theorem inverse_differentials (G : Completion.Geometry d)
    (τ : Model 4 → ASDGeometry.Complement G)
    (σ : ASDGeometry.Complement G → Model 4)
    (W : Set (Model 4)) (V : Set (ASDGeometry.Complement G))
    (hw : IsOpen W) (hv : IsOpen V)
    (hf : MapsTo τ W V) (hl : LeftInvOn σ τ W) (hr : LeftInvOn τ σ V)
    (ht : MDifferentiableOn 𝓘(ℝ, Model 4) (𝓡 4) τ W)
    (hs : MDifferentiableOn (𝓡 4) 𝓘(ℝ, Model 4) σ V)
    (z : Model 4) (hz : z ∈ W) :
    let L := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
    let R := mfderiv (𝓡 4) 𝓘(ℝ, Model 4) σ (τ z)
    R.comp L = ContinuousLinearMap.id ℝ _ ∧
    L.comp R = ContinuousLinearMap.id ℝ _ ∧
    L.IsInvertible ∧ Bijective L := by
  intro L R
  have ht' := ht.mdifferentiableAt (hw.mem_nhds hz)
  have hs' := hs.mdifferentiableAt (hv.mem_nhds (hf hz))
  have hleft : σ ∘ τ =ᶠ[𝓝 z] id := by
    filter_upwards [hw.mem_nhds hz] with y hy using hl hy
  have hright : τ ∘ σ =ᶠ[𝓝 (τ z)] id := by
    filter_upwards [hv.mem_nhds (hf hz)] with q hq using hr hq
  have hL : R.comp L = ContinuousLinearMap.id ℝ _ := by
    have h := mfderiv_comp z hs' ht'
    rw [hleft.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  have hR : L.comp R = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    have h := mfderiv_comp_apply_of_eq (x := τ z) (y := z) ht' hs' (hl hz) v
    rw [hright.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  have hl' : LeftInverse R L := fun v => DFunLike.congr_fun hL v
  have hr' : RightInverse R L := fun v => DFunLike.congr_fun hR v
  exact ⟨hL, hR, ContinuousLinearMap.IsInvertible.of_inverse hR hL,
    hl'.injective, hr'.surjective⟩

private theorem restricted_preimage {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (f : X → Y) (s : Set X) (t : Set Y)
    (hs : IsOpen s) (hc : ContinuousOn f s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, _hx⟩
  · simp
  let g : X → Y := fun _ => f x
  have hg : ContinuousOn g sᶜ := continuous_const.continuousOn
  have hm : Measurable (s.piecewise f g) :=
    hc.measurable_piecewise hg hs.measurableSet
  have he : s ∩ f ⁻¹' t = s ∩ (s.piecewise f g) ⁻¹' t := by
    ext y
    by_cases hy : y ∈ s
    · simp [hy, Set.piecewise]
    · simp [hy]
  rw [he]
  exact hs.measurableSet.inter (hm ht)

private theorem open_restrictions (G : Completion.Geometry d)
    (τ : Model 4 → ASDGeometry.Complement G)
    (σ : ASDGeometry.Complement G → Model 4)
    (W : Set (Model 4)) (V : Set (ASDGeometry.Complement G))
    (hw : IsOpen W) (hv : IsOpen V)
    (hf : MapsTo τ W V) (hb : MapsTo σ V W)
    (hl : LeftInvOn σ τ W) (hr : LeftInvOn τ σ V)
    (ht : ContinuousOn τ W) (hs : ContinuousOn σ V) :
    (∀ D ⊆ W, IsOpen D → IsOpen (τ '' D)) ∧
    (∀ T ⊆ V, IsOpen T → IsOpen (σ '' T)) := by
  constructor
  · intro D hD ho
    have he : τ '' D = V ∩ σ ⁻¹' D := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hf (hD hz), show σ (τ z) ∈ D by rw [hl (hD hz)]; exact hz⟩
      · exact fun h => ⟨σ p, h.2, hr h.1⟩
    rw [he]
    exact hs.isOpen_inter_preimage hv ho
  · intro T hT ho
    have he : σ '' T = W ∩ τ ⁻¹' T := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hb (hT hp), show τ (σ p) ∈ T by rw [hr (hT hp)]; exact hp⟩
      · exact fun h => ⟨τ z, h.2, hl h.1⟩
    rw [he]
    exact ht.isOpen_inter_preimage hw ho

private theorem measurable_restrictions (G : Completion.Geometry d)
    (τ : Model 4 → ASDGeometry.Complement G)
    (σ : ASDGeometry.Complement G → Model 4)
    (W : Set (Model 4)) (V : Set (ASDGeometry.Complement G))
    (hf : MapsTo τ W V) (hb : MapsTo σ V W)
    (hl : LeftInvOn σ τ W) (hr : LeftInvOn τ σ V)
    (hw : IsOpen W) (hv : IsOpen V)
    (ht : ContinuousOn τ W) (hs : ContinuousOn σ V) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    (∀ D ⊆ W, MeasurableSet D →
      MeasurableSet (τ '' D) ∧ τ '' D = V ∩ σ ⁻¹' D ∧ σ '' (τ '' D) = D) ∧
    (∀ T ⊆ V, MeasurableSet T →
      MeasurableSet (σ '' T) ∧ σ '' T = W ∩ τ ⁻¹' T ∧ τ '' (σ '' T) = T) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  constructor
  · intro D hD hm
    have he : τ '' D = V ∩ σ ⁻¹' D := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨hf (hD hz), ?_⟩
        change σ (τ z) ∈ D
        rw [hl (hD hz)]
        exact hz
      · exact fun h => ⟨σ p, h.2, hr h.1⟩
    refine ⟨?_, he, ?_⟩
    · rw [he]
      exact restricted_preimage σ V D hv hs hm
    · ext z
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [hl (hD hy)]
        exact hy
      · exact fun h => ⟨τ z, mem_image_of_mem τ h, hl (hD h)⟩
  · intro T hT hm
    have he : σ '' T = W ∩ τ ⁻¹' T := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨hb (hT hp), ?_⟩
        change τ (σ p) ∈ T
        rw [hr (hT hp)]
        exact hp
      · exact fun h => ⟨τ z, h.2, hl h.1⟩
    refine ⟨?_, he, ?_⟩
    · rw [he]
      exact restricted_preimage τ W T hw ht hm
    · ext p
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        rw [hr (hT hq)]
        exact hq
      · exact fun h => ⟨σ p, mem_image_of_mem σ h, hr (hT h)⟩

private theorem finite_coordinate_neighborhood (G : Completion.Geometry d)
    (τ : Model 4 → ASDGeometry.Complement G)
    (U : Set (Model 4)) (ho : IsOpen U) (hc : ContinuousOn τ U)
    (y : Model 4) (hy : y ∈ U) (b : ASDGeometry.Complement G)
    (hb : τ y ∈ (extChartAt (𝓡 4) b).source) :
    ∃ A : Set (Model 4), y ∈ A ∧ IsOpen A ∧ A ⊆ U ∧
      volume A < ⊤ ∧ MapsTo τ A (extChartAt (𝓡 4) b).source := by
  have hτ := hc.continuousAt (ho.mem_nhds hy)
  have hmem : U ∩ τ ⁻¹' (extChartAt (𝓡 4) b).source ∈ 𝓝 y :=
    inter_mem (ho.mem_nhds hy) (hτ.preimage_mem_nhds (extChartAt_source_mem_nhds' hb))
  obtain ⟨A, hA, hAo, hyA⟩ := mem_nhds_iff.mp hmem
  refine ⟨A ∩ Metric.ball y 1, ⟨hyA, Metric.mem_ball_self zero_lt_one⟩,
    hAo.inter Metric.isOpen_ball, fun _ h => (hA h.1).1, ?_, fun _ h => (hA h.1).2⟩
  exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top

theorem the_adapted_normal_chart_identifies_the_punctured_source_and_its_inverse_differential :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (q₀ : ASDGeometry.Complement G),
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement G := fun z =>
      if h : z ∈ W then ASDGeometry.normalChartPoint G C z h.1 h.2 else q₀
    let V := {q : ASDGeometry.Complement G | q.val ∈ C.chart.target}
    let σ := fun q : ASDGeometry.Complement G => C.chart.symm q.val
    IsOpen W ∧ IsOpen V ∧
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ τ W ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ σ V ∧
    InjOn τ W ∧ InjOn σ V ∧ τ '' W = V ∧ σ '' V = W ∧
    LeftInvOn σ τ W ∧ LeftInvOn τ σ V ∧
    (∀ z (hz : z ∈ W), τ z = ASDGeometry.normalChartPoint G C z hz.1 hz.2) ∧
    (∀ z ∉ W, τ z = q₀) ∧
    (∀ z (hz : z ∈ W),
      let L := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      let R := mfderiv (𝓡 4) 𝓘(ℝ, Model 4) σ (τ z)
      R.comp L = ContinuousLinearMap.id ℝ _ ∧
      L.comp R = ContinuousLinearMap.id ℝ _ ∧
      L.IsInvertible ∧ Bijective L ∧
      ∀ v : Model 4, HEq (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
        (ASDGeometry.normalChartVector G C z hz.1 hz.2 v)) ∧
    (∀ U ⊆ W, IsOpen U → ∀ y ∈ U, ∀ b : ASDGeometry.Complement G,
      τ y ∈ (extChartAt (𝓡 4) b).source →
      ∃ A : Set (Model 4), y ∈ A ∧ IsOpen A ∧ A ⊆ U ∧
        volume A < ⊤ ∧ MapsTo τ A (extChartAt (𝓡 4) b).source) ∧
    ((∀ D ⊆ W, IsOpen D → IsOpen (τ '' D)) ∧
     (∀ T ⊆ V, IsOpen T → IsOpen (σ '' T))) ∧
    (letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
     (∀ D ⊆ W, MeasurableSet D →
       MeasurableSet (τ '' D) ∧ τ '' D = V ∩ σ ⁻¹' D ∧ σ '' (τ '' D) = D) ∧
     (∀ T ⊆ V, MeasurableSet T →
       MeasurableSet (σ '' T) ∧ σ '' T = W ∩ τ ⁻¹' T ∧ τ '' (σ '' T) = T)) := by
  intro K d G C q₀ W τ V σ
  have hw : IsOpen W := by
    have hc (j : Fin 4) : IsClosed {z : Model 4 | z j = 0} :=
      isClosed_eq (PiLp.continuous_apply _ _ j) continuous_const
    exact C.chart.open_source.inter ((hc 2).inter (hc 3)).isOpen_compl
  have hpoint (z) (hz : z ∈ W) :
      τ z = ASDGeometry.normalChartPoint G C z hz.1 hz.2 := dite_eq_left hz
  have hval (z) (hz : z ∈ W) : (τ z).val = C.chart z := by
    rw [hpoint z hz]
    rfl
  have hf : MapsTo τ W V := by
    intro z hz
    change (τ z).val ∈ C.chart.target
    rw [hval z hz]
    exact C.chart.map_source hz.1
  have hb : MapsTo σ V W := by
    intro q hq
    have hs := C.chart.map_target hq
    refine ⟨hs, fun h => ?_⟩
    have hmem := (C.surface_iff _ hs).mpr h
    rw [C.chart.right_inv hq] at hmem
    exact q.property hmem
  have hl : LeftInvOn σ τ W := by
    intro z hz
    change C.chart.symm (τ z).val = z
    rw [hval z hz, C.chart.left_inv hz.1]
  have hr : LeftInvOn τ σ V := by
    intro q hq
    apply Subtype.ext
    exact (hval _ (hb hq)).trans (C.chart.right_inv hq)
  have hWV : τ '' W = V := by
    refine Subset.antisymm hf.image_subset ?_
    exact fun q hq => ⟨σ q, hb hq, hr hq⟩
  have hVW : σ '' V = W := by
    refine Subset.antisymm hb.image_subset ?_
    exact fun z hz => ⟨τ z, hf hz, hl hz⟩
  obtain ⟨hv, ht, hs⟩ := smooth_restriction G C τ W hw (fun _ h => h.1) hval
  have hdt := ht.mdifferentiableOn (by simp)
  have hds := hs.mdifferentiableOn (by simp)
  refine ⟨hw, hv, ht, hs, hl.injOn, hr.injOn, hWV, hVW, hl, hr, hpoint,
    fun _ h => dite_eq_right h, ?_, ?_, ?_, ?_⟩
  · intro z hz L R
    obtain ⟨hL, hR, hinv, hbij⟩ :=
      inverse_differentials G τ σ W V hw hv hf hl hr hdt hds z hz
    refine ⟨hL, hR, hinv, hbij, ?_⟩
    apply inclusion_chain_rule G C τ z hz.1 hz.2 (hdt.mdifferentiableAt (hw.mem_nhds hz))
    filter_upwards [hw.mem_nhds hz] with y hy using hval y hy
  · intro U hu ho
    exact finite_coordinate_neighborhood G τ U ho (ht.continuousOn.mono hu)
  · exact open_restrictions G τ σ W V hw hv hf hb hl hr ht.continuousOn hs.continuousOn
  · exact measurable_restrictions G τ σ W V hf hb hl hr hw hv ht.continuousOn hs.continuousOn

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (q₀ : ASDGeometry.Complement G),
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement G := fun z =>
      if h : z ∈ W then ASDGeometry.normalChartPoint G C z h.1 h.2 else q₀
    let V := {q : ASDGeometry.Complement G | q.val ∈ C.chart.target}
    let σ := fun q : ASDGeometry.Complement G => C.chart.symm q.val
    IsOpen W ∧ IsOpen V ∧
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ τ W ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ σ V ∧
    InjOn τ W ∧ InjOn σ V ∧ τ '' W = V ∧ σ '' V = W ∧
    LeftInvOn σ τ W ∧ LeftInvOn τ σ V ∧
    (∀ z (hz : z ∈ W), τ z = ASDGeometry.normalChartPoint G C z hz.1 hz.2) ∧
    (∀ z ∉ W, τ z = q₀) ∧
    (∀ z (hz : z ∈ W),
      let L := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      let R := mfderiv (𝓡 4) 𝓘(ℝ, Model 4) σ (τ z)
      R.comp L = ContinuousLinearMap.id ℝ _ ∧
      L.comp R = ContinuousLinearMap.id ℝ _ ∧
      L.IsInvertible ∧ Bijective L ∧
      ∀ v : Model 4, HEq (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
        (ASDGeometry.normalChartVector G C z hz.1 hz.2 v)) ∧
    (∀ U ⊆ W, IsOpen U → ∀ y ∈ U, ∀ b : ASDGeometry.Complement G,
      τ y ∈ (extChartAt (𝓡 4) b).source →
      ∃ A : Set (Model 4), y ∈ A ∧ IsOpen A ∧ A ⊆ U ∧
        volume A < ⊤ ∧ MapsTo τ A (extChartAt (𝓡 4) b).source) ∧
    ((∀ D ⊆ W, IsOpen D → IsOpen (τ '' D)) ∧
     (∀ T ⊆ V, IsOpen T → IsOpen (σ '' T))) ∧
    (letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
     (∀ D ⊆ W, MeasurableSet D →
       MeasurableSet (τ '' D) ∧ τ '' D = V ∩ σ ⁻¹' D ∧ σ '' (τ '' D) = D) ∧
     (∀ T ⊆ V, MeasurableSet T →
       MeasurableSet (σ '' T) ∧ σ '' T = W ∩ τ ⁻¹' T ∧ τ '' (σ '' T) = T)) := the_adapted_normal_chart_identifies_the_punctured_source_and_its_inverse_differential

end KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
