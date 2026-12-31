import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Ring
import KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalChartTransportsAbsoluteVolumeInEachOrdinaryChart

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
open OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
open OriginalThePuncturedNormalChartTransportsAbsoluteVolumeInEachOrdinaryChart

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedNormalChartTransportsAbsoluteVolumeAcrossAllOrdinaryCharts

universe u

private theorem local_partition {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (τ : Model 4 → Y) (J : Model 4 → ℝ)
    (D : Set (Model 4)) (hD : MeasurableSet D) (hi : InjOn τ D)
    (hloc : ∀ y ∈ D, ∃ A : Set (Model 4), y ∈ A ∧ IsOpen A ∧ volume A < ⊤ ∧
      ∀ E : Set (Model 4), MeasurableSet E → E ⊆ D ∩ A →
        MeasurableSet (τ '' E) ∧
        (∀ k : Y → ℝ, (∫ p in τ '' E, k p ∂μ) = ∫ z in E, k (τ z) * J z) ∧
        ∀ h : Y → ℝ, IntegrableOn h (τ '' E) μ →
          IntegrableOn (fun z => h (τ z) * J z) E volume) :
    ∃ E : ℕ → Set (Model 4),
      (⋃ n, E n) = D ∧ (⋃ n, τ '' E n) = τ '' D ∧
      Pairwise (Disjoint on E) ∧ Pairwise (Disjoint on fun n => τ '' E n) ∧
      ∀ n, MeasurableSet (E n) ∧ volume (E n) < ⊤ ∧
        MeasurableSet (τ '' E n) ∧
        (∀ k : Y → ℝ, (∫ p in τ '' E n, k p ∂μ) = ∫ z in E n, k (τ z) * J z) ∧
        ∀ h : Y → ℝ, IntegrableOn h (τ '' E n) μ →
          IntegrableOn (fun z => h (τ z) * J z) (E n) volume := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro m n _hmn
      change Disjoint (∅ : Set (Model 4)) ∅
      simp
    · intro m n _hmn
      change Disjoint (τ '' (∅ : Set (Model 4))) (τ '' (∅ : Set (Model 4)))
      simp
    · simp
  let _ : Nonempty D := hne.to_subtype
  choose A hmem hopen hfinite hpiece using fun y : D => hloc y y.property
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof D).indexed_countable_subcover
    A hopen (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩)
  let U := fun n : ℕ => D ∩ A (f n)
  let E := disjointed U
  have hm : ∀ n, MeasurableSet (E n) :=
    MeasurableSet.disjointed (f := U) fun n => hD.inter (hopen (f n)).measurableSet
  have hs : ∀ n, E n ⊆ U n := disjointed_subset U
  have hcover : (⋃ n, E n) = D := by
    change (⋃ n, disjointed U n) = D
    rw [iUnion_disjointed]
    exact (inter_iUnion D (fun n => A (f n))).symm.trans (inter_eq_left.mpr hf)
  have hd : Pairwise (Disjoint on E) := disjoint_disjointed U
  refine ⟨E, hcover, ?_, hd, ?_, ?_⟩
  · rw [← image_iUnion, hcover]
  · intro m n hmn
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hyx : y = x := hi (hs n hy).1 (hs m hx).1 heq
    exact Set.disjoint_left.mp (hd hmn) hx (hyx ▸ hy)
  · intro n
    have hsub : E n ⊆ A (f n) := fun _ h => (hs n h).2
    exact ⟨hm n, (measure_mono hsub).trans_lt (hfinite (f n)),
      hpiece (f n) (E n) (hm n) (hs n)⟩

private theorem sum_weighted_integrals {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (τ : Model 4 → Y)
    (J : Model 4 → ℝ) (D : Set (Model 4))
    (hp : ∀ z ∈ D, 0 < J z)
    (E : ℕ → Set (Model 4))
    (hcover : (⋃ n, E n) = D) (himage : (⋃ n, τ '' E n) = τ '' D)
    (hd : Pairwise (Disjoint on E)) (ht : Pairwise (Disjoint on fun n => τ '' E n))
    (hpiece : ∀ n, MeasurableSet (E n) ∧ volume (E n) < ⊤ ∧
      MeasurableSet (τ '' E n) ∧
      (∀ k : Y → ℝ, (∫ p in τ '' E n, k p ∂μ) = ∫ z in E n, k (τ z) * J z) ∧
        ∀ h : Y → ℝ, IntegrableOn h (τ '' E n) μ →
          IntegrableOn (fun z => h (τ z) * J z) (E n) volume)
    (h : Y → ℝ) (hi : IntegrableOn h (τ '' D) μ) :
    IntegrableOn (fun z => h (τ z) * J z) D volume ∧
    (∫ p in τ '' D, h p ∂μ) = ∫ z in D, h (τ z) * J z := by
  let g := fun z => h (τ z) * J z
  have hm : ∀ n, MeasurableSet (E n) := fun n => (hpiece n).1
  have hm' : ∀ n, MeasurableSet (τ '' E n) := fun n => (hpiece n).2.2.1
  have hs (n) : E n ⊆ D := by
    rw [← hcover]
    exact subset_iUnion E n
  have hj (n) : IntegrableOn g (E n) volume := by
    exact (hpiece n).2.2.2.2 h (hi.mono_set (image_mono (hs n)))
  have he (n) : (∫ z in E n, ‖g z‖) = ∫ p in τ '' E n, ‖h p‖ ∂μ := by
    rw [(hpiece n).2.2.2.1 (fun p => ‖h p‖)]
    refine setIntegral_congr_fun (hm n) fun z hz => ?_
    unfold g
    rw [norm_mul, Real.norm_of_nonneg (hp z (hs n hz)).le]
  have hi' : IntegrableOn h (⋃ n, τ '' E n) μ := by
    rw [himage]
    exact hi
  have hnorm : IntegrableOn (fun p => ‖h p‖) (⋃ n, τ '' E n) μ := hi'.integrable.norm
  have hsum : Summable (fun n => ∫ z in E n, ‖g z‖) := by
    have ha := (hasSum_integral_iUnion hm' ht hnorm).summable
    exact ha.congr (fun n => (he n).symm)
  have hg := integrableOn_iUnion_of_summable_integral_norm hj hsum
  constructor
  · rw [← hcover]
    exact hg
  · calc
      _ = ∑' n, ∫ p in τ '' E n, h p ∂μ := by
        rw [← himage]
        exact integral_iUnion hm' ht hi'
      _ = ∑' n, ∫ z in E n, g z := tsum_congr fun n => (hpiece n).2.2.2.1 h
      _ = ∫ z in D, g z := by
        rw [← hcover]
        exact (integral_iUnion hm hd hg).symm

/- A pointwise product identity is the convenient input from a pulled-back
   differential form. Keep the norm formula coupled to the same identity. -/
private theorem substitute_product {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (τ : Model 4 → Y) (D : Set (Model 4)) (hm : MeasurableSet D)
    (h : Y → ℝ) (w : Model 4 → ℝ)
    (hi : IntegrableOn (fun z => h (τ z) * w z) D volume)
    (he : (∫ p in τ '' D, h p ∂μ) = ∫ z in D, h (τ z) * w z)
    (hn : (∫ p in τ '' D, ‖h p‖ ∂μ) = ∫ z in D, ‖h (τ z) * w z‖)
    (g : Model 4 → ℝ) (hg : ∀ z ∈ D, h (τ z) * w z = g z) :
    IntegrableOn g D volume ∧
    (∫ p in τ '' D, h p ∂μ) = (∫ z in D, g z) ∧
    (∫ p in τ '' D, ‖h p‖ ∂μ) = ∫ z in D, ‖g z‖ := by
  have hc : EqOn (fun z => h (τ z) * w z) g D := by
    intro z hz
    exact hg z hz
  have hcn : EqOn (fun z => ‖h (τ z) * w z‖) (fun z => ‖g z‖) D := by
    intro z hz
    exact congrArg (fun r : ℝ => ‖r‖) (hg z hz)
  exact ⟨(integrableOn_congr_fun hc hm).mp hi,
    he.trans (setIntegral_congr_fun hm hc),
    hn.trans (setIntegral_congr_fun hm hcn)⟩

theorem the_adapted_normal_chart_transports_absolute_volume_across_all_ordinary_charts :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (q₀ : ASDGeometry.Complement S.completion) (U D : Set (Model 4)),
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement S.completion := fun z =>
      if h : z ∈ W then ASDGeometry.normalChartPoint S.completion C z h.1 h.2 else q₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient S.completion S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    S.GeometryConditions → IsOpen U → U ⊆ W → MeasurableSet D → D ⊆ U →
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    MeasurableSet (τ '' D) ∧
    (∀ z (hz : z ∈ W), ∀ i, HEq (w z i)
      (ASDGeometry.normalChartVector S.completion C z hz.1 hz.2 (E i))) ∧
    (∀ z ∈ U, V z ≠ 0 ∧ (M z).det ≠ 0) ∧
    (∃ F : ℕ → Set (Model 4),
      (⋃ n, F n) = D ∧ (⋃ n, τ '' F n) = τ '' D ∧
      Pairwise (Disjoint on F) ∧ Pairwise (Disjoint on fun n => τ '' F n) ∧
      ∀ n, MeasurableSet (F n) ∧ volume (F n) < ⊤ ∧ MeasurableSet (τ '' F n) ∧
        ∀ k : ASDGeometry.Complement S.completion → ℝ,
          (∫ p in τ '' F n, k p ∂S.measure) = ∫ z in F n, k (τ z) * |J z|) ∧
    ∀ h : ASDGeometry.Complement S.completion → ℝ, IntegrableOn h (τ '' D) S.measure →
      IntegrableOn (fun z => h (τ z) * |J z|) D volume ∧
      (∫ p in τ '' D, h p ∂S.measure) = (∫ z in D, h (τ z) * |J z|) ∧
      (∫ p in τ '' D, ‖h p‖ ∂S.measure) = (∫ z in D, ‖h (τ z) * |J z|‖) ∧
      ∀ g : Model 4 → ℝ,
        (∀ z ∈ D, h (τ z) = g z / |J z|) →
        IntegrableOn g D volume ∧
        (∫ p in τ '' D, h p ∂S.measure) = ∫ z in D, g z := by
  intro K d ν omega S C q₀ U D W τ E w M V J hg ho hu hm hD
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨_, _, _, _, hi, _, _, _, _, _, _, _, hvec, hpatch, _, hmeas⟩ :=
    the_adapted_normal_chart_identifies_the_punctured_source_and_its_inverse_differential
      S.completion C q₀
  obtain ⟨hn, hlocal⟩ :=
    the_punctured_normal_chart_transports_absolute_volume_in_each_ordinary_chart S C q₀ hg
  have hDW : D ⊆ W := hD.trans hu
  have hpos : ∀ z ∈ D, 0 < |J z| := fun z hz => (hn z (hDW hz)).2.2
  have hloc (y : Model 4) (hy : y ∈ D) :
      ∃ A : Set (Model 4), y ∈ A ∧ IsOpen A ∧ volume A < ⊤ ∧
        ∀ F : Set (Model 4), MeasurableSet F → F ⊆ D ∩ A →
          MeasurableSet (τ '' F) ∧
          (∀ k : ASDGeometry.Complement S.completion → ℝ,
            (∫ p in τ '' F, k p ∂S.measure) = ∫ z in F, k (τ z) * |J z|) ∧
          ∀ h : ASDGeometry.Complement S.completion → ℝ,
            IntegrableOn h (τ '' F) S.measure →
            IntegrableOn (fun z => h (τ z) * |J z|) F volume := by
    let b := τ y
    have hb : τ y ∈ (extChartAt (𝓡 4) b).source := mem_extChartAt_source b
    obtain ⟨A, hyA, hA, hAU, hfin, hs⟩ := hpatch U hu ho y (hD hy) b hb
    refine ⟨A, hyA, hA, hfin, ?_⟩
    intro F hF hsub
    have hFA : F ⊆ A := fun _ hz => (hsub hz).2
    obtain ⟨himage, he, htransfer, _⟩ := hlocal b A hA (hAU.trans hu) hs F hF hFA
    exact ⟨himage, he, htransfer ((measure_mono hFA).trans_lt hfin)⟩
  obtain ⟨F, hcover, himage, hd, ht, hpiece⟩ :=
    local_partition S.measure τ (fun z => |J z|) D hm (hi.mono hDW) hloc
  refine ⟨(hmeas.1 D hDW hm).1, ?_, ?_, ⟨F, hcover, himage, hd, ht, ?_⟩, ?_⟩
  · intro z hz i
    exact (hvec z hz).2.2.2.2 (E i)
  · intro z hz
    exact ⟨(hn z (hu hz)).1, (hn z (hu hz)).2.1⟩
  · intro n
    obtain ⟨hF, hfin, him, he, _⟩ := hpiece n
    exact ⟨hF, hfin, him, he⟩
  · intro h hInt
    have htransfer := sum_weighted_integrals S.measure τ (fun z => |J z|) D hpos
      F hcover himage hd ht hpiece
    obtain ⟨hi', heq⟩ := htransfer h hInt
    have habs : IntegrableOn (fun p => ‖h p‖) (τ '' D) S.measure :=
      hInt.integrable.norm
    have hnorm : (∫ p in τ '' D, ‖h p‖ ∂S.measure) =
        ∫ z in D, ‖h (τ z) * |J z|‖ := by
      have hpull := (htransfer (fun p => ‖h p‖) habs).2
      refine hpull.trans (setIntegral_congr_fun hm ?_)
      intro z hz
      change ‖h (τ z)‖ * |J z| = ‖h (τ z) * |J z|‖
      rw [norm_mul, Real.norm_of_nonneg (hpos z hz).le]
    refine ⟨hi', heq, hnorm, ?_⟩
    intro g hquot
    have hproduct (z : Model 4) (hz : z ∈ D) :
        h (τ z) * |J z| = g z := by
      rw [hquot z hz, div_mul_cancel₀ _ (hpos z hz).ne']
    obtain ⟨hgInt, hgEq, _⟩ :=
      substitute_product S.measure τ D hm h (fun z => |J z|) hi' heq hnorm g hproduct
    exact ⟨hgInt, hgEq⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (q₀ : ASDGeometry.Complement S.completion) (U D : Set (Model 4)),
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement S.completion := fun z =>
      if h : z ∈ W then ASDGeometry.normalChartPoint S.completion C z h.1 h.2 else q₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient S.completion S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    S.GeometryConditions → IsOpen U → U ⊆ W → MeasurableSet D → D ⊆ U →
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    MeasurableSet (τ '' D) ∧
    (∀ z (hz : z ∈ W), ∀ i, HEq (w z i)
      (ASDGeometry.normalChartVector S.completion C z hz.1 hz.2 (E i))) ∧
    (∀ z ∈ U, V z ≠ 0 ∧ (M z).det ≠ 0) ∧
    (∃ F : ℕ → Set (Model 4),
      (⋃ n, F n) = D ∧ (⋃ n, τ '' F n) = τ '' D ∧
      Pairwise (Disjoint on F) ∧ Pairwise (Disjoint on fun n => τ '' F n) ∧
      ∀ n, MeasurableSet (F n) ∧ volume (F n) < ⊤ ∧ MeasurableSet (τ '' F n) ∧
        ∀ k : ASDGeometry.Complement S.completion → ℝ,
          (∫ p in τ '' F n, k p ∂S.measure) = ∫ z in F n, k (τ z) * |J z|) ∧
    ∀ h : ASDGeometry.Complement S.completion → ℝ, IntegrableOn h (τ '' D) S.measure →
      IntegrableOn (fun z => h (τ z) * |J z|) D volume ∧
      (∫ p in τ '' D, h p ∂S.measure) = (∫ z in D, h (τ z) * |J z|) ∧
      (∫ p in τ '' D, ‖h p‖ ∂S.measure) = (∫ z in D, ‖h (τ z) * |J z|‖) ∧
      ∀ g : Model 4 → ℝ,
        (∀ z ∈ D, h (τ z) = g z / |J z|) →
        IntegrableOn g D volume ∧
        (∫ p in τ '' D, h p ∂S.measure) = ∫ z in D, g z := the_adapted_normal_chart_transports_absolute_volume_across_all_ordinary_charts.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedNormalChartTransportsAbsoluteVolumeAcrossAllOrdinaryCharts
