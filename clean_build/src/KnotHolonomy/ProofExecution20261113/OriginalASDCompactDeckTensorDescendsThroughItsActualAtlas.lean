import KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas
universe u

private abbrev Coord := EuclideanSpace ℝ (Fin 4)

private abbrev AxisTensor (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin p => Coord) A

private def moveTensor {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℕ}
    (e : Coord ≃ₗᵢ[ℝ] Coord) (a : A ≃ₗᵢ[ℝ] A) (T : AxisTensor A p) : AxisTensor A p :=
  a.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (T.compContinuousLinearMap (fun _ => e.symm.toContinuousLinearEquiv.toContinuousLinearMap))

private theorem moveTensor_apply {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℕ}
    (e : Coord ≃ₗᵢ[ℝ] Coord) (a : A ≃ₗᵢ[ℝ] A) (T : AxisTensor A p) (v : Fin p → Coord) :
    moveTensor e a T v = a (T (fun j => e.symm (v j))) := rfl

private def originalAxisTensorLift
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) : AxisTensor ASDAdjoint.AdjointModel p :=
  (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((T (ASDAdjoint.coverPoint ν C.chart z)).compContinuousLinearMap
      (fun _ => ASDAdjoint.coverTangent ν C.chart z))

private theorem originalAxisTensorLift_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Coord) :
    originalAxisTensorLift E C T z v =
      C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := rfl

private theorem tensor_at_equal_base {M : Type*} (F : M → Type*) (p : ℕ)
    (T : ∀ q, (Fin p → Coord) → F q) {q q' : M} (h : q' = q)
    (a b : Fin p → Coord) (hab : a = b) : T q' a = h.symm ▸ T q b := by
  subst q'
  subst b
  rfl

private theorem originalAxisTensorLift_deck
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
    (e : Coord ≃ₗᵢ[ℝ] Coord) (k : ℤ) (he : ∀ z : Coord, e z = ASDAdjoint.deckCoordinates ν k z)
    (z w : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (hw : w.val = e z.val) :
    originalAxisTensorLift E C T w = moveTensor e (C.isotropy k) (originalAxisTensorLift E C T z) := by
  have hwk : w.val = ASDAdjoint.deckCoordinates ν k z.val := hw.trans (he z.val)
  have hbase : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z := by
    apply Subtype.ext
    change ASDGeometry.uniformizingMap G ν C.chart w.val =
      ASDGeometry.uniformizingMap G ν C.chart z.val
    rw [hwk, C.deck_base k z.val z.property.1]
  have hDeriv (v : Coord) : fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val v = e v := by
    rw [← funext he]
    exact congrArg (fun f : Coord →L[ℝ] Coord => f v)
      (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := z.val)).fderiv
  ext1 v
  rw [moveTensor_apply, originalAxisTensorLift_value, originalAxisTensorLift_value]
  let a (j : Fin p) : Coord := ASDAdjoint.coverTangent ν C.chart w (v j)
  let b (j : Fin p) : Coord := ASDAdjoint.coverTangent ν C.chart z (e.symm (v j))
  have ha : a = b := by
    funext j
    have hd := OriginalASDDataToCoulombQuotient.original_cover_tangent_deck
      E C k z w hwk hbase (e.symm (v j))
    rw [hDeriv, LinearIsometryEquiv.apply_symm_apply] at hd
    exact hd
  have hT := tensor_at_equal_base (ASDAdjoint.Fiber E) p
    (fun q u => T q u) hbase a b ha
  change C.fiberIsometry w (T (ASDAdjoint.coverPoint ν C.chart w) a) =
    C.isotropy k (C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z) b))
  rw [hT]
  exact C.deck_fibers k z w hwk hbase (T (ASDAdjoint.coverPoint ν C.chart z) b)

namespace NativeAxisTensorDescent

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1900000

private theorem coverTangent_overlap
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ} (hν : ν ≠ 0)
    (C C' : ASDAdjoint.OrbifoldChart E ν omega) (F : ASDAdjoint.OrbifoldTransition E C C') :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
      (w : ASDAdjoint.OffAxisSource (G := G) ν C'.chart)
      (hz : z.val ∈ F.change.source) (hw : w.val = F.change z.val) (v : Coord),
      ASDAdjoint.coverTangent ν C'.chart w (fderiv ℝ (F.change : Coord → Coord) z.val v) =
        ASDAdjoint.coverTangent ν C.chart z v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro z w hz hw v
  let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let U' := ASDAdjoint.OffAxisSource (G := G) ν C'.chart
  obtain ⟨f, hfSource, hfVal, hfAt, _⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_complement_uniformizing_map_smooth_local_inverse G hν C.chart z
  obtain ⟨g, hgSource, hgVal, hgAt, _⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_complement_uniformizing_map_smooth_local_inverse G hν C'.chart w
  let a := (F.change : Coord → Coord)
  have ha := F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)
  have hw' : w.val = a z.val := hw
  have hgAt' : ContMDiffAt 𝓘(ℝ, Coord) (𝓡 4) ∞ g (a z.val) := by
    rw [← hw']
    exact hgAt
  have hfg : (f : Coord → ASDGeometry.Complement G) =ᶠ[𝓝 z.val] (g : Coord → ASDGeometry.Complement G) ∘ a := by
    have haNear := ha.continuousAt.tendsto.eventually
      ((g.open_source.inter C'.offAxis_open).mem_nhds (show a z.val ∈ g.source ∩ U' from
        by rw [← hw']; exact ⟨hgSource,w.property⟩))
    filter_upwards [(f.open_source.inter C.offAxis_open).mem_nhds ⟨hfSource,z.property⟩,
      F.change.open_source.mem_nhds hz, haNear] with t ht htF ht'
    change f t = g (a t)
    rw [hfVal ⟨t,ht.2⟩ ht.1, hgVal ⟨a t,ht'.2⟩ ht'.1]
    exact Subtype.ext (F.base_agreement t htF).symm
  have hfg₁ : (Subtype.val ∘ (f : Coord → ASDGeometry.Complement G)) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G ν C.chart := by
    filter_upwards [(f.open_source.inter C.offAxis_open).mem_nhds ⟨hfSource,z.property⟩] with t ht
    exact congrArg Subtype.val (hfVal ⟨t,ht.2⟩ ht.1)
  have hfg₂ : (Subtype.val ∘ (g : Coord → ASDGeometry.Complement G)) =ᶠ[𝓝 w.val]
      ASDGeometry.uniformizingMap G ν C'.chart := by
    filter_upwards [(g.open_source.inter C'.offAxis_open).mem_nhds ⟨hgSource,w.property⟩] with t ht
    exact congrArg Subtype.val (hgVal ⟨t,ht.2⟩ ht.1)
  have hd₁ := original_complement_cover_mfderiv_eq_native_coverTangent G ν C.chart z f hfAt hfg₁ v
  have hd₂ := original_complement_cover_mfderiv_eq_native_coverTangent G ν C'.chart w g hgAt hfg₂
    (fderiv ℝ a z.val v)
  have hd := mfderiv_comp z.val (hgAt'.mdifferentiableAt (by simp))
    (ha.contMDiffAt.mdifferentiableAt (by simp))
  have hsep : mfderiv 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) a z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a z.val)).symm (fderiv ℝ a z.val v) := by
    rw [mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [← hd₁, ← hd₂]
  change @Eq Coord (mfderiv 𝓘(ℝ, Coord) (𝓡 4) g w.val
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm (fderiv ℝ a z.val v)))
    (mfderiv 𝓘(ℝ, Coord) (𝓡 4) f z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v))
  rw [hfg.mfderiv_eq, hd]
  change @Eq Coord
    (mfderiv 𝓘(ℝ, Coord) (𝓡 4) g w.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm (fderiv ℝ a z.val v)))
    (mfderiv 𝓘(ℝ, Coord) (𝓡 4) g (a z.val)
      (mfderiv 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) a z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)))
  rw [hsep, hw']

private def nativeTensorFromOffAxis
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ}
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (e : Coord ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z))
    (f : AxisTensor ASDAdjoint.AdjointModel p) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z))
      (ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C.chart z)) :=
  (C.fiberIsometry z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (f.compContinuousLinearMap (fun _ => e.symm.toContinuousLinearMap))

private theorem transport_back_value {M : Type*} {V : M → Type*} (T : ∀ x, V x)
    {x y : M} (h : x = y) (v : V x)
    (hv : T y = Eq.mp (congrArg V h) v) : T x = v := by
  subst y
  exact hv

private theorem transport_zero_value {M : Type*} {V : M → Type*} [∀ x, Zero (V x)]
    (T : ∀ x, V x) {x y : M} (h : x = y) (hv : T x = 0) : T y = 0 := by
  subst y
  exact hv

private theorem compact_axis_tensor_descends
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) (hν : 0 < ν) {p : ℕ}
    (B : Set Coord) (hB : B ⊆ ASDGeometry.uniformizingSource G ν C.chart)
    (f : Coord → AxisTensor ASDAdjoint.AdjointModel p)
    (hCov : ∀ (k : ℤ) (z : Coord) (v : Fin p → Coord),
      f (ASDAdjoint.deckCoordinates ν k z)
        (fun l => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v l)) = C.isotropy k (f z v))
    (hSpatial : ∀ k : ℤ, ∃ a : Coord ≃ₗᵢ[ℝ] Coord,
      ∀ z : Coord, a z = ASDAdjoint.deckCoordinates ν k z)
    (hfB : tsupport f ⊆ B)
    (e : ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
      Coord ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z))
    (he : ∀ z v, e z v = ASDAdjoint.coverTangent ν C.chart z v) :
    let Φ := ASDGeometry.uniformizingMap G ν C.chart;
    let W := Φ '' B;
    let Kf := Φ '' tsupport f;
    (∀ z ∈ ASDGeometry.uniformizingSource G ν C.chart, Φ z ∈ W ↔ z ∈ B) →
    ∃ T : ASDAdjoint.CovariantTensor E p,
      (∀ q : ASDGeometry.Complement G, q.val ∉ Kf → T q = 0) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, originalAxisTensorLift E C T z = f z.val := by
  classical
  intro Φ W Kf hSat
  let M := ASDGeometry.Complement G
  let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let pc := ASDAdjoint.coverPoint ν C.chart
  have hPreimage (q : M) (hq : q.val ∈ W) : ∃ z : Off, pc z = q := by
    obtain ⟨z,hz,hqz⟩ := hq
    let w : Off := ⟨z,hB hz,by
      change Φ z ∉ Set.range (Completion.surfaceMap disk)
      rw [hqz]; exact q.property⟩
    exact ⟨w,Subtype.ext hqz⟩
  let T (q : M) : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) :=
    if hq : q.val ∈ W then
      let z := (hPreimage q hq).choose
      let hz := (hPreimage q hq).choose_spec
      Eq.mp (congrArg (fun t : M =>
        ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) t) (ASDAdjoint.Fiber E t)) hz)
        (nativeTensorFromOffAxis E C z (e z) (f z.val))
    else 0
  have lift_injective (z : Off) :
      Function.Injective (fun Tz : ContinuousMultilinearMap ℝ
        (fun _ : Fin p => TangentSpace (𝓡 4) (pc z)) (ASDAdjoint.Fiber E (pc z)) =>
        (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (Tz.compContinuousLinearMap (fun _ => ASDAdjoint.coverTangent ν C.chart z))) := by
    intro a b h
    ext1 v
    have hh := congrArg (fun F : AxisTensor ASDAdjoint.AdjointModel p => F (fun l => (e z).symm (v l))) h
    change C.fiberIsometry z (a (fun l => ASDAdjoint.coverTangent ν C.chart z ((e z).symm (v l)))) =
      C.fiberIsometry z (b (fun l => ASDAdjoint.coverTangent ν C.chart z ((e z).symm (v l)))) at hh
    exact (C.fiberIsometry z).injective (by simpa only [← he, ContinuousLinearEquiv.apply_symm_apply] using hh)
  have hChosen (q : M) (hq : q.val ∈ W) :
      originalAxisTensorLift E C T (hPreimage q hq).choose = f ((hPreimage q hq).choose : Off).val := by
    let z := (hPreimage q hq).choose
    have hqz : pc z = q := (hPreimage q hq).choose_spec
    have h0 : T q = Eq.mp (congrArg (fun t : M =>
        ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) t) (ASDAdjoint.Fiber E t)) hqz)
        (nativeTensorFromOffAxis E C z (e z) (f z.val)) := by
      unfold T
      rw [dite_eq_left hq]
    have ht : T (pc z) = nativeTensorFromOffAxis E C z (e z) (f z.val) :=
      transport_back_value T hqz _ h0
    ext1 v
    rw [originalAxisTensorLift_value, ht]
    change C.fiberIsometry z ((C.fiberIsometry z).symm (f z.val
      (fun l => (e z).symm (ASDAdjoint.coverTangent ν C.chart z (v l))))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [← he, ContinuousLinearEquiv.symm_apply_apply]; rfl
  refine ⟨T,?_,?_⟩
  · intro q hq
    by_cases h : q.val ∈ W
    · let z := (hPreimage q h).choose
      have hzq : pc z = q := (hPreimage q h).choose_spec
      have hz : z.val ∉ tsupport f := fun hz => hq ⟨z.val,hz,congrArg Subtype.val hzq⟩
      have hl := hChosen q h
      change originalAxisTensorLift E C T z = f z.val at hl
      rw [image_eq_zero_of_notMem_tsupport hz] at hl
      have hZero : (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          ((0 : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) (pc z))
            (ASDAdjoint.Fiber E (pc z))).compContinuousLinearMap
            (fun _ => ASDAdjoint.coverTangent ν C.chart z)) = 0 := by
        ext1 v
        change C.fiberIsometry z ((0 : ContinuousMultilinearMap ℝ
          (fun _ : Fin p => TangentSpace (𝓡 4) (pc z)) (ASDAdjoint.Fiber E (pc z)))
            (fun j => ASDAdjoint.coverTangent ν C.chart z (v j))) =
          (0 : AxisTensor ASDAdjoint.AdjointModel p) v
        simp
      have ht : T (pc z) = 0 := lift_injective z (hl.trans hZero.symm)
      exact transport_zero_value T hzq ht
    · exact dite_eq_right h
  · intro z
    by_cases hzB : z.val ∈ B
    · have hqW : (pc z).val ∈ W := ⟨z.val,hzB,rfl⟩
      let w := (hPreimage (pc z) hqW).choose
      have hw : pc w = pc z := (hPreimage (pc z) hqW).choose_spec
      have hNormal : ASDGeometry.normalUniformizingCoordinates ν z.val =
          ASDGeometry.normalUniformizingCoordinates ν w.val :=
        C.chart.chart.injOn z.property.1 w.property.1 (congrArg Subtype.val hw.symm)
      have hQuot := OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient ν hν
      obtain ⟨k,hk⟩ := (hQuot.2.2.2.1 w.val z.val).mp hNormal
      have hf := hChosen (pc z) hqW
      obtain ⟨eDeck,hDeck⟩ := hSpatial k
      have hzw : z.val = eDeck w.val := hk.trans (hDeck w.val).symm
      have hActual := originalAxisTensorLift_deck E C T eDeck k hDeck w z hzw
      have hDeriv (x : Coord) :
          fderiv ℝ (ASDAdjoint.deckCoordinates ν k) w.val x = eDeck x := by
        rw [← funext hDeck]
        exact congrArg (fun L : Coord →L[ℝ] Coord => L x)
          (eDeck.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := w.val)).fderiv
      ext1 v
      rw [hActual,hf,moveTensor_apply]
      have hfv := hCov k w.val (fun i => eDeck.symm (v i))
      rw [← hk] at hfv
      simp only [hDeriv,LinearIsometryEquiv.apply_symm_apply] at hfv
      exact hfv.symm

    · have ht : T (pc z) = 0 := by
        unfold T
        have hOut : (pc z).val ∉ W := fun hw => hzB ((hSat z.val z.property.1).mp hw)
        rw [dite_eq_right hOut]
      have hf : f z.val = 0 := image_eq_zero_of_notMem_tsupport fun hz => hzB (hfB hz)
      ext1 v
      rw [originalAxisTensorLift_value, ht, hf]
      simp

private theorem dense_equal_on_open {F : Type*} [TopologicalSpace F] [T2Space F] {D U : Set Coord} (hU : IsOpen U)
    (hDense : U ⊆ closure D) {f g : Coord → F} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (heq : EqOn f g (D ∩ U)) : EqOn f g U := by
  intro x hx
  have hD : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp (hDense hx)
  let _ : NeBot (𝓝[D ∩ U] x) := by
    rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx))]
  have hfg : f =ᶠ[𝓝[D ∩ U] x] g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact heq ht
  exact tendsto_nhds_unique ((hf x hx).mono inter_subset_right)
    (((hg x hx).mono inter_subset_right).congr' hfg.symm)

private theorem glue_tensor_reads {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D U Q : Set Coord}
    (hU : IsOpen U) (hDU : D ⊆ U) (hDense : U ⊆ closure D) (read : D → F)
    (localRead : ∀ x ∈ U, ∃ (N : Set Coord) (g : Coord → F),
      IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ ContDiffOn ℝ ∞ g N ∧
      (∀ y : D, y.val ∈ N → g y.val = read y) ∧ ∀ y ∈ N, y ∈ Q → g y = 0) :
    ∃ f : Coord → F, ContDiffOn ℝ ∞ f U ∧ (∀ x : D, f x.val = read x) ∧
      ∀ x ∈ U, x ∈ Q → f x = 0 := by
  classical
  choose N g hN hSelf hSub hG hRead hZero using fun x : U => localRead x.val x.property
  let f (x : Coord) : F := if hx : x ∈ U then g ⟨x,hx⟩ x else 0
  have hGerm (x : U) : f =ᶠ[𝓝 x.val] g x := by
    filter_upwards [(hN x).mem_nhds (hSelf x)] with y hy
    let q : U := ⟨y,hSub x hy⟩
    have hEq : EqOn (g q) (g x) (N q ∩ N x) :=
      dense_equal_on_open ((hN q).inter (hN x))
        (fun _ ht => hDense (hSub x ht.2))
        ((hG q).continuousOn.mono inter_subset_left) ((hG x).continuousOn.mono inter_subset_right)
        (fun z hz => (hRead q ⟨z,hz.1⟩ hz.2.1).trans (hRead x ⟨z,hz.1⟩ hz.2.2).symm)
    dsimp only [f]
    rw [dite_eq_left (hSub x hy)]
    exact hEq ⟨hSelf q,hy⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    let q : U := ⟨x,hx⟩
    exact (((hG q).contDiffAt ((hN q).mem_nhds (hSelf q))).congr_of_eventuallyEq
      (hGerm q)).contDiffWithinAt
  · intro x
    dsimp only [f]
    rw [dite_eq_left (hDU x.property)]
    exact hRead ⟨x.val,hDU x.property⟩ x (hSelf _)
  · intro x hx hxQ
    dsimp only [f]
    rw [dite_eq_left hx]
    exact hZero ⟨x,hx⟩ x (hSelf _) hxQ



private theorem tensor_atlas_transition
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ} (hν : ν ≠ 0)
    (C C' : ASDAdjoint.OrbifoldChart E ν omega) (F : ASDAdjoint.OrbifoldTransition E C C')
    {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (w : ASDAdjoint.OffAxisSource (G := G) ν C'.chart)
    (hz : z.val ∈ F.change.source) (hw : w.val = F.change z.val) :
    originalAxisTensorLift E C T z =
      (F.linear z.val).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((originalAxisTensorLift E C' T w).compContinuousLinearMap
          (fun _ => fderiv ℝ (F.change : Coord → Coord) z.val)) := by
  have hbase : ASDAdjoint.coverPoint ν C'.chart w = ASDAdjoint.coverPoint ν C.chart z := by
    apply Subtype.ext
    change ASDGeometry.uniformizingMap G ν C'.chart w.val =
      ASDGeometry.uniformizingMap G ν C.chart z.val
    rw [hw]
    exact F.base_agreement z.val hz
  ext1 v
  apply (F.linear z.val).injective
  change F.linear z.val (C.fiberIsometry z
    (T (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) =
      F.linear z.val ((F.linear z.val).symm (C'.fiberIsometry w
        (T (ASDAdjoint.coverPoint ν C'.chart w)
          (fun i => ASDAdjoint.coverTangent ν C'.chart w
            (fderiv ℝ (F.change : Coord → Coord) z.val (v i))))))
  rw [LinearIsometryEquiv.apply_symm_apply]
  rw [F.actual_transition z w hz hw hbase]
  exact congrArg (C'.fiberIsometry w)
    (original_native_tensor_base_transport E p T hbase _ _
      (fun i => coverTangent_overlap E hν C C' F z w hz hw (v i))).symm

private theorem lifted_tensor_transition_smooth
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {p : ℕ} {U : Set Coord} (hU : IsOpen U) {g : Coord → Coord}
    (hg : ContDiffOn ℝ ∞ g U)
    {f : Coord → ContinuousMultilinearMap ℝ (fun _ : Fin p => Coord) A}
    (hf : ContDiff ℝ ∞ f)
    {inv : Coord → A →L[ℝ] A} (hinv : ContDiffOn ℝ ∞ inv U) :
    ContDiffOn ℝ ∞ (fun z => (inv z).compContinuousMultilinearMap
      ((f (g z)).compContinuousLinearMap (fun _ => fderiv ℝ g z))) U := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin p => Coord) (fun _ : Fin p => Coord) A
  have hD := hg.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hPi : ContDiffOn ℝ ∞ (fun z (_ : Fin p) => fderiv ℝ g z) U :=
    contDiffOn_pi.mpr fun _ => hD
  have hL0 : ContDiff ℝ ∞ (fun a : Fin p → Coord →L[ℝ] Coord => L a) :=
    L.contDiff
  have hP : ContDiffOn ℝ ∞ (fun z => L (fun _ => fderiv ℝ g z)) U :=
    hL0.comp_contDiffOn hPi
  have hF := hf.comp_contDiffOn hg
  have hComp : IsBoundedBilinearMap ℝ
      (fun x : (A →L[ℝ] A) × ContinuousMultilinearMap ℝ (fun _ : Fin p => Coord) A =>
        x.1.compContinuousMultilinearMap x.2) := isBoundedBilinearMap_compMultilinear
  exact hComp.contDiff.comp_contDiffOn (hinv.prodMk (hP.clm_apply hF))

private theorem transported_tensor_lift_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C C' : ASDAdjoint.OrbifoldChart E ν omega) (F : ASDAdjoint.OrbifoldTransition E C C')
    {p : ℕ} (f : Coord → AxisTensor ASDAdjoint.AdjointModel p) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (fun z =>
      (F.linear z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((f (F.change z)).compContinuousLinearMap
          (fun _ => fderiv ℝ (F.change : Coord → Coord) z))) F.change.source := by
  exact lifted_tensor_transition_smooth F.change.open_source F.smooth hf F.linear_inverse_smooth

private theorem actual_all_axis_charts_extend_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hS : S.GeometryConditions)
    (s : Completion.Surface disk) {p : ℕ}
    (f : Coord → AxisTensor ASDAdjoint.AdjointModel p) (hf : ContDiff ℝ ∞ f)
    (Kf : Set (Completion.Ambient disk)) (hKf : IsClosed Kf)
    (hImage : Kf ⊆ (ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart) ''
      ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hZero : ∀ q : ASDGeometry.Complement S.completion, q.val ∉ Kf → T q = 0)
    (hRead : ∀ z, originalAxisTensorLift S.bundle (S.atlas.charts s) T z = f z.val) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T := by
  let G := S.completion
  let E := S.bundle
  let C := S.atlas.charts s
  intro t
  let C' := S.atlas.charts t
  let U := ASDGeometry.uniformizingSource G ν C'.chart
  let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C'.chart
  let Φ := ASDGeometry.uniformizingMap G ν C'.chart
  let Φ₀ := ASDGeometry.uniformizingMap G ν C.chart
  have hU : IsOpen U := C'.uniformizing_open
  have hU₀U : U₀ ⊆ U := fun _ hz => hz.1
  have hDensity : U ⊆ closure U₀ := by
    have h := (OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density
      S hS t).2.1
    rw [h]
    exact subset_closure
  have hΦ : ContinuousOn Φ U :=
    C'.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hz => hz)
  let value (z : U₀) := originalAxisTensorLift E C' T z
  let Q := Φ ⁻¹' Kfᶜ
  have hLocal (x : Coord) (hx : x ∈ U) :
      ∃ (N : Set Coord) (g : Coord → AxisTensor ASDAdjoint.AdjointModel p),
        IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ ContDiffOn ℝ ∞ g N ∧
        (∀ z : U₀, z.val ∈ N → g z.val = value z) ∧
        (∀ z ∈ N, z ∈ Q → g z = 0) := by
    by_cases h : Φ x ∈ Kf
    · obtain ⟨y,hy,hyx⟩ := hImage h
      obtain ⟨F,hF,hFy⟩ := S.atlas.overlap t s x y hx hy hyx.symm
      let g (z : Coord) :=
        (F.linear z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          ((f (F.change z)).compContinuousLinearMap
            (fun _ => fderiv ℝ (F.change : Coord → Coord) z))
      have hSmooth := transported_tensor_lift_smooth E C' C F f hf
      have hpull (z : U₀) (hz : z.val ∈ F.change.source) :
          g z.val = value z := by
        let w : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨F.change z.val,
          F.target_subset (F.change.map_source hz), by
            rw [F.base_agreement z.val hz]
            exact z.property.2⟩
        have hEq := tensor_atlas_transition E hν.ne' C' C F T z w hz rfl
        rw [hRead w] at hEq
        exact hEq.symm
      refine ⟨F.change.source,g,F.change.open_source,hF,F.source_subset,hSmooth,hpull,?_⟩
      intro z hz hZ
      -- The zero claim on this neighborhood follows by density of the deleted-axis source.
      have hO : IsOpen (F.change.source ∩ Q) :=
        (hΦ.mono F.source_subset).isOpen_inter_preimage F.change.open_source hKf.isOpen_compl
      have he : EqOn g (fun _ => 0) (F.change.source ∩ Q) :=
        dense_equal_on_open hO (fun _ hx => hDensity (F.source_subset hx.1))
          (hSmooth.continuousOn.mono inter_subset_left) continuousOn_const (by
            intro a ha
            have hh := hpull ⟨a,ha.1⟩ ha.2.1
            change g a = originalAxisTensorLift E C' T ⟨a,ha.1⟩ at hh
            rw [hh]
            apply ContinuousMultilinearMap.ext
            intro v
            rw [originalAxisTensorLift_value, hZero _ (show (ASDAdjoint.coverPoint ν C'.chart ⟨a,ha.1⟩).val ∉ Kf from ha.2.2)]
            simp)
      exact he ⟨hz,hZ⟩
    · have hN : IsOpen (U ∩ Q) := hΦ.isOpen_inter_preimage hU hKf.isOpen_compl
      refine ⟨U ∩ Q,0,hN,⟨hx,h⟩,inter_subset_left,contDiffOn_const,?_,fun _ _ _ => rfl⟩
      intro z hz
      change 0 = originalAxisTensorLift E C' T z
      ext1 v
      rw [originalAxisTensorLift_value, hZero _ (show (ASDAdjoint.coverPoint ν C'.chart z).val ∉ Kf from hz.2)]
      simp
  obtain ⟨f',hf',hRead',_⟩ := glue_tensor_reads hU hU₀U hDensity value hLocal
  exact original_smooth_native_tensor_lift_is_orbifold E C' p T f' hf'
    (fun z v => congrArg (fun a : AxisTensor ASDAdjoint.AdjointModel p => a v) (hRead' z))

end NativeAxisTensorDescent

/-- An equivariant tensor descends with its literal original atlas values. -/
theorem the_original_compact_deck_tensor_descends_with_its_literal_atlas_reads :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
  (s : Completion.Surface disk) {p : ℕ},
  let Coord := EuclideanSpace ℝ (Fin 4);
  let C := S.atlas.charts s;
  let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
  let Φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
  ∀ (B : Set Coord) (hB : B ⊆ U)
    (f : Coord → ContinuousMultilinearMap ℝ (fun _ : Fin p => Coord) ASDAdjoint.AdjointModel),
    ContDiff ℝ ∞ f →
    (∀ (k : ℤ) (z : Coord) (v : Fin p → Coord),
      f (ASDAdjoint.deckCoordinates ν k z)
        (fun l => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v l)) = C.isotropy k (f z v)) →
    (∀ k : ℤ, ∃ a : Coord ≃ₗᵢ[ℝ] Coord, ∀ z : Coord, a z = ASDAdjoint.deckCoordinates ν k z) →
    tsupport f ⊆ B →
    ∀ (e : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
      Coord ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z)),
    (∀ z v, e z v = ASDAdjoint.coverTangent ν C.chart z v) →
    (∀ z ∈ U, Φ z ∈ Φ '' B ↔ z ∈ B) →
    IsClosed (Φ '' tsupport f) →
    ∃ T : ASDAdjoint.CovariantTensor S.bundle p,
      (∀ q : ASDGeometry.Complement S.completion, q.val ∉ Φ '' tsupport f → T q = 0) ∧
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart) (v : Fin p → Coord),
        f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
          (fun l => ASDAdjoint.coverTangent ν C.chart z (v l)))) ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T := by
  intro K disk ν omega S hν hGeom s p Coord' C U Φ B hB f hf hCov hSpatial hfB e he hSat hClosed
  obtain ⟨T, hZero, hRead⟩ :=
    NativeAxisTensorDescent.compact_axis_tensor_descends
      S.bundle C hν B hB f hCov hSpatial hfB e he hSat
  refine ⟨T, hZero, ?_, ?_⟩
  · intro z a
    have h := congrArg (fun A : AxisTensor ASDAdjoint.AdjointModel p => A a) (hRead z)
    simpa only [originalAxisTensorLift_value] using h.symm
  · exact NativeAxisTensorDescent.actual_all_axis_charts_extend_tensor
      S hν hGeom s f hf (Φ '' tsupport f) hClosed (image_mono (hfB.trans hB)) T hZero hRead

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas
