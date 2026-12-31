import KnotHolonomy.ProofExecution20261113.OriginalActualSignedEndRowsAreSquareIntegrable
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricFramePreservesTheTangentOrientationSign
import KnotHolonomy.ProofExecution20261113.OriginalMetricFrameReadsTheSignedPhysicalHodge
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells


namespace KnotHolonomy.ProofExecution20261113.OriginalBothSignedEndsExtendToOnePositiveMetricFrame

universe u

open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

/- Only the first slot of the orientation is changed.  At zero the
   bilinear form sees the square of the sign, and away from zero
   the diagonal is unchanged. -/
private theorem change_first_vector
    {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (O : V [⋀^Fin 4]→L[ℝ] ℝ)
    (v : Fin 4 → V) (t : ℝ)
    (hB : ∀ i k, B (v i) (v k) = if i = k then 1 else 0)
    (hO : 0 < t * O v) (ht : t * t = 1) :
    let w := Function.update v 0 (t • v 0)
    (∀ i k, B (w i) (w k) = if i = k then 1 else 0) ∧
    0 < O w ∧
    w 0 = t • v 0 ∧
    ∀ i : Fin 3, w i.succ = v i.succ := by
  intro w
  have hz : w 0 = t • v 0 := Function.update_self _ _ _
  have hn (i : Fin 4) (hi : i ≠ 0) : w i = v i :=
    Function.update_of_ne hi _ _
  refine ⟨?_, ?_, hz, fun i => hn i.succ (Fin.succ_ne_zero i)⟩
  · intro i k
    by_cases hi : i = 0
    · subst i
      by_cases hk : k = 0
      · subst k
        rw [hz, map_smul B, smul_apply, map_smul,
          smul_eq_mul, smul_eq_mul, hB, ite_eq_left rfl, mul_one, ht]
      · rw [hz, hn k hk, map_smul, smul_apply,
          hB, ite_eq_right (Ne.symm hk), smul_zero]
    · rw [hn i hi]
      by_cases hk : k = 0
      · subst k
        rw [hz, map_smul, hB, ite_eq_right hi, smul_zero]
      · rw [hn k hk, hB]
  · change 0 < O (Function.update v 0 (t • v 0))
    rw [O.map_update_smul, Function.update_eq_self, smul_eq_mul]
    exact hO

/- A section on each of the two open images determines values in
   different fibres. Use the very same point and its membership proof
   to read that section. The complement includes the cut itself. -/
private theorem extend_across_two_regions.{v}
    {X : Type u} {V : X → Type v} (R : Bool → Set X)
    (hsep : Disjoint (R false) (R true))
    (v : ∀ q, V q)
    (w : ∀ side (q : R side), V q.val)
    (good : ∀ q, V q → Prop)
    (hv : ∀ q, good q (v q))
    (hw : ∀ side (q : R side), good q.val (w side q)) :
    ∃ E : ∀ q, V q,
      (∀ q, good q (E q)) ∧
      (∀ side (q : R side), E q.val = w side q) ∧
      (∀ q ∈ (R false ∪ R true)ᶜ, E q = v q) := by
  classical
  let E : ∀ q, V q := fun q =>
    if h : q ∈ R false then w false ⟨q,h⟩
    else if h : q ∈ R true then w true ⟨q,h⟩
    else v q
  have hleft (q : X) (hq : q ∈ R false) :
      E q = w false ⟨q,hq⟩ := by
    dsimp only [E]
    rw [dite_eq_left hq]
  have hright (q : X) (hq : q ∈ R true) :
      E q = w true ⟨q,hq⟩ := by
    have hn : q ∉ R false := fun h => Set.disjoint_left.mp hsep h hq
    dsimp only [E]
    rw [dite_eq_right hn, dite_eq_left hq]
  have hcore (q : X) (hq : q ∈ (R false ∪ R true)ᶜ) :
      E q = v q := by
    have hn₀ : q ∉ R false := fun h => hq (Or.inl h)
    have hn₁ : q ∉ R true := fun h => hq (Or.inr h)
    dsimp only [E]
    rw [dite_eq_right hn₀, dite_eq_right hn₁]
  refine ⟨E, ?_, ?_, hcore⟩
  · intro q
    by_cases h₀ : q ∈ R false
    · rw [hleft q h₀]
      exact hw false ⟨q,h₀⟩
    by_cases h₁ : q ∈ R true
    · rw [hright q h₁]
      exact hw true ⟨q,h₁⟩
    have hq : q ∈ (R false ∪ R true)ᶜ :=
      fun h => Or.elim h h₀ h₁
    rw [hcore q hq]
    exact hv q
  · intro side q
    cases side
    · exact hleft q.val q.property
    · exact hright q.val q.property

/- Both information about the metric and the sign refer to the
   actual CFC frame. In particular the orientation comparison that
   yields strict positivity is made before any pasting. -/
private theorem corrected_metric_frame :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    ∀ q : P,
      let w := Function.update (e q) 0 (τ q • e q 0)
      (∀ i k, g.tensor q (w i) (w k) = if i = k then 1 else 0) ∧
      0 < ASDGeometry.orientationForm G q w ∧
      w 0 = τ q • e q 0 ∧
      ∀ i : Fin 3, w i.succ = e q i.succ := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g e τ q
  have hgram : ∀ i k, g.tensor q (e q i) (e q k) = if i = k then 1 else 0 :=
    (OriginalMetricFrameReadsTheSignedPhysicalHodge.metric_frame_reads_the_signed_physical_hodge
      S q).1
  have hsign :=
    OriginalASDMetricFramePreservesTheTangentOrientationSign.metric_frame_preserves_the_tangent_orientation_sign
      S q
  exact change_first_vector (g.tensor q) (ASDGeometry.orientationForm G q)
    (e q) (τ q) hgram hsign.2.1 hsign.2.2

/- The measure and the two assertions on the end frames are all
   obtained at the supplied pair of cylinder maps. -/
theorem both_signed_ends_extend_to_one_positive_metric_frame :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let R := nativeEndRegion G
    let C := nativeCore G
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, ActualUncutEndRead S side (c side)) →
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    let ρ := uncutRealTimeProduct K ν
    ∃ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
      (∀ (q : P) (i k : Fin 4),
        g.tensor q (E q i) (E q k) = if i = k then 1 else 0) ∧
      (∀ q : P, 0 < ASDGeometry.orientationForm G q (E q)) ∧
      (∀ side (q : R side), E q.val = frame side q) ∧
      (∀ q ∈ C, E q 0 = τ q • e q 0 ∧ ∀ i : Fin 3, E q i.succ = e q i.succ) ∧
      (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ R C e τ hFrames hG c frame hc hf z endRead ρ
  let coreFrame := fun q : P => Function.update (e q) 0 (τ q • e q 0)
  let good := fun (q : P) (v : Fin 4 → TangentSpace (𝓡 4) q) =>
    (∀ i k, g.tensor q (v i) (v k) = if i = k then 1 else 0) ∧
    0 < ASDGeometry.orientationForm G q v
  have hcore (q : P) : good q (coreFrame q) := by
    have h := corrected_metric_frame S q
    exact ⟨h.1,h.2.1⟩
  have hside (side : Bool) :
      MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side)) ∧
      ∀ q : R side, good q.val (frame side q) := by
    obtain ⟨_,hmp,_,hgram,hpos,_,_⟩ :=
      OriginalActualSignedEndRowsAreSquareIntegrable.the_actual_signed_end_rows_are_square_integrable
        S hFrames hG side (c side) (frame side) (hc side) (hf side)
    exact ⟨hmp, fun q => ⟨hgram q, hpos q⟩⟩
  have hsep : Disjoint (R false) (R true) :=
    (original_b2238_regions_supply_their_actual_uncut_b2481_reads S hG).2.1
  obtain ⟨E, hE, hEnds, hC⟩ :=
    extend_across_two_regions (V := fun q : P => Fin 4 → TangentSpace (𝓡 4) q)
      R hsep coreFrame frame good hcore (fun side => (hside side).2)
  refine ⟨E, fun q => (hE q).1, fun q => (hE q).2, hEnds, ?_,
    fun side => (hside side).1⟩
  intro q hq
  rw [hC q hq]
  exact (corrected_metric_frame S q).2.2

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let R := nativeEndRegion G
    let C := nativeCore G
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, ActualUncutEndRead S side (c side)) →
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    let ρ := uncutRealTimeProduct K ν
    ∃ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
      (∀ (q : P) (i k : Fin 4),
        g.tensor q (E q i) (E q k) = if i = k then 1 else 0) ∧
      (∀ q : P, 0 < ASDGeometry.orientationForm G q (E q)) ∧
      (∀ side (q : R side), E q.val = frame side q) ∧
      (∀ q ∈ C, E q 0 = τ q • e q 0 ∧ ∀ i : Fin 3, E q i.succ = e q i.succ) ∧
      (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) := both_signed_ends_extend_to_one_positive_metric_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothSignedEndsExtendToOnePositiveMetricFrame
