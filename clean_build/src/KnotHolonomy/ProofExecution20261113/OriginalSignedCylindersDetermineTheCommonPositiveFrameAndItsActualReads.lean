import KnotHolonomy.ProofExecution20261113.OriginalBothSignedEndsExtendToOnePositiveMetricFrame
import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedCylindersDetermineTheCommonPositiveFrameAndItsActualReads

universe u

open private original_b2238_regions_supply_their_actual_uncut_b2481_reads
  split_actual_body_and_end_measures from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

open private selected_frame_geometry from
  KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates

open private extend_across_two_regions from
  KnotHolonomy.ProofExecution20261113.OriginalBothSignedEndsExtendToOnePositiveMetricFrame

/- The correction is the diagonal action used in the graph coordinates.
Its determinant is exactly τ, including at negative orientation. -/
private theorem signed_gram_and_orientation
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (O : V [⋀^Fin 4]→L[ℝ] ℝ)
    (v : Fin 4 → V) (t : ℝ)
    (hB : ∀ i k, B (v i) (v k) = if i = k then 1 else 0)
    (hO : 0 < t * O v) (ht : t * t = 1) :
    let ε := fun i : Fin 4 => if i = 0 then t else 1
    let w := fun i : Fin 4 => ε i • v i
    (∀ i k, B (w i) (w k) = if i = k then 1 else 0) ∧
      0 < O w := by
  intro ε w
  have hs (i : Fin 4) : ε i * ε i = 1 := by
    by_cases hi : i = 0
    · simpa only [ε, ite_eq_left hi] using ht
    · simp [ε,hi]
  constructor
  · intro i k
    change B (ε i • v i) (ε k • v k) = _
    rw [map_smul B, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hB]
    by_cases h : i = k
    · subst k
      rw [ite_eq_left rfl, mul_one, hs]
    · rw [ite_eq_right h, mul_zero, mul_zero]
  · have h := O.toAlternatingMap.map_smul_univ ε v
    have hp : (∏ i, ε i) = t := by simp [ε]
    rw [hp, smul_eq_mul] at h
    exact lt_of_lt_of_eq hO h.symm

private theorem diagonal_pair_read
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (β : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (v : Fin 4 → V) (t : ℝ) (k : Fin 6) :
    let ε := fun i : Fin 4 => if i = 0 then t else 1
    let w := fun i : Fin 4 => ε i • v i
    β ![w (ASDGeometry.pairFirst k), w (ASDGeometry.pairSecond k)] =
      (if k.val < 3 then t else 1) *
        β ![v (ASDGeometry.pairFirst k), v (ASDGeometry.pairSecond k)] := by
  intro ε w
  let i := ASDGeometry.pairFirst k
  let j := ASDGeometry.pairSecond k
  have hc : ε i * ε j = (if k.val < 3 then t else 1) := by
    fin_cases k <;> norm_num [i,j,ε,ASDGeometry.pairFirst,ASDGeometry.pairSecond]
  have hm := β.map_smul_univ ![ε i, ε j] ![v i, v j]
  have hv : (fun r => ![ε i, ε j] r • ![v i, v j] r) = ![w i, w j] := by
    funext r
    fin_cases r <;> rfl
  rw [hv, Fin.prod_univ_two, smul_eq_mul] at hm
  rw [← hc]
  exact hm

/- The point part of SameSignedEndFrame identifies the supplied
homeomorphism with the one obtained from the geometric measure theorem.
This also identifies the two pushforwards, without requiring a separate
choice of coordinates or a measurability hypothesis on the frames. -/
private theorem supplied_coordinates :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (c d : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val,
      SameSignedEndFrame S side c frame →
      ActualUncutEndRead S side d →
      ActualUncutEndRead S side c := by
  intro K disk ν omega S side c d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hf hd
  have he : c = d := by
    apply Homeomorph.ext
    intro w
    have hc : (c w).val.val = canonicalEndPoint (disk := disk) side w := by
      obtain ⟨hp, hpoint, _⟩ := hf w
      exact congrArg (fun q : ASDGeometry.Complement G => q.val) hpoint.symm
    apply Subtype.ext
    apply Subtype.ext
    exact hc.trans (hd.1 w).symm
  rw [he]
  exact hd

/- Both measures arise from embeddings out of a single cylinder. In
particular the reverse implication works for arbitrary predicates. -/
private theorem cylinder_tests
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side))
    (hc : ActualUncutEndRead S side c) :
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let ρ := uncutRealTimeProduct K ν side
    let m := S.measure.restrict (nativeEndRegion S.completion side)
    let T := endTimeProduct K side
    let U := endTimeCylinder K side
    let read := fun x => (c (U x)).val
    (∀ᵐ x ∂ρ, T (U x) = x) ∧
      ∀ p : P → Prop, (∀ᵐ q ∂m, p q) ↔ ∀ᵐ x ∂ρ, p (read x) := by
  intro P
  let _ : MeasurableSpace P := borel P
  intro ρ m T U read
  obtain ⟨_, hT, hj, hmapT, hmapJ⟩ := hc
  let m₀ := nativeEndCylinderVolume K ν side
  let j := fun w => (c w).val
  have hTmap : Measure.map T m₀ = ρ := hmapT
  have hjmap : Measure.map j m₀ = m := hmapJ
  have hinv (w : NativeEndCylinder K side) : U (T w) = w :=
    endTimeCylinder_endTimeProduct w
  have hread (w : NativeEndCylinder K side) : read (T w) = j w :=
    congrArg j (hinv w)
  constructor
  · rw [← hTmap, hT.ae_map_iff]
    exact Eventually.of_forall fun w => congrArg T (hinv w)
  · intro p
    rw [← hjmap, ← hTmap, hj.ae_map_iff, hT.ae_map_iff]
    constructor
    · intro h
      exact h.mono fun w hw => (congrArg p (hread w)).mpr hw
    · intro h
      exact h.mono fun w hw => (congrArg p (hread w)).mp hw

private theorem unique_on_partition
    {X : Type*} {V : X → Type*} (R : Bool → Set X)
    (v : ∀ q, V q) (f : ∀ side (q : R side), V q.val)
    (E F : ∀ q, V q)
    (hE : ∀ q ∈ (R false ∪ R true)ᶜ, E q = v q)
    (hEF : ∀ side (q : R side), E q.val = f side q)
    (hF : ∀ q ∈ (R false ∪ R true)ᶜ, F q = v q)
    (hFF : ∀ side (q : R side), F q.val = f side q) :
    F = E := by
  funext q
  by_cases h : q ∈ R false ∪ R true
  · rcases h with hl | hr
    · exact (hFF false ⟨q,hl⟩).trans (hEF false ⟨q,hl⟩).symm
    · exact (hFF true ⟨q,hr⟩).trans (hEF true ⟨q,hr⟩).symm
  · exact (hF q h).trans (hE q h).symm

/- Pasting a dependent test uses equality of frames only inside the
corresponding piece. The assertion need not be measurable in either
its base point or its frame argument. -/
private theorem paste_test
    {X : Type*} [MeasurableSpace X] {V : X → Type*}
    (μ : Measure X) (R : Bool → Set X) (C : Set X)
    (hC : MeasurableSet C)
    (hμ : μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)))
    (v E : ∀ q, V q) (hbody : ∀ q ∈ C, E q = v q)
    (p : ∀ q, V q → Prop)
    (hb : ∀ᵐ q ∂μ.restrict C, p q (v q))
    (hr : ∀ side, ∀ᵐ q ∂μ.restrict (R side), p q (E q)) :
    ∀ᵐ q ∂μ, p q (E q) := by
  have hcore : ∀ᵐ q ∂μ.restrict C, p q (E q) := by
    filter_upwards [ae_restrict_mem hC, hb] with q hq hp
    rw [hbody q hq]
    exact hp
  rw [hμ, ae_add_measure_iff, ae_add_measure_iff]
  exact ⟨hcore, hr false, hr true⟩

theorem signed_cylinders_determine_the_common_positive_frame_and_its_actual_reads :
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
    let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1
    let e' := fun (q : P) (i : Fin 4) => ε q i • e q i
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let ρ := uncutRealTimeProduct K ν
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    ∃ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
      (∀ q i k, g.tensor q (E q i) (E q k) = if i = k then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (E q)) ∧
      (∀ q ∈ C, E q = e' q) ∧
      (∀ side (q : R side), E q.val = frame side q) ∧
      MeasurableSet C ∧
      μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)) ∧
      (∀ side, ActualUncutEndRead S side (c side)) ∧
      (∀ side, ∀ᵐ x ∂ρ side, endTimeProduct K side (endTimeCylinder K side x) = x) ∧
      (∀ side (p : P → Prop),
        (∀ᵐ q ∂μ.restrict (R side), p q) ↔ ∀ᵐ x ∂ρ side, p (endRead side x)) ∧
      (∀ q ∈ C, ∀ (β : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin 6),
        β ![E q (ASDGeometry.pairFirst k), E q (ASDGeometry.pairSecond k)] =
          (if k.val < 3 then τ q else 1) *
            β ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)]) ∧
      (∀ side (w : NativeEndCylinder K side),
        let x := endTimeProduct K side w
        z side x = c side w ∧ endRead side x = (c side w).val ∧
          E (z side x).val = frame side (z side x)) ∧
      (∀ p : ∀ q : P, (Fin 4 → TangentSpace (𝓡 4) q) → Prop,
        (∀ᵐ q ∂μ.restrict C, p q (e' q)) →
        (∀ side, ∀ᵐ x ∂ρ side, p (endRead side x) (frame side (z side x))) →
        ∀ᵐ q ∂μ, p q (E q)) ∧
      (∀ q ∈ C, E q 0 = τ q • e q 0 ∧ ∀ i : Fin 3, E q i.succ = e q i.succ) ∧
      (∀ F : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
        (∀ q ∈ C, F q = e' q) →
        (∀ side (q : R side), F q.val = frame side q) → F = E) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ R C e τ ε e' hG c frame hf ρ z endRead
  let _ : BorelSpace P := ⟨rfl⟩
  obtain ⟨hopen, hsep, d, hd⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hG
  have hC : MeasurableSet C :=
    ((hopen false).measurableSet.union (hopen true).measurableSet).compl
  have hμ : μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)) :=
    split_actual_body_and_end_measures S hopen hsep
  have hc (side : Bool) : ActualUncutEndRead S side (c side) :=
    supplied_coordinates S side (c side) (d side) (frame side) (hf side) (hd side)
  have htime (side : Bool) :
      ∀ᵐ x ∂ρ side, endTimeProduct K side (endTimeCylinder K side x) = x :=
    (cylinder_tests S side (c side) (hc side)).1
  have htest (side : Bool) (p : P → Prop) :
      (∀ᵐ q ∂μ.restrict (R side), p q) ↔ ∀ᵐ x ∂ρ side, p (endRead side x) :=
    (cylinder_tests S side (c side) (hc side)).2 p
  let good := fun (q : P) (v : Fin 4 → TangentSpace (𝓡 4) q) =>
    (∀ i k, g.tensor q (v i) (v k) = if i = k then 1 else 0) ∧
      0 < ASDGeometry.orientationForm G q v
  have hcore (q : P) : good q (e' q) := by
    have hgram : ∀ i k, g.tensor q (e q i) (e q k) = if i = k then 1 else 0 :=
      (OriginalMetricFrameReadsTheSignedPhysicalHodge.metric_frame_reads_the_signed_physical_hodge
        S q).1
    have hsign :=
      OriginalASDMetricFramePreservesTheTangentOrientationSign.metric_frame_preserves_the_tangent_orientation_sign
        S q
    exact signed_gram_and_orientation (g.tensor q) (ASDGeometry.orientationForm G q)
      (e q) (τ q) hgram hsign.2.1 hsign.2.2
  have hside (side : Bool) (q : R side) : good q.val (frame side q) := by
    obtain ⟨w, rfl⟩ := (c side).surjective q
    have h := selected_frame_geometry S hG side (c side) (frame side) (hf side) w
    exact ⟨h.2,h.1⟩
  obtain ⟨E, hE, hEnds, hBody⟩ :=
    extend_across_two_regions (V := fun q : P => Fin 4 → TangentSpace (𝓡 4) q)
      R hsep e' frame good hcore hside
  refine ⟨E, fun q => (hE q).1, fun q => (hE q).2, hBody, hEnds, hC, hμ,
    hc, htime, htest, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq β k
    rw [hBody q hq]
    exact diagonal_pair_read β.toAlternatingMap (e q) (τ q) k
  · intro side w x
    have hz : z side x = c side w := by
      change c side (endTimeCylinder K side (endTimeProduct K side w)) = c side w
      rw [endTimeCylinder_endTimeProduct]
    have hr : endRead side x = (c side w).val :=
      congrArg (fun q : R side => q.val) hz
    exact ⟨hz,hr,hEnds side (z side x)⟩
  · intro p hb hr
    apply paste_test (V := fun q : P => Fin 4 → TangentSpace (𝓡 4) q)
      μ R C hC hμ e' E hBody p hb
    intro side
    apply (htest side (fun q => p q (E q))).mpr
    filter_upwards [hr side] with x hx
    change p (z side x).val (E (z side x).val)
    rw [hEnds side (z side x)]
    exact hx
  · intro q hq
    rw [hBody q hq]
    constructor
    · simp [e',ε]
    · intro i
      simp only [e',ε,ite_eq_right (Fin.succ_ne_zero i),one_smul]
  · intro F hF hFF
    exact unique_on_partition (V := fun q : P => Fin 4 → TangentSpace (𝓡 4) q)
      R e' frame E F hBody hEnds hF hFF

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
    let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1
    let e' := fun (q : P) (i : Fin 4) => ε q i • e q i
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let ρ := uncutRealTimeProduct K ν
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    ∃ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
      (∀ q i k, g.tensor q (E q i) (E q k) = if i = k then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (E q)) ∧
      (∀ q ∈ C, E q = e' q) ∧
      (∀ side (q : R side), E q.val = frame side q) ∧
      MeasurableSet C ∧
      μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)) ∧
      (∀ side, ActualUncutEndRead S side (c side)) ∧
      (∀ side, ∀ᵐ x ∂ρ side, endTimeProduct K side (endTimeCylinder K side x) = x) ∧
      (∀ side (p : P → Prop),
        (∀ᵐ q ∂μ.restrict (R side), p q) ↔ ∀ᵐ x ∂ρ side, p (endRead side x)) ∧
      (∀ q ∈ C, ∀ (β : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin 6),
        β ![E q (ASDGeometry.pairFirst k), E q (ASDGeometry.pairSecond k)] =
          (if k.val < 3 then τ q else 1) *
            β ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)]) ∧
      (∀ side (w : NativeEndCylinder K side),
        let x := endTimeProduct K side w
        z side x = c side w ∧ endRead side x = (c side w).val ∧
          E (z side x).val = frame side (z side x)) ∧
      (∀ p : ∀ q : P, (Fin 4 → TangentSpace (𝓡 4) q) → Prop,
        (∀ᵐ q ∂μ.restrict C, p q (e' q)) →
        (∀ side, ∀ᵐ x ∂ρ side, p (endRead side x) (frame side (z side x))) →
        ∀ᵐ q ∂μ, p q (E q)) ∧
      (∀ q ∈ C, E q 0 = τ q • e q 0 ∧ ∀ i : Fin 3, E q i.succ = e q i.succ) ∧
      (∀ F : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
        (∀ q ∈ C, F q = e' q) →
        (∀ side (q : R side), F q.val = frame side q) → F = E) := signed_cylinders_determine_the_common_positive_frame_and_its_actual_reads.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedCylindersDetermineTheCommonPositiveFrameAndItsActualReads
