import KnotHolonomy.ProofExecution20261113.OriginalOneCompactCoreMakesEveryLowerActualSlotUniformlySmallOffIt

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 30000000

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameHighPhysicalValueIsUniformlySmallBeyondOneHeight

universe u

private theorem strict_tail_on_open
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    {μ : Measure P} {h : P → ℝ} (hc : Continuous h)
    {H ε : ℝ} (hε : 0 < ε)
    (f : P → ℝ) (hn : ∀ p, 0 ≤ f p)
    (hae : ∀ᵐ p ∂μ, H < h p → f p < ε / 2)
    (U : Set P) (hu : IsOpen U)
    (hpos : ∀ O : Set P, IsOpen O → O.Nonempty → O ⊆ U → μ O ≠ 0)
    (hf : ContinuousOn (fun p => f p ^ 2) U)
    (q : P) (hqu : q ∈ U) (hq : H < h q) :
    f q < ε := by
  by_contra! hbad
  have he : 0 < ε / 2 := half_pos hε
  have hgap : (ε / 2) ^ 2 < f q ^ 2 :=
    (sq_lt_sq₀ he.le (hn q)).2 ((half_lt_self hε).trans_le hbad)
  have hsq : ContinuousAt (fun p => f p ^ 2) q :=
    (hf q hqu).continuousAt (hu.mem_nhds hqu)
  have hnear : {p | (ε / 2) ^ 2 < f p ^ 2} ∈ 𝓝 q :=
    hsq.preimage_mem_nhds (Ioi_mem_nhds hgap)
  have hhigh : {p | H < h p} ∈ 𝓝 q :=
    (hc.continuousAt (x := q)).preimage_mem_nhds (Ioi_mem_nhds hq)
  obtain ⟨O, hsub, ho, hqo⟩ :=
    mem_nhds_iff.mp (inter_mem (hu.mem_nhds hqu) (inter_mem hhigh hnear))
  have hμ : μ O ≠ 0 := hpos O ho ⟨q, hqo⟩ (fun _ hp => (hsub hp).1)
  obtain ⟨p, hp, hpbound⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hμ (ae_restrict_of_ae hae)
  have hsmall := hpbound (hsub hp).2.1
  have hs : f p ^ 2 < (ε / 2) ^ 2 :=
    (sq_lt_sq₀ (hn p) he.le).2 hsmall
  exact hs.not_ge (le_of_lt (hsub hp).2.2)

theorem the_same_high_physical_value_is_uniformly_small_beyond_one_height :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (Z : ASDAdjoint.CovariantTensor E 1),
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    (∀ l : ℕ, 1 ≤ l → ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 l,
      ∀ i : Fin (l + 1), ⇑(z.val i) =ᵐ[μ] row i.val) →
    ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      let h := fun q : P => actualCompletedHeight disk q.val;
      ∃ H : ℝ, 3 ≤ H ∧
        (∀ᵐ q ∂μ, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε) ∧
        (∀ U : Set P, IsOpen U →
          (∀ O : Set P, IsOpen O → O.Nonempty → O ⊆ U → μ O ≠ 0) →
          (∀ i : Fin (n + 1), ContinuousOn (fun q => ‖row i.val q‖ ^ 2) U) →
          ∀ q ∈ U, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ hGeom hAdj hTan q₀ Z row hrows n ε hε h
  let k := n + 4
  obtain ⟨z, hz⟩ := hrows k (by unfold k; omega)
  let X := originalNativeSobolevSubmodule S 1 k
  have hX : (X : Set (ASDDomains.JetSpace μ 1 k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A D 1 k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  let x : X := ⟨z.val, by
    change z.val ∈ (X : Set _)
    rw [hX]
    exact z.property⟩
  obtain ⟨_v, _b, Q, _, hQ, htail⟩ :=
    OriginalOneCompactCoreMakesEveryLowerActualSlotUniformlySmallOffIt.one_compact_core_makes_every_lower_actual_slot_uniformly_small_off_it
      S hGeom hAdj hTan q₀ n k le_rfl x (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ :=
    hQ.bddAbove_image (actualCompletedHeight_continuous disk).continuousOn
  let H := max 3 B
  have hout (q : P) (hq : H < h q) : q.val ∉ Q := by
    intro hmem
    have hb : h q ≤ B := hB (Set.mem_image_of_mem _ hmem)
    exact hq.not_ge (hb.trans (le_max_right _ _))
  have hslot (i : Fin (n + 1)) :
      ∀ᵐ q ∂μ, H < h q → ‖row i.val q‖ < ε / 2 := by
    let ix : Fin (k + 1) := ⟨i.val, by unfold k; omega⟩
    have heq : ⇑(x.val ix) =ᵐ[μ] row i.val := hz ix
    have ht : ∀ᵐ q ∂μ, q.val ∉ Q → ‖x.val ix q‖ < ε / 2 :=
      (htail i).2
    filter_upwards [heq, ht] with q he htq
    intro hq
    rw [← he]
    exact htq (hout q hq)
  refine ⟨H, le_max_left _ _, ?_, ?_⟩
  · have hall : ∀ᵐ q ∂μ, ∀ i : Fin (n + 1),
        H < h q → ‖row i.val q‖ < ε / 2 :=
      ae_all_iff.mpr hslot
    filter_upwards [hall] with q hq
    exact fun hhigh i => (hq i hhigh).trans (half_lt_self hε)
  · intro U hU hpos hcont q hqu hq i
    have hc : Continuous h :=
      (actualCompletedHeight_continuous disk).comp continuous_subtype_val
    exact strict_tail_on_open hc hε (fun p => ‖row i.val p‖)
      (fun _ => norm_nonneg _) (hslot i) U hU hpos (hcont i) q hqu hq

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (Z : ASDAdjoint.CovariantTensor E 1),
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    (∀ l : ℕ, 1 ≤ l → ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 l,
      ∀ i : Fin (l + 1), ⇑(z.val i) =ᵐ[μ] row i.val) →
    ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      let h := fun q : P => actualCompletedHeight disk q.val;
      ∃ H : ℝ, 3 ≤ H ∧
        (∀ᵐ q ∂μ, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε) ∧
        (∀ U : Set P, IsOpen U →
          (∀ O : Set P, IsOpen O → O.Nonempty → O ⊆ U → μ O ≠ 0) →
          (∀ i : Fin (n + 1), ContinuousOn (fun q => ‖row i.val q‖ ^ 2) U) →
          ∀ q ∈ U, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε) := the_same_high_physical_value_is_uniformly_small_beyond_one_height.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameHighPhysicalValueIsUniformlySmallBeyondOneHeight
