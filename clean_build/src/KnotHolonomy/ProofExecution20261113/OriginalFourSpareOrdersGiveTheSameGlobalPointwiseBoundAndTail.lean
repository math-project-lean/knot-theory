import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalJetNormIsContinuousAndEverySelectedSlotVanishes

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
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open private originalMetricVolume_hasFinitePositiveNeighborhoods from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

namespace KnotHolonomy.ProofExecution20261113.OriginalFourSpareOrdersGiveTheSameGlobalPointwiseBoundAndTail

universe u

/- Only the norm of the physical row is continuous.  The representative
chosen by Lp may have arbitrary values on a null set. -/
private theorem continuous_norm_le_of_read
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    {μ : Measure P} [Measure.IsOpenPosMeasure μ]
    {F : Type*} [NormedAddCommGroup F]
    (w : Lp F ∞ μ) (f : P → F)
    (heq : ⇑w =ᵐ[μ] f)
    (hc : Continuous (fun q => ‖f q‖)) :
    ∀ q : P, ‖f q‖ ≤ ‖w‖ := by
  have hw : ∀ᵐ q ∂μ, ‖w q‖ ≤ ‖w‖ := by
    rw [Lp.norm_def, toReal_eLpNorm]
    exact ae_le_lpNorm_exponent_top (Lp.memLp w)
  have hbound : ∀ᵐ q ∂μ, ‖f q‖ ≤ ‖w‖ := by
    filter_upwards [hw, heq] with q hq h
    rw [← h]
    exact hq
  let U : Set P := {q | ‖w‖ < ‖f q‖}
  have hopen : IsOpen U := isOpen_lt continuous_const hc
  have hnull : μ U = 0 := by
    apply measure_mono_null _ (ae_iff.mp hbound)
    exact fun _ h => not_le.mpr h
  intro q
  exact le_of_not_gt fun h => hopen.measure_ne_zero μ ⟨q, h⟩ hnull

/- The codomain changes with the order. We can sum the real bounds
without identifying any two of the fibers. -/
private theorem simultaneous_pointwise_bound
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    {μ : Measure P} [Measure.IsOpenPosMeasure μ]
    {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)]
    (f : ∀ i, P → F i)
    (hc : ∀ i, Continuous (fun q => ‖f i q‖))
    (hr : ∀ i, ∃ w : Lp (F i) ∞ μ, ⇑w =ᵐ[μ] f i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : ι), ‖f i q‖ ≤ C := by
  classical
  choose w hw using hr
  refine ⟨∑ i, ‖w i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro q i
  have hi : ‖f i q‖ ≤ ‖w i‖ :=
    continuous_norm_le_of_read (w i) (f i) (hw i) (hc i) q
  exact hi.trans (Finset.single_le_sum (f := fun j => ‖w j‖)
    (fun j _ => norm_nonneg (w j)) (Finset.mem_univ i))

/- The *one* witness at order n+4 supplies every slot. The carrier
identity below transports membership only, leaving the jet unchanged. -/
private theorem native_lower_reads :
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
  ∀ (_q₀ : P) (n : ℕ),
    let k := n + 4;
    let F := fun i : ℕ => CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 i;
    ∀ (z : ASDDomains.Sobolev E J S.atlas g μ A D 1 k)
      (row : ∀ i : ℕ, P → F i),
    (∀ i : Fin (k + 1), ⇑(z.val i) =ᵐ[μ] row i.val) →
    ∀ i : Fin (n + 1), ∃ w : Lp (F i.val) ∞ μ, ⇑w =ᵐ[μ] row i.val := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ hGeom q₀ n k F z row hz i
  let X := originalNativeSobolevSubmodule S 1 k
  have hX : (X : Set (ASDDomains.JetSpace μ 1 k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A D 1 k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  let x : X := ⟨z.val, by
    change z.val ∈ (X : Set _)
    rw [hX]
    exact z.property⟩
  have hi : i.val + 4 ≤ k := by unfold k; omega
  let ix : Fin (k + 1) := ⟨i.val, by omega⟩
  obtain ⟨_, _, hslot⟩ :=
    OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
      S hGeom q₀ 1 i.val
  obtain ⟨I, _, hI⟩ := hslot k hi X hX
  have hval : ⇑(I x) =ᵐ[μ] ⇑(z.val ix) := hI x
  exact ⟨I x, hval.trans (hz ix)⟩

/- At order zero the frame sum is the squared norm in the original
coefficient space, with precisely the original physical metric. -/
private theorem unit_zero_norm_sq :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let g := S.metricData.metric
    ∀ (Z : ASDAdjoint.CovariantTensor S.bundle 1) (q : P),
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) Z 0 q‖ ^ 2 =
      ∑ α : Fin 1 → Fin 4, ‖Z q (fun j => CovariantSobolev.metricFrame g q (α j))‖ ^ 2 := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g Z q
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let e := CFCMetricReadout.originalMetricONB g q
  have hjet : CovariantSobolev.jetAt ad g S.nativeAdjoint.val Z 0 q =
      fun v => Z q v := by
    funext v
    simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self]
  have hzero : CovariantSobolev.weightedJet ad g S.nativeAdjoint.val b
      (fun _ => 1) Z 0 q =
      CFCMetricReadout.originalTensorReadout (p := 1) (V := ASDAdjoint.Fiber S.bundle)
        ad g q b (Z q) :=
    (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g S.nativeAdjoint.val b (fun _ => 1) Z 0 q (Z q) hjet).trans (one_smul ℝ _)
  change ‖CovariantSobolev.weightedJet ad g S.nativeAdjoint.val b (fun _ => 1) Z 0 q‖ ^ 2 = _
  rw [hzero]
  refine (CFCMetricReadout.originalTensorReadout_norm_sq
    (p := 1) (V := ASDAdjoint.Fiber S.bundle) ad g q b e (Z q)).trans ?_
  simp [e, CFCMetricReadout.originalMetricONB_full_value, physicalTensor_apply]

private theorem singleton_frame_le
    {V W : Type*} [NormedAddCommGroup W]
    (T : (Fin 1 → V) → W) (frame : Fin 4 → V) (r : ℝ)
    (hr : 0 ≤ r)
    (hsum : r ^ 2 = ∑ α : Fin 1 → Fin 4, ‖T (fun j => frame (α j))‖ ^ 2)
    (i : Fin 4) :
    ‖T ![frame i]‖ ≤ r := by
  classical
  let α : Fin 1 → Fin 4 := fun _ => i
  let f := fun β : Fin 1 → Fin 4 => ‖T (fun j => frame (β j))‖ ^ 2
  have hle : f α ≤ ∑ β, f β :=
    Finset.single_le_sum (f := f) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
  have heq : ![frame i] = fun j => frame (α j) := by
    funext j
    fin_cases j
    rfl
  have hsq : ‖T ![frame i]‖ ^ 2 ≤ r ^ 2 := by
    rw [hsum, heq]
    exact hle
  exact le_of_sq_le_sq hsq hr

theorem four_spare_orders_give_the_same_global_pointwise_bound_and_tail :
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
  ∀ (Z : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    (∀ l : ℕ, 1 ≤ l → ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 l,
      ∀ i : Fin (l + 1), ⇑(z.val i) =ᵐ[μ] row i.val) →
    (∀ j : ℕ, Continuous (fun q => ‖row j q‖)) ∧
    (∀ n : ℕ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin (n + 1)), ‖row i.val q‖ ≤ C) ∧
      ∀ ε : ℝ, 0 < ε →
        let h := fun q : P => actualCompletedHeight disk q.val;
        ∃ H : ℝ, 3 ≤ H ∧
          ∀ q : P, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin 4),
      ‖Z q ![CovariantSobolev.metricFrame g q i]‖ ≤ C := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ hGeom hAdj hTan Z hZ row hrows
  by_cases hp : Nonempty P
  · obtain ⟨q₀⟩ := hp
    obtain ⟨hc, ht⟩ :=
      OriginalThePhysicalJetNormIsContinuousAndEverySelectedSlotVanishes.the_physical_jet_norm_is_continuous_and_every_selected_slot_vanishes
        S hGeom hAdj hTan q₀ Z hZ
    let _ : Measure.IsOpenPosMeasure μ :=
      (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
    have hb (n : ℕ) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin (n + 1)), ‖row i.val q‖ ≤ C := by
      obtain ⟨z, hz⟩ := hrows (n + 4) (by omega)
      have hslot := native_lower_reads S hGeom q₀ n z row hz
      let F := fun i : Fin (n + 1) => CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 i.val
      exact simultaneous_pointwise_bound (μ := μ) (F := F)
        (fun i => row i.val) (fun i => hc i.val) hslot
    refine ⟨hc, fun n => ⟨hb n, ht hrows n⟩, ?_⟩
    obtain ⟨C, hC, hbound⟩ := hb 0
    refine ⟨C, hC, ?_⟩
    intro q i
    have h0 : ‖row 0 q‖ ≤ C := hbound q 0
    exact (singleton_frame_le (fun v => Z q v) (CovariantSobolev.metricFrame g q)
      ‖row 0 q‖ (norm_nonneg _) (unit_zero_norm_sq S Z q) i).trans h0
  · have hempty (q : P) : False := hp ⟨q⟩
    refine ⟨?_, ?_, ⟨0, le_rfl, fun q => (hempty q).elim⟩⟩
    · intro j
      rw [continuous_iff_continuousAt]
      exact fun q => (hempty q).elim
    · intro n
      refine ⟨⟨0, le_rfl, fun q => (hempty q).elim⟩, ?_⟩
      intro ε _ _h
      exact ⟨3, le_rfl, fun q => (hempty q).elim⟩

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
  ∀ (Z : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    (∀ l : ℕ, 1 ≤ l → ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 l,
      ∀ i : Fin (l + 1), ⇑(z.val i) =ᵐ[μ] row i.val) →
    (∀ j : ℕ, Continuous (fun q => ‖row j q‖)) ∧
    (∀ n : ℕ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin (n + 1)), ‖row i.val q‖ ≤ C) ∧
      ∀ ε : ℝ, 0 < ε →
        let h := fun q : P => actualCompletedHeight disk q.val;
        ∃ H : ℝ, 3 ≤ H ∧
          ∀ q : P, H < h q → ∀ i : Fin (n + 1), ‖row i.val q‖ < ε) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin 4),
      ‖Z q ![CovariantSobolev.metricFrame g q i]‖ ≤ C := four_spare_orders_give_the_same_global_pointwise_bound_and_tail.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFourSpareOrdersGiveTheSameGlobalPointwiseBoundAndTail
