import KnotHolonomy.ProofExecution20261113.OriginalTheChosenPhysicalCorrectionControlsTheZeroSlotWithoutASecondSolve
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTwiceCutPhysicalTestSuppliesTheTwoExactDualPairings

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 32000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBoundedReciprocalGivesTheWeightedChosenScalarCorrection

universe u

/- The smallness test is made on the same zero slot that controls
the trace. In particular there is no cancellation by a possibly
vanishing norm of the first cut. -/
private theorem half_of_trace_control
    {c₀ c z t r : ℝ}
    (hc₀ : 0 < c₀) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hsmall : 24576 * c ^ 2 ≤ c₀ / 4)
    (hslot : Real.sqrt c₀ * z ≤ t)
    (herror : r ^ 2 ≤ 24576 * c ^ 2 * z ^ 2) :
    r ≤ t / 2 := by
  have hsq : r ^ 2 ≤ (t / 2) ^ 2 := by
    calc
      r ^ 2 ≤ 24576 * c ^ 2 * z ^ 2 := herror
      _ ≤ c₀ / 4 * z ^ 2 :=
        mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      _ = (Real.sqrt c₀ * z / 2) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hc₀.le]
        ring
      _ ≤ (t / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hslot (by norm_num)) 2
  exact le_of_sq_le_sq hsq (by positivity)

private theorem scaled_reciprocal_le_one
    {N s : ℝ} (hN : 0 < N) (hs : 0 < s) :
    N * s * (1 + N * s)⁻¹ ≤ 1 := by
  have hpos : 0 < 1 + N * s := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpos, one_mul]
  exact le_add_of_nonneg_left zero_le_one

private theorem scaled_reciprocal_identity
    {N s : ℝ} (hN : 0 < N) :
    N * (1 + N * s)⁻¹ = (N⁻¹ + s)⁻¹ := by
  have hfactor : N⁻¹ + s = (1 + N * s) * N⁻¹ := by
    rw [add_mul, one_mul, mul_comm N s, mul_assoc, mul_inv_cancel₀ hN.ne', mul_one]
  rw [hfactor, mul_inv_rev, inv_inv]

private theorem reciprocal_limit
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      (1 + ((n : ℝ) + 1) * s)⁻¹) atTop (𝓝 s⁻¹) := by
  have hzero : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hadd : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ + s) atTop (𝓝 s) := by
    simpa only [zero_add] using hzero.add_const s
  apply (hadd.inv₀ hs.ne').congr'
  exact Eventually.of_forall fun n =>
    (scaled_reciprocal_identity (N := (n : ℝ) + 1) (s := s) (by positivity)).symm

section Limit

variable {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {μ : Measure P}

/- Scale inside Lp first. This keeps measurability of every term
independent of the representative used to write the cutoff formula. -/
private theorem scale_one_cut
    (φ : P → ℝ) (y h : Lp V 2 μ) (N C : ℝ)
    (hN : 0 < N)
    (hh : ⇑h =ᵐ[μ] fun q => (1 + N * φ q)⁻¹ • y q)
    (hb : N * ‖h‖ ≤ C) :
    ∃ v : Lp V 2 μ,
      (⇑v =ᵐ[μ] fun q => (N * (1 + N * φ q)⁻¹) • y q) ∧
      eLpNorm (⇑v) 2 μ ≤ ENNReal.ofReal C := by
  refine ⟨N • h, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul N h, hh] with q hscale hcut
    change (N • h) q = N • h q at hscale
    rw [hscale, hcut, smul_smul]
  · have hnorm : ‖N • h‖ ≤ C := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
      exact hb
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm

private theorem reciprocal_ae_limit
    (φ : P → ℝ) (y : Lp V 2 μ) (v : ℕ → Lp V 2 μ)
    (hpos : ∀ q, 0 < φ q)
    (hv : ∀ n : ℕ, ⇑(v n) =ᵐ[μ] fun q =>
      (((n : ℝ) + 1) * (1 + ((n : ℝ) + 1) * φ q)⁻¹) • y q) :
    ∀ᵐ q ∂μ, Tendsto (fun n => v n q) atTop (𝓝 ((φ q)⁻¹ • y q)) := by
  have hall : ∀ᵐ q ∂μ, ∀ n : ℕ,
      v n q = (((n : ℝ) + 1) * (1 + ((n : ℝ) + 1) * φ q)⁻¹) • y q :=
    ae_all_iff.mpr hv
  filter_upwards [hall] with q hq
  apply ((reciprocal_limit (hpos q)).smul
    (tendsto_const_nhds (x := y q))).congr'
  exact Eventually.of_forall fun n => (hq n).symm

private theorem reciprocal_fatou
    (φ : P → ℝ) (y : Lp V 2 μ) (C : ℝ)
    (hφ : Measurable φ) (hpos : ∀ q, 0 < φ q)
    (hcuts : ∀ n : ℕ, ∃ h : Lp V 2 μ,
      (⇑h =ᵐ[μ] fun q => (1 + ((n : ℝ) + 1) * φ q)⁻¹ • y q) ∧
      ((n : ℝ) + 1) * ‖h‖ ≤ C) :
    let w := fun q : P => (φ q)⁻¹ • y q
    MemLp w 2 μ ∧ eLpNorm w 2 μ ≤ ENNReal.ofReal C := by
  intro w
  have hscaled (n : ℕ) : ∃ v : Lp V 2 μ,
      (⇑v =ᵐ[μ] fun q =>
        (((n : ℝ) + 1) * (1 + ((n : ℝ) + 1) * φ q)⁻¹) • y q) ∧
      eLpNorm (⇑v) 2 μ ≤ ENNReal.ofReal C := by
    obtain ⟨h, hh, hb⟩ := hcuts n
    exact scale_one_cut φ y h ((n : ℝ) + 1) C (by positivity) hh hb
  choose v hv hb using hscaled
  have hmeas : AEStronglyMeasurable w μ :=
    hφ.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable y)
  have hbound : eLpNorm w 2 μ ≤ ENNReal.ofReal C :=
    Lp.eLpNorm_le_of_ae_tendsto (f := fun n => ⇑(v n)) (u := atTop)
      (Eventually.of_forall hb) (fun n => Lp.aestronglyMeasurable (v n))
      hmeas (reciprocal_ae_limit φ y v hpos hv)
  exact ⟨memLp_iff.mpr (hbound.trans_lt ENNReal.ofReal_lt_top), hbound⟩

end Limit

theorem one_bounded_reciprocal_gives_the_weighted_chosen_scalar_correction :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
    0 < c₀ →
    (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) →
    (∀ f, Tests f (correct f)) →
    (∀ f, correct f ∈ Set.range δ) →
    ∀ (φ : P → ℝ) (χ : ℕ → M → ℝ) (c : ℝ) (f fbar : H₂),
      Measurable φ → (∀ q, 0 < φ q) →
      (⇑f =ᵐ[μ] fun q => φ q • fbar q) →
      0 ≤ c → 24576 * c ^ 2 ≤ c₀ / 4 →
      (∀ n (q : P), χ n q.val = (1 + ((n : ℝ) + 1) * φ q)⁻¹) →
      (∀ n : ℕ,
        let χP := fun q : P => χ n q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP ∧
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ n ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) ∧
        (∀ (q : P) (j : Fin 4), |dχ q j| ≤ c * χP q)) →
      let w := fun q : P => (φ q)⁻¹ • correct f q;
      MemLp w 2 μ ∧ eLpNorm w 2 μ ≤ ENNReal.ofReal (2 * ‖fbar‖ / Real.sqrt c₀) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests δ c₀ correct hδ hc hbound hTests
    hrange φ χ c f fbar hφ hpos hf hc' hsmall hχ hregular
  obtain ⟨x, hx⟩ := hrange f
  obtain ⟨_, hslot, henergy⟩ :=
    OriginalTheChosenPhysicalCorrectionControlsTheZeroSlotWithoutASecondSolve.the_chosen_physical_correction_controls_the_zero_slot_without_a_second_solve
      S hS hFrames δ c₀ correct hδ hc hbound hTests
  apply reciprocal_fatou φ (correct f) (2 * ‖fbar‖ / Real.sqrt c₀) hφ hpos
  intro n
  let N := (n : ℝ) + 1
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨hRange, hSmooth, hLift, hDeriv⟩ := hregular n
  have hscale (q : P) : N * φ q * χ n q.val ≤ 1 := by
    rw [hχ n q]
    exact scaled_reciprocal_le_one hN (hpos q)
  obtain ⟨u, v, h, E, g', hh, hu, herror, htest, hweight, hgnorm⟩ :=
    OriginalTheSameTwiceCutPhysicalTestSuppliesTheTwoExactDualPairings.the_same_twice_cut_physical_test_supplies_the_two_exact_dual_pairings
      S hFrames δ hδ (χ n) c hRange hSmooth hLift hc' hDeriv
      x N φ f fbar hN hφ hpos hscale hf
  have hhalf : ‖E‖ ≤ ‖δ u‖ / 2 :=
    half_of_trace_control hc (norm_nonneg _) (norm_nonneg _) hsmall (hslot u) herror
  rw [hx] at hh htest
  have hscaled : Real.sqrt c₀ * (N * ‖h‖) ≤ 2 * ‖g'‖ :=
    (henergy f u v E h g' N hN hhalf hu htest hweight).2
  refine ⟨h, ?_, ?_⟩
  · filter_upwards [hh] with q hq
    exact hq.trans (congrArg (fun a : ℝ => a • correct f q) (hχ n q))
  · apply (le_div_iff₀ (Real.sqrt_pos.mpr hc)).mpr
    rw [mul_comm _ (Real.sqrt c₀)]
    exact hscaled.trans (mul_le_mul_of_nonneg_left hgnorm (by norm_num))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
    0 < c₀ →
    (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) →
    (∀ f, Tests f (correct f)) →
    (∀ f, correct f ∈ Set.range δ) →
    ∀ (φ : P → ℝ) (χ : ℕ → M → ℝ) (c : ℝ) (f fbar : H₂),
      Measurable φ → (∀ q, 0 < φ q) →
      (⇑f =ᵐ[μ] fun q => φ q • fbar q) →
      0 ≤ c → 24576 * c ^ 2 ≤ c₀ / 4 →
      (∀ n (q : P), χ n q.val = (1 + ((n : ℝ) + 1) * φ q)⁻¹) →
      (∀ n : ℕ,
        let χP := fun q : P => χ n q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP ∧
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ n ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) ∧
        (∀ (q : P) (j : Fin 4), |dχ q j| ≤ c * χP q)) →
      let w := fun q : P => (φ q)⁻¹ • correct f q;
      MemLp w 2 μ ∧ eLpNorm w 2 μ ≤ ENNReal.ofReal (2 * ‖fbar‖ / Real.sqrt c₀) := one_bounded_reciprocal_gives_the_weighted_chosen_scalar_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBoundedReciprocalGivesTheWeightedChosenScalarCorrection
