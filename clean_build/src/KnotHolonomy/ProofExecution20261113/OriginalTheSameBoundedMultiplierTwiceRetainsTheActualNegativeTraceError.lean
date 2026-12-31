import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualTwoEndSquareCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphSquareCutoffsHaveTheirActualGlobalIMS
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphBodyCutoffsHaveTheirActualCodifferential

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameBoundedMultiplierTwiceRetainsTheActualNegativeTraceError

universe u

open private bounded_graph_cutoff cutoff_trace_commutator_sq_bound from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphSquareCutoffsHaveTheirActualGlobalIMS
open private l2_scalar_multiplier from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphBodyCutoffsHaveTheirActualCodifferential
open private lp_norm_sq_integrable integral_norm_sq_eq_lp_norm_sq signed_pair_expansion_abs_le from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace
open private actual_inverse_tangent_transition_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume

private def expand (v : EuclideanSpace ℝ (Fin 6)) (i j : Fin 4) :=
  ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k

private def residual (d : Fin 4 → ℝ) (v : EuclideanSpace ℝ (Fin 6)) (i : Fin 4) :=
  -(∑ j : Fin 4, d j * expand v j i)

private theorem residual_smul (d : Fin 4 → ℝ)
    (v : EuclideanSpace ℝ (Fin 6)) (t : ℝ) (i : Fin 4) :
    residual d (t • v) i = t * residual d v i := by
  have hPair (j : Fin 4) : expand (t • v) j i = t * expand v j i := by
    unfold expand
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
  unfold residual
  rw [mul_neg, Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => by
    rw [hPair, mul_left_comm])

private theorem residual_sq
    (d : Fin 4 → ℝ) (v : EuclideanSpace ℝ (Fin 6))
    (w : EuclideanSpace ℝ (Fin 4)) (t c : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hd : ∀ j, |d j| ≤ c * t) (hw : ∀ i, w i = residual d v i) :
    ‖w‖ ^ 2 ≤ 24576 * c ^ 2 * ‖t • v‖ ^ 2 := by
  let row := ∑ i : Fin 4, (∑ j : Fin 4, d j * expand v j i) ^ 2
  have hRows : (∑ _l : Fin 3, row) ≤ 24576 * (c * t) ^ 2 * ‖v‖ ^ 2 :=
    cutoff_trace_commutator_sq_bound (fun _ => d) v (expand v) (c * t)
      (mul_nonneg hc ht) (fun _ => hd) (signed_pair_expansion_abs_le v)
  have hRow : 0 ≤ row := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    ‖w‖ ^ 2 = row := by
      simp only [EuclideanSpace.real_norm_sq_eq, hw, residual, neg_sq, row]
    _ ≤ ∑ _l : Fin 3, row :=
      Finset.single_le_sum (f := fun _ : Fin 3 => row) (fun _ _ => hRow)
        (Finset.mem_univ (0 : Fin 3))
    _ ≤ 24576 * (c * t) ^ 2 * ‖v‖ ^ 2 := hRows
    _ = _ := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      ring

section TwoApplications

variable {P X : Type*} [MeasurableSpace P] {μ : Measure P}

private theorem integrated_residual_bound
    (E : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (z z' : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (χ : P → ℝ) (d : P → Fin 4 → ℝ) (c : ℝ)
    (hχ : ∀ q, 0 ≤ χ q) (hc : 0 ≤ c) (hd : ∀ q j, |d q j| ≤ c * χ q)
    (hz : ⇑z' =ᵐ[μ] fun q => χ q • z q)
    (hE : ∀ᵐ q ∂μ, ∀ i, E q i = residual (d q) (z q) i) :
    ‖E‖ ^ 2 ≤ 24576 * c ^ 2 * ‖z'‖ ^ 2 := by
  calc
    ‖E‖ ^ 2 = ∫ q, ‖E q‖ ^ 2 ∂μ := (integral_norm_sq_eq_lp_norm_sq E).symm
    _ ≤ ∫ q, 24576 * c ^ 2 * ‖z' q‖ ^ 2 ∂μ := by
      apply integral_mono_ae (lp_norm_sq_integrable E)
        ((lp_norm_sq_integrable z').const_mul _)
      filter_upwards [hz, hE] with q hq hr
      rw [hq]
      exact residual_sq (d q) (z q) (E q) (χ q) c (hχ q) hc (hd q) hr
    _ = _ := by rw [integral_const_mul, integral_norm_sq_eq_lp_norm_sq]

private theorem twice_on_graph
    (Z : X → Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (δ : X → Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (Cut : X → X) (χ : P → ℝ) (d : P → Fin 4 → ℝ) (c : ℝ)
    (hMeas : Measurable χ) (hRange : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1)
    (hc : 0 ≤ c) (hd : ∀ q j, |d q j| ≤ c * χ q)
    (hZ : ∀ x, ⇑(Z (Cut x)) =ᵐ[μ] fun q => χ q • Z x q)
    (hδ : ∀ x, ∀ᵐ q ∂μ, ∀ i, δ (Cut x) q i =
      χ q * δ x q i + residual (d q) (Z x q) i)
    (x : X) :
    ∃ (h E : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ),
      (⇑h =ᵐ[μ] fun q => χ q • δ x q) ∧ δ (Cut x) = h + E ∧
      (⇑(δ (Cut (Cut x))) =ᵐ[μ] fun q => χ q • (δ (Cut x) q + E q)) ∧
      ‖E‖ ^ 2 ≤ 24576 * c ^ 2 * ‖Z (Cut x)‖ ^ 2 := by
  obtain ⟨T, hT⟩ := l2_scalar_multiplier (V := EuclideanSpace ℝ (Fin 4)) (μ := μ)
    hMeas (fun q => (hRange q).1) (fun q => (hRange q).2)
  let h := T (δ x)
  let E := δ (Cut x) - h
  have hh : ⇑h =ᵐ[μ] fun q => χ q • δ x q := hT (δ x)
  have hE : ∀ᵐ q ∂μ, ∀ i, E q i = residual (d q) (Z x q) i := by
    filter_upwards [Lp.coeFn_sub (δ (Cut x)) h, hh, hδ x] with q hs hq hrow
    intro i
    change (δ (Cut x) - h) q = δ (Cut x) q - h q at hs
    change (δ (Cut x) - h) q i = _
    rw [hs, hq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hrow i]
    ring
  refine ⟨h, E, hh, by unfold E; abel, ?_,
    integrated_residual_bound E (Z x) (Z (Cut x)) χ d c (fun q => (hRange q).1)
      hc hd (hZ x) hE⟩
  filter_upwards [hδ (Cut x), hZ x, hE] with q hrow hz he
  apply PiLp.ext
  intro i
  rw [hrow i, hz, residual_smul, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, he i,
    mul_add]

end TwoApplications

theorem the_same_bounded_multiplier_twice_retains_the_actual_negative_trace_error :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  ∀ δ : X →L[ℝ] H₁,
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
  ∀ (χ : M → ℝ) (c : ℝ),
    let χP := fun q : P => χ q.val;
    let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
    (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP →
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      ContDiffOn ℝ ∞ (χ ∘ ASDGeometry.uniformizingMap G ν chart)
        (ASDGeometry.uniformizingSource G ν chart)) →
    0 ≤ c →
    (∀ (q : P) (j : Fin 4), |dχ q j| ≤ c * χP q) →
    ∀ x : X,
      ∃ (u v : X) (h E : H₁),
        (⇑h =ᵐ[μ] fun q => χP q • δ x q) ∧ δ u = h + E ∧
        (⇑(Z u) =ᵐ[μ] fun q => χP q • Z x q) ∧
        (⇑(Z v) =ᵐ[μ] fun q => χP q • Z u q) ∧
        (⇑(δ v) =ᵐ[μ] fun q => χP q • (δ u q + E q)) ∧
        ‖E‖ ^ 2 ≤ 24576 * c ^ 2 * ‖Z u‖ ^ 2 := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne Core graph X A Z
    hFrames δ hTrace χ c χP dχ hRange hSmooth hCover hc hBound x
  have hMeas (j : Fin 4) : Measurable (fun q : P => dχ q j) := by
    let _ : MeasurableSpace (TangentBundle (𝓡 4) P) := borel _
    let _ : BorelSpace (TangentBundle (𝓡 4) P) := ⟨rfl⟩
    have hFrame : Measurable (fun q : P => (⟨q, e q j⟩ : TangentBundle (𝓡 4) P)) :=
      original_actual_preferred_CFC_metric_frame_measurable g
        (actual_inverse_tangent_transition_measurable S hFrames) j
    let D : TangentBundle (𝓡 4) P → ℝ := fun w =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)
        (tangentMap (𝓡 4) 𝓘(ℝ, ℝ) χP w)).2
    have hD : Continuous D := continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
        (hSmooth.continuous_tangentMap (by simp)))
    exact hD.measurable.comp hFrame
  have hUniform : ∀ᵐ q ∂μ, ∀ j, |dχ q j| ≤ c :=
    Filter.Eventually.of_forall fun q j => (hBound q j).trans
      (mul_le_of_le_one_right hc (hRange q).2)
  obtain ⟨Cut, hZero, hOne, _, _⟩ :=
    bounded_graph_cutoff S χ c hRange hSmooth hCover hc
      (fun j => (hMeas j).aemeasurable) hUniform
  have hRow (y : X) : ∀ᵐ q ∂μ, ∀ i, δ (Cut y) q i =
      χP q * δ y q i + residual (dχ q) (Z y q) i := by
    filter_upwards [hTrace (Cut y), hTrace y, hOne y] with q hCut hOld hJet
    intro i
    rw [hCut i, hOld i]
    have hs : (∑ j : Fin 4, A (Cut y) q (j,j,i)) =
        ∑ j : Fin 4, (χP q * A y q (j,j,i) + dχ q j * expand (Z y q) j i) :=
      Finset.sum_congr rfl fun j _ => hJet (j,j,i)
    rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold residual
    ring
  obtain ⟨h, E, hh, hu, hv, hE⟩ :=
    twice_on_graph Z δ Cut χP dχ c hSmooth.continuous.measurable hRange hc hBound
      hZero hRow x
  exact ⟨Cut x, Cut (Cut x), h, E, hh, hu, hZero x, hZero (Cut x), hv, hE⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  ∀ δ : X →L[ℝ] H₁,
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
  ∀ (χ : M → ℝ) (c : ℝ),
    let χP := fun q : P => χ q.val;
    let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
    (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP →
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      ContDiffOn ℝ ∞ (χ ∘ ASDGeometry.uniformizingMap G ν chart)
        (ASDGeometry.uniformizingSource G ν chart)) →
    0 ≤ c →
    (∀ (q : P) (j : Fin 4), |dχ q j| ≤ c * χP q) →
    ∀ x : X,
      ∃ (u v : X) (h E : H₁),
        (⇑h =ᵐ[μ] fun q => χP q • δ x q) ∧ δ u = h + E ∧
        (⇑(Z u) =ᵐ[μ] fun q => χP q • Z x q) ∧
        (⇑(Z v) =ᵐ[μ] fun q => χP q • Z u q) ∧
        (⇑(δ v) =ᵐ[μ] fun q => χP q • (δ u q + E q)) ∧
        ‖E‖ ^ 2 ≤ 24576 * c ^ 2 * ‖Z u‖ ^ 2 := the_same_bounded_multiplier_twice_retains_the_actual_negative_trace_error.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameBoundedMultiplierTwiceRetainsTheActualNegativeTraceError
