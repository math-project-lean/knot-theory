import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualCompactBodyEnergy
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualTwoEndSquareCutoffs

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

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactBodyEnergySeparatesTheActualTraceAndZeroSlot

universe u

/-- The height bound is taken on the image of a compact set. The open image
of the strict sublevel on the complement is an ambient neighbourhood, even
though we have no control on height at points of the missing surface. -/
private theorem compactImageInsideBody
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (Q : Set (ASDGeometry.Complement G))
    (hQ : IsCompact Q) :
    ∃ T : ℝ, Subtype.val '' Q ⊆ interior (originalCompletionCompactBody disk T) := by
  let P := ASDGeometry.Complement G
  let M := Completion.Ambient disk
  let ι : P → M := Subtype.val
  have he : Topology.IsOpenEmbedding ι :=
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  let H : P → ℝ := fun q => actualCompletedHeight disk (ι q)
  have hc : Continuous H :=
    (actualCompletedHeight_continuous disk).comp he.continuous
  obtain ⟨b, hb⟩ := hQ.bddAbove_image hc.continuousOn
  let T := max b 0 + 1
  have ht : 0 ≤ T := (le_max_right b 0).trans (le_add_of_nonneg_right zero_le_one)
  have hbT : b < T :=
    (le_max_left b 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  let U := {q : P | H q < T}
  have hu : IsOpen U := isOpen_lt hc continuous_const
  have hsub : Q ⊆ U := by
    intro q hq
    exact lt_of_le_of_lt (hb (mem_image_of_mem H hq)) hbT
  have hbody : ι '' U ⊆ originalCompletionCompactBody disk T := by
    rintro _ ⟨q, hq, rfl⟩
    by_contra hout
    obtain ⟨side, z, hz, heq⟩ :=
      original_completion_outside_compact_body_on_original_open_end G T ht q hout
    change actualCompletedHeight disk q.val < T at hq
    rw [← heq, actualCompletedHeight_openEnd disk side z] at hq
    exact (not_lt_of_ge hz.le) hq
  have hU : ι '' U ⊆ interior (originalCompletionCompactBody disk T) :=
    interior_maximal hbody (he.isOpenMap U hu)
  have hQ' : ι '' Q ⊆ ι '' U := image_mono hsub
  exact ⟨T, hQ'.trans hU⟩

/-- Equality of the contracted rows is an equality in L², with no need
to choose common representatives across the uncountable graph domain. -/
private theorem compareRows
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (a b : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (f g : P → Fin 4 → ℝ)
    (ha : ∀ᵐ q ∂μ, ∀ i, a q i = -f q i)
    (hb : ∀ᵐ q ∂μ, ∀ i, b q i = -g q i) :
    a = b ↔ ∀ᵐ q ∂μ, ∀ i, f q i = g q i := by
  constructor
  · intro hab
    filter_upwards [ha, hb] with q hq hq'
    intro i
    have hneg : -f q i = -g q i := by rw [← hq i, ← hq' i, hab]
    simpa only [neg_neg] using congrArg Neg.neg hneg
  · intro h
    apply Lp.ext
    filter_upwards [ha, hb, h] with q hq hq' he
    apply PiLp.ext
    intro i
    rw [hq i, hq' i, he i]

private theorem compareZeroRow
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (a : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (f : P → Fin 4 → ℝ)
    (ha : ∀ᵐ q ∂μ, ∀ i, a q i = -f q i) :
    a = 0 ↔ ∀ᵐ q ∂μ, ∀ i, f q i = 0 := by
  refine compareRows μ a 0 f (fun _ _ => 0) ha ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 μ] with q hq
  change (0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) q = 0 at hq
  intro i
  rw [hq, PiLp.zero_apply, neg_zero]

/-- Pass from zero local energies to equality in the ambient L² space.
Only the selected countable family enters the intersection of full
measure sets. -/
private theorem vanishFromCompactEnergy
    {P V : Type*} [TopologicalSpace P] [T2Space P]
    [LocallyCompactSpace P] [SigmaCompactSpace P]
    [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup V]
    (μ : Measure P) (a : Lp V 2 μ)
    (h : ∀ Q : Set P, IsCompact Q → (∫ q in Q, ‖a q‖ ^ 2 ∂μ) ≤ 0) :
    a = 0 := by
  let D := CompactExhaustion.choice P
  have hint : Integrable (fun q => ‖a q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)
  have hpiece (n : ℕ) : ∀ᵐ q ∂μ, q ∈ D n → a q = 0 := by
    have hc := D.isCompact n
    have hm : MeasurableSet (D n) := hc.isClosed.measurableSet
    have hz : (∫ q in D n, ‖a q‖ ^ 2 ∂μ) = 0 :=
      le_antisymm (h (D n) hc) (integral_nonneg fun q => sq_nonneg ‖a q‖)
    have hi : Integrable (fun q => ‖a q‖ ^ 2) (μ.restrict (D n)) :=
      hint.integrableOn
    have hae := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg ‖a q‖) hi).mp hz
    refine (ae_restrict_iff' hm).mp ?_
    filter_upwards [hae] with q hq
    change ‖a q‖ ^ 2 = 0 at hq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)
  have hall : ∀ᵐ q ∂μ, ∀ n : ℕ, q ∈ D n → a q = 0 :=
    ae_all_iff.mpr hpiece
  apply Lp.ext
  filter_upwards [hall, Lp.coeFn_zero V 2 μ] with q hq hzero
  obtain ⟨n, hn⟩ := D.exists_mem q
  exact (hq n hn).trans hzero.symm

/-- Convergence of the two right hand slots implies strong convergence
of the first derivatives on any fixed compact set. This uses the L²
difference, so a representative of subtraction must be read a.e. -/
private theorem localEnergyLimit
    {P V E F : Type*} [MeasurableSpace P] [NormedAddCommGroup V]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ : Measure P) (Q : Set P) (a : ℕ → Lp V 2 μ) (a₀ : Lp V 2 μ)
    (d : ℕ → E) (d₀ : E) (z : ℕ → F) (z₀ : F) (C : ℝ)
    (hd : Tendsto d atTop (𝓝 d₀)) (hz : Tendsto z atTop (𝓝 z₀))
    (hb : ∀ n, (∫ q in Q, ‖(a n - a₀) q‖ ^ 2 ∂μ) ≤
      C * (‖d n - d₀‖ ^ 2 + ‖z n - z₀‖ ^ 2)) :
    Tendsto (fun n => ∫ q in Q, ‖a n q - a₀ q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hd' : Tendsto (fun n => ‖d n - d₀‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hd.sub (tendsto_const_nhds (x := d₀))).norm.pow 2
  have hz' : Tendsto (fun n => ‖z n - z₀‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hz.sub (tendsto_const_nhds (x := z₀))).norm.pow 2
  have hlim : Tendsto (fun n => C * (‖d n - d₀‖ ^ 2 + ‖z n - z₀‖ ^ 2))
      atTop (𝓝 0) := by
    simpa using (hd'.add hz').const_mul C
  have hnonneg (n : ℕ) : 0 ≤ ∫ q in Q, ‖a n q - a₀ q‖ ^ 2 ∂μ :=
    integral_nonneg fun q => sq_nonneg ‖a n q - a₀ q‖
  refine squeeze_zero hnonneg ?_ hlim
  intro n
  refine le_trans (le_of_eq ?_) (hb n)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (a n) a₀)] with q hq
  change (a n - a₀) q = a n q - a₀ q at hq
  rw [hq]

/-- A single global codifferential works simultaneously on all compact
pieces. The constants need not remain bounded along the exhaustion. -/
theorem compactBodyEnergySeparatesTheActualTraceAndZeroSlot :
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
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let V₁ := EuclideanSpace ℝ (Fin 4);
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
  let Z := fun (x : X) => (WithLp.ofLp x.val).1;
  let A := fun (x : X) => (WithLp.ofLp x.val).2;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  (∀ x : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x q (k,k,i)) = 0) →
    Z x = 0 → A x = 0 ∧ x = 0) ∧
  (∀ x y : X, (∀ᵐ q ∂μ, ∀ i : Fin 4,
    (∑ k : Fin 4, A (x - y) q (k,k,i)) = 0) →
    Z x = Z y → A x = A y ∧ x = y) ∧
  (∀ x y : X, (∀ᵐ q ∂μ, ∀ i : Fin 4,
    (∑ k : Fin 4, A x q (k,k,i)) = ∑ k : Fin 4, A y q (k,k,i)) →
    Z x = Z y → A x = A y ∧ x = y) ∧
  ∃ δ : X →L[ℝ] H₁,
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    (∀ x : X, δ x = 0 ↔ ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x q (k,k,i)) = 0) ∧
    (∀ x y : X, δ x = δ y ↔ ∀ᵐ q ∂μ, ∀ i : Fin 4,
      (∑ k : Fin 4, A x q (k,k,i)) = ∑ k : Fin 4, A y q (k,k,i)) ∧
    (∀ x y : X, x = y ↔ δ x = δ y ∧ Z x = Z y) ∧
    (∀ Q : Set P, IsCompact Q → ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      (∫ q in Q, ‖A x q‖ ^ 2 ∂μ) ≤ C * (‖δ x‖ ^ 2 + ‖Z x‖ ^ 2)) ∧
    ∀ (Q : Set P), IsCompact Q → ∀ (f : ℕ → X) (x : X),
      Tendsto (fun n => δ (f n)) atTop (𝓝 (δ x)) →
      Tendsto (fun n => Z (f n)) atTop (𝓝 (Z x)) →
      Tendsto (fun n => ∫ q in Q, ‖A (f n) q - A x q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne
    Core graph X Z A hGeom hFrames
  let _ := G.ambientSecondCountable
  let _ : BorelSpace P := ⟨rfl⟩
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  let _ : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  let ι : P → M := Subtype.val
  have he : Topology.IsOpenEmbedding ι :=
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  let row (x : X) (q : P) (i : Fin 4) := ∑ k : Fin 4, A x q (k,k,i)
  obtain ⟨δ, hδ, hNorm, _⟩ :=
    OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace.the_same_original_scalar_native_graph_cutoff_energy_uses_its_actual_trace S
  have hzero (x : X) : δ x = 0 ↔ ∀ᵐ q ∂μ, ∀ i, row x q i = 0 :=
    compareZeroRow μ (δ x) (row x) (hδ x)
  have heq (x y : X) : δ x = δ y ↔ ∀ᵐ q ∂μ, ∀ i, row x q i = row y q i :=
    compareRows μ (δ x) (δ y) (row x) (row y) (hδ x) (hδ y)
  have hlocal (Q : Set P) (hQ : IsCompact Q) :
      ∃ C : ℝ, 0 < C ∧ ∀ x : X,
        (∫ q in Q, ‖A x q‖ ^ 2 ∂μ) ≤ C * (‖δ x‖ ^ 2 + ‖Z x‖ ^ 2) := by
    obtain ⟨T, hT⟩ := compactImageInsideBody G Q hQ
    obtain ⟨L, C, d, _, _, _, hc, hd, hbound⟩ :=
      OriginalScalarNativeGraphHasItsActualCompactBodyEnergy.the_same_original_scalar_native_graph_has_its_actual_compact_body_energy
        S hGeom hFrames T (ι '' Q) (hQ.image he.continuous) hT
    refine ⟨C, hc, ?_⟩
    intro x
    have hsame : d x = δ x :=
      (compareRows μ (d x) (δ x) (row x) (row x) (hd x) (hδ x)).mpr
        (Eventually.of_forall fun _ _ => rfl)
    have hpre : {q : P | q.val ∈ ι '' Q} = Q :=
      Set.preimage_image_eq Q he.injective
    have hZint : Integrable (fun q => ‖Z x q‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (Z x))).mp
        (Lp.memLp (Z x))
    have hsmall :
        (∫ q in {q : P | q.val ∈ L}, ‖Z x q‖ ^ 2 ∂μ) ≤ ‖Z x‖ ^ 2 := by
      rw [← (hNorm x).1]
      exact setIntegral_le_integral hZint (ae_of_all _ fun q => sq_nonneg ‖Z x q‖)
    have hb := hbound x
    rw [hpre, hsame] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hc.le)
  have hvanish (x : X) (ht : ∀ᵐ q ∂μ, ∀ i, row x q i = 0)
      (hz : Z x = 0) : A x = 0 ∧ x = 0 := by
    have hd := (hzero x).mpr ht
    have ha : A x = 0 := by
      apply vanishFromCompactEnergy μ (A x)
      intro Q hQ
      obtain ⟨C, _, hc⟩ := hlocal Q hQ
      have hb := hc x
      simpa only [hd, hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
        zero_add, mul_zero] using hb
    refine ⟨ha, ?_⟩
    apply Subtype.ext
    have hp : WithLp.ofLp x.val = WithLp.ofLp (0 : X).val := Prod.ext hz ha
    exact congrArg (WithLp.toLp 2) hp
  have hdiff (x y : X) (ht : ∀ᵐ q ∂μ, ∀ i, row (x - y) q i = 0)
      (hz : Z x = Z y) : A x = A y ∧ x = y := by
    have hZsub : Z (x - y) = Z x - Z y := rfl
    have hAsub : A (x - y) = A x - A y := rfl
    have hz' : Z (x - y) = 0 := hZsub.trans (sub_eq_zero.mpr hz)
    obtain ⟨ha, hxy⟩ := hvanish (x - y) ht hz'
    exact ⟨sub_eq_zero.mp (hAsub.symm.trans ha), sub_eq_zero.mp hxy⟩
  have hpair (x y : X) (hd : δ x = δ y) (hz : Z x = Z y) :
      A x = A y ∧ x = y := by
    have hd' : δ (x - y) = 0 := by rw [map_sub, sub_eq_zero.mpr hd]
    exact hdiff x y ((hzero (x - y)).mp hd') hz
  refine ⟨hvanish, hdiff, ?_, δ, hδ, hzero, heq, ?_, hlocal, ?_⟩
  · intro x y ht hz
    exact hpair x y ((heq x y).mpr ht) hz
  · intro x y
    exact ⟨fun h => ⟨congrArg δ h, congrArg Z h⟩, fun h => (hpair x y h.1 h.2).2⟩
  · intro Q hQ f x hd hz
    obtain ⟨C, _, hc⟩ := hlocal Q hQ
    apply localEnergyLimit μ Q (fun n => A (f n)) (A x)
      (fun n => δ (f n)) (δ x) (fun n => Z (f n)) (Z x) C hd hz
    intro n
    have hb := hc (f n - x)
    rw [map_sub] at hb
    have hA : A (f n - x) = A (f n) - A x := rfl
    have hZ : Z (f n - x) = Z (f n) - Z x := rfl
    rw [hA, hZ] at hb
    exact hb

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
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let V₁ := EuclideanSpace ℝ (Fin 4);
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
  let Z := fun (x : X) => (WithLp.ofLp x.val).1;
  let A := fun (x : X) => (WithLp.ofLp x.val).2;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  (∀ x : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x q (k,k,i)) = 0) →
    Z x = 0 → A x = 0 ∧ x = 0) ∧
  (∀ x y : X, (∀ᵐ q ∂μ, ∀ i : Fin 4,
    (∑ k : Fin 4, A (x - y) q (k,k,i)) = 0) →
    Z x = Z y → A x = A y ∧ x = y) ∧
  (∀ x y : X, (∀ᵐ q ∂μ, ∀ i : Fin 4,
    (∑ k : Fin 4, A x q (k,k,i)) = ∑ k : Fin 4, A y q (k,k,i)) →
    Z x = Z y → A x = A y ∧ x = y) ∧
  ∃ δ : X →L[ℝ] H₁,
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    (∀ x : X, δ x = 0 ↔ ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x q (k,k,i)) = 0) ∧
    (∀ x y : X, δ x = δ y ↔ ∀ᵐ q ∂μ, ∀ i : Fin 4,
      (∑ k : Fin 4, A x q (k,k,i)) = ∑ k : Fin 4, A y q (k,k,i)) ∧
    (∀ x y : X, x = y ↔ δ x = δ y ∧ Z x = Z y) ∧
    (∀ Q : Set P, IsCompact Q → ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      (∫ q in Q, ‖A x q‖ ^ 2 ∂μ) ≤ C * (‖δ x‖ ^ 2 + ‖Z x‖ ^ 2)) ∧
    ∀ (Q : Set P), IsCompact Q → ∀ (f : ℕ → X) (x : X),
      Tendsto (fun n => δ (f n)) atTop (𝓝 (δ x)) →
      Tendsto (fun n => Z (f n)) atTop (𝓝 (Z x)) →
      Tendsto (fun n => ∫ q in Q, ‖A (f n) q - A x q‖ ^ 2 ∂μ) atTop (𝓝 0) := compactBodyEnergySeparatesTheActualTraceAndZeroSlot.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCompactBodyEnergySeparatesTheActualTraceAndZeroSlot
