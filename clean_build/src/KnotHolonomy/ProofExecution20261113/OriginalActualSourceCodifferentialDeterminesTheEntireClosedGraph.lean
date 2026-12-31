import KnotHolonomy.ProofExecution20261113.OriginalCompactBodyEnergySeparatesTheActualTraceAndZeroSlot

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

namespace KnotHolonomy.ProofExecution20261113.OriginalActualSourceCodifferentialDeterminesTheEntireClosedGraph

universe u

/-- Pointwise identification of the output is enough for uniqueness as
a continuous linear map. The null set may depend on the input. -/
private theorem outputUnique
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure P) (L D : E →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (f : E → P → Fin 4 → ℝ)
    (hl : ∀ a, ∀ᵐ q ∂μ, ∀ i, L a q i = f a q i)
    (hd : ∀ a, ∀ᵐ q ∂μ, ∀ i, D a q i = f a q i) :
    L = D := by
  apply ContinuousLinearMap.ext
  intro a
  apply Lp.ext
  filter_upwards [hl a, hd a] with q hq hq'
  apply PiLp.ext
  intro i
  exact (hq i).trans (hq' i).symm

/-- Read positive contraction from the negative codifferential. -/
private theorem positiveRow
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (d : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (f : P → Fin 4 → ℝ)
    (hd : ∀ᵐ q ∂μ, ∀ i, d q i = -f q i) :
    ∀ᵐ q ∂μ, ∀ i, (-d) q i = f q i := by
  filter_upwards [Lp.coeFn_neg d, hd] with q hneg hq
  change (-d) q = -(d q) at hneg
  intro i
  rw [hneg, PiLp.neg_apply, hq i, neg_neg]

/-- The coefficient test also recognizes linear combinations of graph
vectors. The computation is performed on the output, where additivity
of representatives holds almost everywhere. -/
private theorem rowCombination
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure P) (T : E →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (f : E → P → Fin 4 → ℝ)
    (ht : ∀ a, ∀ᵐ q ∂μ, ∀ i, T a q i = f a q i)
    (he : ∀ a b, (∀ᵐ q ∂μ, ∀ i, f a q i = f b q i) ↔ a = b)
    (a b c : E) (r s : ℝ) :
    (∀ᵐ q ∂μ, ∀ i, f c q i = r * f a q i + s * f b q i) ↔
      c = r • a + s • b := by
  have hsum : ∀ᵐ q ∂μ, ∀ i,
      f (r • a + s • b) q i = r * f a q i + s * f b q i := by
    have hlin := ht (r • a + s • b)
    rw [map_add, map_smul, map_smul] at hlin
    filter_upwards [hlin, ht a, ht b, Lp.coeFn_add (r • T a) (s • T b),
      Lp.coeFn_smul r (T a), Lp.coeFn_smul s (T b)] with q hq ha hb hadd hr hs
    change (r • T a + s • T b) q = (r • T a) q + (s • T b) q at hadd
    change (r • T a) q = r • T a q at hr
    change (s • T b) q = s • T b q at hs
    intro i
    rw [← hq i, hadd, hr, hs, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      ha i, hb i, smul_eq_mul, smul_eq_mul]
  constructor
  · intro h
    apply (he c (r • a + s • b)).mp
    filter_upwards [h, hsum] with q hq hs
    exact fun i => (hq i).trans (hs i).symm
  · intro hc
    rw [hc]
    exact hsum

/-- Reconstruction takes values only on the algebraic range. Neither
surjectivity onto all one-forms nor continuity of an inverse is needed. -/
private theorem reconstructOnRange
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E →L[ℝ] F) (hi : Injective D) :
    (∃ R : E ≃ₗ[ℝ] LinearMap.range D.toLinearMap,
      (∀ a : E, (R a).val = D a) ∧
      (∀ b : LinearMap.range D.toLinearMap, D (R.symm b) = b.val) ∧
      ∀ (a : E) (b : LinearMap.range D.toLinearMap), D a = b.val ↔ a = R.symm b) ∧
    (∀ b : F, b ∈ LinearMap.range D.toLinearMap ↔ ∃! a : E, D a = b) := by
  let R : E ≃ₗ[ℝ] LinearMap.range D.toLinearMap :=
    LinearEquiv.ofInjective D.toLinearMap hi
  have hright (b : LinearMap.range D.toLinearMap) : D (R.symm b) = b.val :=
    congrArg Subtype.val (R.apply_symm_apply b)
  constructor
  · refine ⟨R, fun _ => rfl, hright, ?_⟩
    intro a b
    constructor
    · exact fun h => hi (h.trans (hright b).symm)
    · intro h
      rw [h, hright]
  · intro b
    constructor
    · intro hb
      let y : LinearMap.range D.toLinearMap := ⟨b, hb⟩
      exact ⟨R.symm y, hright y, fun _ h => hi (h.trans (hright y).symm)⟩
    · rintro ⟨a, ha, _⟩
      exact ⟨a, ha⟩

/-- On the actual graph the zero-slot test is necessary and sufficient
for the full set of trace and codifferential conclusions. -/
theorem actualSourceCodifferentialDeterminesTheEntireClosedGraph :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions),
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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let row := fun (a : X) (q : P) (i : Fin 4) => ∑ k : Fin 4, A a q (k,k,i);
  (∀ a : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A a q (k,k,i)) = 0) → Z a = 0) ↔
  (∀ a : X, (∀ᵐ q ∂μ, ∀ i, row a q i = 0) ↔ a = 0) ∧
  (∀ a b : X, (∀ᵐ q ∂μ, ∀ i, row (a - b) q i = 0) ↔ a = b) ∧
  (∀ a b : X, (∀ᵐ q ∂μ, ∀ i, row a q i = row b q i) ↔ a = b) ∧
  (∀ a b c : X, ∀ r s : ℝ,
    (∀ᵐ q ∂μ, ∀ i, row c q i = r * row a q i + s * row b q i) ↔
      c = r • a + s • b) ∧
  ∃ (Tr δ : X →L[ℝ] H₁),
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i, Tr a q i = row a q i) ∧
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i, δ a q i = -row a q i) ∧
    δ = -Tr ∧
    (∀ L : X →L[ℝ] H₁, (∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i = row a q i) → L = Tr) ∧
    (∀ L : X →L[ℝ] H₁, (∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i = -row a q i) → L = δ) ∧
    Injective Tr ∧ Injective δ ∧
    LinearMap.ker Tr.toLinearMap = ⊥ ∧ LinearMap.ker δ.toLinearMap = ⊥ ∧
    (∀ a : X, Tr a = 0 ↔ a = 0) ∧ (∀ a : X, δ a = 0 ↔ a = 0) ∧
    (∀ a b : X, Tr a = Tr b ↔ a = b) ∧ (∀ a b : X, δ a = δ b ↔ a = b) ∧
    (∀ a b : X, Tr a = Tr b ↔ δ a = δ b) ∧
    (∀ a b : X, δ a = δ b ↔ ∀ᵐ q ∂μ, ∀ i, row a q i = row b q i) ∧
    (∀ a b : X, δ a = δ b ↔ A a = A b) ∧
    (∀ a : X, δ a = 0 → Z a = 0 ∧ A a = 0 ∧ a = 0) ∧
    (∀ L : X →L[ℝ] H₁, (∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i = -row a q i) →
      Injective L ∧ LinearMap.ker L.toLinearMap = ⊥ ∧ (∀ a : X, L a = 0 → a = 0)) ∧
    (∃ R : X ≃ₗ[ℝ] LinearMap.range δ.toLinearMap,
      (∀ a : X, (R a).val = δ a) ∧
      (∀ b : LinearMap.range δ.toLinearMap, δ (R.symm b) = b.val) ∧
      ∀ (a : X) (b : LinearMap.range δ.toLinearMap), δ a = b.val ↔ a = R.symm b) ∧
    (∀ b : H₁, b ∈ LinearMap.range δ.toLinearMap ↔ ∃! a : X, δ a = b) ∧
    (∀ Q : Set P, IsCompact Q → ∃ C : ℝ, 0 < C ∧ ∀ a b : X,
      (∫ q in Q, ‖A (a - b) q‖ ^ 2 ∂μ) ≤
        C * (‖δ a - δ b‖ ^ 2 + ‖Z a - Z b‖ ^ 2)) ∧
    ∀ (Q : Set P), IsCompact Q → ∀ (f : ℕ → X) (a : X),
      Tendsto (fun n => Tr (f n)) atTop (𝓝 (Tr a)) →
      Tendsto (fun n => Z (f n)) atTop (𝓝 (Z a)) →
      Tendsto (fun n => ∫ q in Q, ‖A (f n) q - A a q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames row
  refine Iff.intro ?_ (by
    intro hall a ha
    have hzero : a = 0 := (hall.1 a).mp ha
    exact (congrArg Z hzero).trans (show Z 0 = 0 from rfl))
  intro hZzero
  obtain ⟨hvanish, _, _, δ, hδ, hδzero, hδeq, _, hlocal, hlimit⟩ :=
    OriginalCompactBodyEnergySeparatesTheActualTraceAndZeroSlot.compactBodyEnergySeparatesTheActualTraceAndZeroSlot
      S hS hFrames
  have hslots (a : X) (ha : δ a = 0) : Z a = 0 ∧ A a = 0 ∧ a = 0 := by
    have ht := (hδzero a).mp ha
    have hz := hZzero a ht
    exact ⟨hz, hvanish a ht hz⟩
  have htest (a b : X) : (∀ᵐ q ∂μ, ∀ i, row a q i = row b q i) ↔ a = b := by
    constructor
    · intro h
      have hd : δ (a - b) = 0 := by
        rw [map_sub, sub_eq_zero.mpr ((hδeq a b).mpr h)]
      exact sub_eq_zero.mp (hslots (a - b) hd).2.2
    · intro h
      rw [h]
      exact Eventually.of_forall fun _ _ => rfl
  have htest0 (a : X) : (∀ᵐ q ∂μ, ∀ i, row a q i = 0) ↔ a = 0 := by
    constructor
    · intro h
      exact (hvanish a h (hZzero a h)).2
    · intro h
      apply (hδzero a).mp
      rw [h, map_zero]
  have htestDiff (a b : X) : (∀ᵐ q ∂μ, ∀ i, row (a - b) q i = 0) ↔ a = b := by
    constructor
    · intro h
      exact sub_eq_zero.mp ((htest0 (a - b)).mp h)
    · intro h
      exact (htest0 (a - b)).mpr (sub_eq_zero.mpr h)
  have hAinj (a b : X) (hab : A a = A b) : a = b := by
    apply (htest a b).mp
    refine Eventually.of_forall ?_
    intro q i
    unfold row
    rw [hab]
  have hdinj : Injective δ :=
    fun a b h => (htest a b).mp ((hδeq a b).mp h)
  let Tr : X →L[ℝ] H₁ := -δ
  have htr (a : X) : ∀ᵐ q ∂μ, ∀ i, Tr a q i = row a q i :=
    positiveRow μ (δ a) (row a) (hδ a)
  have htinj : Injective Tr := by
    intro a b h
    change -(δ a) = -(δ b) at h
    apply hdinj
    simpa only [neg_neg] using congrArg Neg.neg h
  have htr0 (a : X) : Tr a = 0 ↔ a = 0 :=
    ⟨fun h => htinj (h.trans (map_zero Tr).symm), fun h => (congrArg Tr h).trans (map_zero Tr)⟩
  have hd0 (a : X) : δ a = 0 ↔ a = 0 :=
    ⟨fun h => (hslots a h).2.2, fun h => (congrArg δ h).trans (map_zero δ)⟩
  have htrU (L : X →L[ℝ] H₁) (h : ∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i = row a q i) :
      L = Tr := outputUnique μ L Tr row h htr
  have hdU (L : X →L[ℝ] H₁) (h : ∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i = -row a q i) :
      L = δ := outputUnique μ L δ (fun a q i => -row a q i) h hδ
  have hker : LinearMap.ker δ.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hdinj
  have htker : LinearMap.ker Tr.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr htinj
  obtain ⟨hrec, hrange⟩ := reconstructOnRange δ hdinj
  refine ⟨htest0, htestDiff, htest, rowCombination μ Tr row htr htest, Tr, δ,
    htr, hδ, (neg_neg δ).symm, htrU, hdU, htinj, hdinj, htker, hker, htr0, hd0,
    fun _ _ => htinj.eq_iff, fun _ _ => hdinj.eq_iff, ?_, hδeq, ?_, hslots,
    ?_, hrec, hrange, ?_, ?_⟩
  · intro a b
    exact ⟨fun h => congrArg δ (htinj h), fun h => congrArg Tr (hdinj h)⟩
  · intro a b
    exact ⟨fun h => congrArg A (hdinj h), fun h => congrArg δ (hAinj a b h)⟩
  · intro L hL
    rw [hdU L hL]
    exact ⟨hdinj, hker, fun a => (hd0 a).mp⟩
  · intro Q hQ
    obtain ⟨C, hc, hb⟩ := hlocal Q hQ
    refine ⟨C, hc, ?_⟩
    intro a b
    have h := hb (a - b)
    rw [map_sub] at h
    exact h
  · intro Q hQ f a ht hz
    refine hlimit Q hQ f a ?_ hz
    change Tendsto (fun m => -(δ (f m))) atTop (𝓝 (-(δ a))) at ht
    simpa only [neg_neg] using ht.neg

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions),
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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let row := fun (a : X) (q : P) (i : Fin 4) => ∑ k : Fin 4, A a q (k,k,i);
  (∀ a : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A a q (k,k,i)) = 0) → Z a = 0) ↔
  (∀ a : X, (∀ᵐ q ∂μ, ∀ i, row a q i = 0) ↔ a = 0) ∧
  (∀ a b : X, (∀ᵐ q ∂μ, ∀ i, row (a - b) q i = 0) ↔ a = b) ∧
  (∀ a b : X, (∀ᵐ q ∂μ, ∀ i, row a q i = row b q i) ↔ a = b) ∧
  (∀ a b c : X, ∀ r s : ℝ,
    (∀ᵐ q ∂μ, ∀ i, row c q i = r * row a q i + s * row b q i) ↔
      c = r • a + s • b) ∧
  ∃ (Tr δ : X →L[ℝ] H₁),
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i, Tr a q i = row a q i) ∧
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i, δ a q i = -row a q i) ∧
    δ = -Tr ∧
    (∀ L : X →L[ℝ] H₁, (∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i = row a q i) → L = Tr) ∧
    (∀ L : X →L[ℝ] H₁, (∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i = -row a q i) → L = δ) ∧
    Injective Tr ∧ Injective δ ∧
    LinearMap.ker Tr.toLinearMap = ⊥ ∧ LinearMap.ker δ.toLinearMap = ⊥ ∧
    (∀ a : X, Tr a = 0 ↔ a = 0) ∧ (∀ a : X, δ a = 0 ↔ a = 0) ∧
    (∀ a b : X, Tr a = Tr b ↔ a = b) ∧ (∀ a b : X, δ a = δ b ↔ a = b) ∧
    (∀ a b : X, Tr a = Tr b ↔ δ a = δ b) ∧
    (∀ a b : X, δ a = δ b ↔ ∀ᵐ q ∂μ, ∀ i, row a q i = row b q i) ∧
    (∀ a b : X, δ a = δ b ↔ A a = A b) ∧
    (∀ a : X, δ a = 0 → Z a = 0 ∧ A a = 0 ∧ a = 0) ∧
    (∀ L : X →L[ℝ] H₁, (∀ a : X, ∀ᵐ q ∂μ, ∀ i, L a q i = -row a q i) →
      Injective L ∧ LinearMap.ker L.toLinearMap = ⊥ ∧ (∀ a : X, L a = 0 → a = 0)) ∧
    (∃ R : X ≃ₗ[ℝ] LinearMap.range δ.toLinearMap,
      (∀ a : X, (R a).val = δ a) ∧
      (∀ b : LinearMap.range δ.toLinearMap, δ (R.symm b) = b.val) ∧
      ∀ (a : X) (b : LinearMap.range δ.toLinearMap), δ a = b.val ↔ a = R.symm b) ∧
    (∀ b : H₁, b ∈ LinearMap.range δ.toLinearMap ↔ ∃! a : X, δ a = b) ∧
    (∀ Q : Set P, IsCompact Q → ∃ C : ℝ, 0 < C ∧ ∀ a b : X,
      (∫ q in Q, ‖A (a - b) q‖ ^ 2 ∂μ) ≤
        C * (‖δ a - δ b‖ ^ 2 + ‖Z a - Z b‖ ^ 2)) ∧
    ∀ (Q : Set P), IsCompact Q → ∀ (f : ℕ → X) (a : X),
      Tendsto (fun n => Tr (f n)) atTop (𝓝 (Tr a)) →
      Tendsto (fun n => Z (f n)) atTop (𝓝 (Z a)) →
      Tendsto (fun n => ∫ q in Q, ‖A (f n) q - A a q‖ ^ 2 ∂μ) atTop (𝓝 0) := actualSourceCodifferentialDeterminesTheEntireClosedGraph.{u}

end KnotHolonomy.ProofExecution20261113.OriginalActualSourceCodifferentialDeterminesTheEntireClosedGraph
