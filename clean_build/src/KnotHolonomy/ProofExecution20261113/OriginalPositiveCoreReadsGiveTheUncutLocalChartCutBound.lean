import KnotHolonomy.ProofExecution20261113.OriginalRetainedCoreSuppliesTheActualUncutChartBound
import KnotHolonomy.ProofExecution20261113.OriginalFiniteEndCorrectionsGiveTheActualLocalChartCutBound
import KnotHolonomy.ProofExecution20261113.OriginalSignedCylindersDetermineTheCommonPositiveFrameAndItsActualReads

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open KnotHolonomy.Dots.Development
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (valueRead jetRead)
open OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive
open OriginalSignedEndChartsReadThePhysicalCutoffInEveryDirection
open OriginalOrdinaryEndCutoffReadsItsActualPhysicalGerm
open OriginalPhysicalEndCutoffReadsItsActualCorrectedCoordinates
open OriginalFiniteEndCorrectionsGiveTheActualLocalChartCutBound
open OriginalSignedCylindersDetermineTheCommonPositiveFrameAndItsActualReads

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveCoreReadsGiveTheUncutLocalChartCutBound

universe u

open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

/- A bound obtained on the unmodified region uses the second alternative.
The representative is unchanged, including the derivative frame. -/
private theorem retain_chart_witness :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
  let V₂ := EuclideanSpace ℝ (Fin 6)
  ∀ (q : P) (γ : F) (Y : Fin 4 → TangentSpace (𝓡 4) q)
    (r : V₂) (D : ℝ),
    let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (γ p)
    let c := chartAt (Model 4) q
    let t := extChartAt (𝓡 4) q
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
      fun y => (α (t.symm y)).compContinuousLinearMap (L y)
    let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y j) : Model 4)
    let z := c q
    (∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
      (∀ i j, g.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
      let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
      let V := EuclideanSpace ℝ (Fin 3)
      let six : V → V → V₂ := fun a b =>
        WithLp.toLp 2 ![a 0,a 1,a 2,b 0,b 1,b 2]
      ∃ (U : Set (Model 4)) (Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (w : Fin 4 → ℝ),
        IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
        (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
        (∀ i : Fin 3,
          ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
        (∀ j : Fin 4,
          ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
            extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (w j : ℂ)) ∧
        r = six A A ∧
        2 * (∑ j : Fin 4, (w j) ^ 2) ≤ D) →
    LocalChartCutBound S q γ Y r D := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g F V₂ q γ Y r D α c t L a₀ f z h
  obtain ⟨E₀,hgram,hgerm⟩ := h
  exact ⟨E₀,hgram,Or.inr hgerm⟩

/- The metric jet controls the exact energy of the uncut representative.
Keeping the equality permits testing for zero on the same exceptional set. -/
private theorem jet_energy
    (x : EuclideanSpace ℝ (Fin 4)) (w : Fin 4 → ℝ) (D : ℝ)
    (hx : ∀ i, x i = w i) (hD : D = 2 * ‖x‖ ^ 2) :
    D = 2 * (∑ i, (w i) ^ 2) ∧ 0 ≤ D ∧
    (D = 0 ↔ x = 0) ∧ (D = 0 ↔ ∀ i, w i = 0) := by
  have hzero : D = 0 ↔ x = 0 := by
    rw [hD]
    simp
  refine ⟨?_,?_,hzero,?_⟩
  · rw [hD,EuclideanSpace.norm_sq_eq]
    apply congrArg (fun t : ℝ => 2 * t)
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i,Real.norm_eq_abs,sq_abs]
  · rw [hD]
    positivity
  · rw [hzero]
    constructor
    · intro he i
      rw [← hx i,he]
      rfl
    · intro he
      ext i
      exact (hx i).trans (he i)

/- Replace the L² row by its actual evaluation inside both core integrals.
The second identity works with arbitrary comparison fields. -/
private theorem replace_core_read
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6))
    (x y : X → EuclideanSpace ℝ (Fin 6))
    (he : ∀ᵐ q ∂μ, x q = y q) :
    (∫ q, inner ℝ (y q) (J (y q)) ∂μ) =
      (∫ q, inner ℝ (x q) (J (x q)) ∂μ) ∧
    ∀ h : X → EuclideanSpace ℝ (Fin 6),
      (∫ q, ‖y q - h q‖ ^ 2 ∂μ) = ∫ q, ‖x q - h q‖ ^ 2 ∂μ := by
  constructor
  · apply integral_congr_ae
    filter_upwards [he] with q hq
    rw [hq]
  · intro h
    apply integral_congr_ae
    filter_upwards [he] with q hq
    rw [hq]

/-- In the corrected metric frame, the uncut chart gives the exact core
energy and the actual six evaluations represent the original core class. -/
theorem positive_core_reads_give_the_uncut_local_chart_cut_bound :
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
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  let C := nativeCore G;
  S.GeometryConditions →
  ∀ (β : ℕ → Core) (Γ : ℕ → F),
  (∀ n, ∀ q ∈ C, ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) →
  ∀ (v : ℕ → Lp V₂ 2 μ) (δ : ℕ → Lp V₁ 2 μ),
  (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) →
  (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) →
  (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) →
  ∀ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
  (∀ n, ∀ q ∈ C, u n q = v n q) →
  (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) →
  let bound := fun (n : ℕ) (q : P) =>
    LocalChartCutBound S q (Γ n) (e' q) (u n q) (D n q)
  let actual := fun n => readPositive (Γ n)
  let jet := fun n q => W (readOne (β n).val q)
  let chartData := fun (n : ℕ) (q : P) =>
    let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ n p)
    let c := chartAt (Model 4) q
    let t := extChartAt (𝓡 4) q
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
      fun y => (α (t.symm y)).compContinuousLinearMap (L y)
    let z := c q
    let v₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (e q j) : Model 4)
    2 * (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth v₀)‖ ^ 2) = D n q ∧
    (∃ O : Set (Model 4), IsOpen O ∧ z ∈ O ∧ O ⊆ t.target ∧
      ContDiffOn ℝ ∞ a₀ O) ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![v₀ 1,v₀ 2,v₀ 3],extDeriv a₀ z ![v₀ 0,v₀ 3,v₀ 2],
        extDeriv a₀ z ![v₀ 0,v₀ 1,v₀ 3],extDeriv a₀ z ![v₀ 0,v₀ 2,v₀ 1]] j =
          (δ n q j : ℂ))
  (∀ q ∈ C, (∀ i j, g.tensor q (e' q i) (e' q j) = if i = j then 1 else 0) ∧
    0 < ASDGeometry.orientationForm G q (e' q)) ∧
  (∀ n, ∀ᵐ q ∂μ.restrict C, LocalChartCutBound S q (Γ n) (e' q) (u n q) (D n q)) ∧
  (∀ᵐ q ∂μ.restrict C, ∀ n,
    bound n q ∧ u n q = actual n q ∧ chartData n q ∧
    J (actual n q) = actual n q ∧
    inner ℝ (actual n q) (J (actual n q)) = ‖actual n q‖ ^ 2 ∧
    D n q = 2 * (∑ i, (jet n q i) ^ 2) ∧ 0 ≤ D n q ∧
    (D n q = 0 ↔ δ n q = 0) ∧ (D n q = 0 ↔ ∀ i, jet n q i = 0)) ∧
  (∀ n, MemLp (actual n) 2 (μ.restrict C) ∧
    actual n =ᵐ[μ.restrict C] (v n : P → V₂) ∧
    (∫ q in C, ‖actual n q‖ ^ 2 ∂μ) = ∫ q in C, ‖v n q‖ ^ 2 ∂μ) ∧
  ∀ n,
    (∫ q in C, inner ℝ (actual n q) (J (actual n q)) ∂μ) =
      (∫ q in C, ‖v n q‖ ^ 2 ∂μ) ∧
    (∫ q in C, D n q ∂μ) = (∫ q in C, 2 * (∑ j, (jet n q j) ^ 2) ∂μ) ∧
    ∀ h : P → V₂, (∫ q in C, ‖actual n q - h q‖ ^ 2 ∂μ) =
      ∫ q in C, ‖u n q - h q‖ ^ 2 ∂μ := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ F e Dref tensor hodge readZero readOne Core τ perm J W ε e' readPositive C
    hG β Γ hΓ v δ hv hj hδ u D hu hD bound actual jet chartData
  have hsigned (q : P) (_hq : q ∈ C) :
      e' q 0 = τ q • e q 0 ∧ ∀ i : Fin 3, e' q i.succ = e q i.succ := by
    constructor
    · change (if (0 : Fin 4) = 0 then τ q else 1) • e q 0 = _
      rw [ite_eq_left rfl]
    · intro i
      change (if i.succ = 0 then τ q else 1) • e q i.succ = _
      rw [ite_eq_right (Fin.succ_ne_zero i),one_smul]
  obtain ⟨hframe,hint,hraw⟩ :=
    OriginalRetainedCoreSuppliesTheActualUncutChartBound.retained_core_supplies_the_actual_uncut_chart_bound
      S hG e' hsigned β Γ hΓ v δ hv hj hδ u D hu hD
  have hlocal (n : ℕ) : ∀ᵐ q ∂μ.restrict C,
      bound n q ∧ u n q = actual n q ∧ chartData n q ∧
      J (actual n q) = actual n q ∧
      inner ℝ (actual n q) (J (actual n q)) = ‖actual n q‖ ^ 2 := by
    filter_upwards [hraw n] with q hq
    obtain ⟨hslots,hfix,henergy,hder,hreg,hcycle,hgerm⟩ := hq
    have hr : u n q = actual n q := by
      ext i
      exact (hslots i).symm
    have hb : bound n q :=
      retain_chart_witness S q (Γ n) (e' q) (u n q) (D n q) hgerm
    refine ⟨hb,hr,⟨hder,hreg,hcycle⟩,?_,?_⟩
    · rw [← hr]
      exact hfix
    · rw [← hr]
      exact henergy
  let _ : BorelSpace P := ⟨rfl⟩
  have hopen : ∀ side, IsOpen (nativeEndRegion G side) :=
    (original_b2238_regions_supply_their_actual_uncut_b2481_reads S hG).1
  have hC : MeasurableSet C :=
    ((hopen false).measurableSet.union (hopen true).measurableSet).compl
  refine ⟨fun q hq => (hframe q hq).2,?_,?_,?_,?_⟩
  · intro n
    filter_upwards [hlocal n] with q hq
    exact hq.1
  · apply ae_all_iff.mpr
    intro n
    have hjet : ∀ᵐ q ∂μ.restrict C, ∀ i, δ n q i = jet n q i :=
      ae_restrict_of_ae (hδ n)
    have hcost : ∀ᵐ q ∂μ.restrict C, D n q = 2 * ‖δ n q‖ ^ 2 := by
      apply ae_restrict_of_forall_mem hC
      exact hD n
    filter_upwards [hlocal n,hjet,hcost] with q hq hw hc
    obtain ⟨hb,hr,hd,hfix,henergy⟩ := hq
    exact ⟨hb,hr,hd,hfix,henergy,jet_energy (δ n q) (jet n q) (D n q) hw hc⟩
  · intro n
    have he : actual n =ᵐ[μ.restrict C] (v n : P → V₂) := by
      filter_upwards [ae_restrict_mem hC,hlocal n] with q hmem hq
      exact hq.2.1.symm.trans (hu n q hmem)
    have hm : MemLp (v n : P → V₂) 2 (μ.restrict C) :=
      (Lp.memLp (v n)).restrict C
    refine ⟨(memLp_congr_ae he).mpr hm,he,?_⟩
    apply integral_congr_ae
    filter_upwards [he] with q hq
    change ‖actual n q‖ ^ 2 = ‖v n q‖ ^ 2
    rw [hq]
  · intro n
    have he : ∀ᵐ q ∂μ.restrict C, u n q = actual n q := by
      filter_upwards [hlocal n] with q hq
      exact hq.2.1
    obtain ⟨hpair,hdist⟩ := replace_core_read (μ.restrict C) J (u n) (actual n) he
    exact ⟨hpair.trans (hint n).1,(hint n).2,hdist⟩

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
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  let C := nativeCore G;
  S.GeometryConditions →
  ∀ (β : ℕ → Core) (Γ : ℕ → F),
  (∀ n, ∀ q ∈ C, ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) →
  ∀ (v : ℕ → Lp V₂ 2 μ) (δ : ℕ → Lp V₁ 2 μ),
  (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) →
  (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) →
  (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) →
  ∀ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
  (∀ n, ∀ q ∈ C, u n q = v n q) →
  (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) →
  let bound := fun (n : ℕ) (q : P) =>
    LocalChartCutBound S q (Γ n) (e' q) (u n q) (D n q)
  let actual := fun n => readPositive (Γ n)
  let jet := fun n q => W (readOne (β n).val q)
  let chartData := fun (n : ℕ) (q : P) =>
    let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ n p)
    let c := chartAt (Model 4) q
    let t := extChartAt (𝓡 4) q
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
      fun y => (α (t.symm y)).compContinuousLinearMap (L y)
    let z := c q
    let v₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (e q j) : Model 4)
    2 * (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth v₀)‖ ^ 2) = D n q ∧
    (∃ O : Set (Model 4), IsOpen O ∧ z ∈ O ∧ O ⊆ t.target ∧
      ContDiffOn ℝ ∞ a₀ O) ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![v₀ 1,v₀ 2,v₀ 3],extDeriv a₀ z ![v₀ 0,v₀ 3,v₀ 2],
        extDeriv a₀ z ![v₀ 0,v₀ 1,v₀ 3],extDeriv a₀ z ![v₀ 0,v₀ 2,v₀ 1]] j =
          (δ n q j : ℂ))
  (∀ q ∈ C, (∀ i j, g.tensor q (e' q i) (e' q j) = if i = j then 1 else 0) ∧
    0 < ASDGeometry.orientationForm G q (e' q)) ∧
  (∀ n, ∀ᵐ q ∂μ.restrict C, LocalChartCutBound S q (Γ n) (e' q) (u n q) (D n q)) ∧
  (∀ᵐ q ∂μ.restrict C, ∀ n,
    bound n q ∧ u n q = actual n q ∧ chartData n q ∧
    J (actual n q) = actual n q ∧
    inner ℝ (actual n q) (J (actual n q)) = ‖actual n q‖ ^ 2 ∧
    D n q = 2 * (∑ i, (jet n q i) ^ 2) ∧ 0 ≤ D n q ∧
    (D n q = 0 ↔ δ n q = 0) ∧ (D n q = 0 ↔ ∀ i, jet n q i = 0)) ∧
  (∀ n, MemLp (actual n) 2 (μ.restrict C) ∧
    actual n =ᵐ[μ.restrict C] (v n : P → V₂) ∧
    (∫ q in C, ‖actual n q‖ ^ 2 ∂μ) = ∫ q in C, ‖v n q‖ ^ 2 ∂μ) ∧
  ∀ n,
    (∫ q in C, inner ℝ (actual n q) (J (actual n q)) ∂μ) =
      (∫ q in C, ‖v n q‖ ^ 2 ∂μ) ∧
    (∫ q in C, D n q ∂μ) = (∫ q in C, 2 * (∑ j, (jet n q j) ^ 2) ∂μ) ∧
    ∀ h : P → V₂, (∫ q in C, ‖actual n q - h q‖ ^ 2 ∂μ) =
      ∫ q in C, ‖u n q - h q‖ ^ 2 ∂μ := positive_core_reads_give_the_uncut_local_chart_cut_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPositiveCoreReadsGiveTheUncutLocalChartCutBound
