import KnotHolonomy.ProofExecution20261113.OriginalFixedPositiveRowsGiveTheActualUncutChartGerm
import KnotHolonomy.ProofExecution20261113.OriginalBothSignedEndsExtendToOnePositiveMetricFrame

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
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalBothSignedEndsExtendToOnePositiveMetricFrame
open OriginalFixedPositiveRowsGiveTheActualUncutChartGerm

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedCoreSuppliesTheActualUncutChartBound

universe u

open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private corrected_metric_frame from
  KnotHolonomy.ProofExecution20261113.OriginalBothSignedEndsExtendToOnePositiveMetricFrame

/- The patched global frame is specified on the core by its zero and
   successor values.  Compare it first with the corrected frame of the
   signed-end construction and then with the multiplicative convention
   used by the L² representative.  This includes the unit cut. -/
private theorem core_frame_identification :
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
    let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1
    let e' := fun (q : P) (i : Fin 4) => ε q i • e q i
    ∀ (q : P) (E : Fin 4 → TangentSpace (𝓡 4) q),
    E 0 = τ q • e q 0 → (∀ i : Fin 3, E i.succ = e q i.succ) →
    E = e' q ∧
    (∀ i j, g.tensor q (E i) (E j) = if i = j then 1 else 0) ∧
    0 < ASDGeometry.orientationForm G q E := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g e τ ε e' q E h₀ hs
  let w := Function.update (e q) 0 (τ q • e q 0)
  obtain ⟨hgram, hpos, hw₀, hws⟩ := corrected_metric_frame S q
  have he : E = w := by
    funext i
    refine Fin.cases (motive := fun k => E k = w k) ?_ (fun j => ?_) i
    · exact h₀.trans hw₀.symm
    · exact (hs j).trans (hws j).symm
  have hw : E = e' q := by
    funext i
    refine Fin.cases (motive := fun k => E k = e' q k) ?_ (fun j => ?_) i
    · change E 0 = (if (0 : Fin 4) = 0 then τ q else 1) • e q 0
      rw [ite_eq_left rfl, h₀]
    · change E j.succ = (if j.succ = 0 then τ q else 1) • e q j.succ
      rw [ite_eq_right (Fin.succ_ne_zero j), one_smul, hs]
  refine ⟨hw, ?_⟩
  rw [he]
  exact ⟨hgram, hpos⟩

/- Restrict all three almost everywhere identities together. The two
   assignments on the retained set are pointwise, even though the
   original L² values are specified only almost everywhere. -/
private theorem restricted_reads
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (C : Set P) (hC : MeasurableSet C)
    (J : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6))
    (v : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (δ : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (x : P → EuclideanSpace ℝ (Fin 6)) (w : P → Fin 4 → ℝ)
    (u : P → EuclideanSpace ℝ (Fin 6)) (D : P → ℝ)
    (hx : ∀ᵐ q ∂μ, v q = x q)
    (hj : ∀ᵐ q ∂μ, J (v q) = v q)
    (hw : ∀ᵐ q ∂μ, ∀ i : Fin 4, δ q i = w q i)
    (hu : ∀ q ∈ C, u q = v q)
    (hD : ∀ q ∈ C, D q = 2 * ‖δ q‖ ^ 2) :
    ∀ᵐ q ∂μ.restrict C, q ∈ C ∧
      u q = x q ∧ J (x q) = x q ∧ J (u q) = u q ∧
      (∀ i : Fin 4, δ q i = w q i) ∧ D q = 2 * ‖δ q‖ ^ 2 := by
  have hx' : ∀ᵐ q ∂μ.restrict C, v q = x q := ae_restrict_of_ae hx
  have hj' : ∀ᵐ q ∂μ.restrict C, J (v q) = v q := ae_restrict_of_ae hj
  have hw' : ∀ᵐ q ∂μ.restrict C, ∀ i : Fin 4, δ q i = w q i :=
    ae_restrict_of_ae hw
  filter_upwards [ae_restrict_mem hC, hx', hj', hw'] with q hq hv hfix hrow
  refine ⟨hq, (hu q hq).trans hv, ?_, ?_, hrow, hD q hq⟩
  · rw [← hv, hfix]
  · rw [hu q hq, hfix]

/-- On the retained core the glued forms have the uncut chart
representative. The local bound is exact in the original metric frame.
The frame used for the six values is the global signed-end frame. -/
theorem retained_core_supplies_the_actual_uncut_chart_bound :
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
  ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
  (∀ q ∈ C, E q 0 = τ q • e q 0 ∧ ∀ i : Fin 3, E q i.succ = e q i.succ) →
  ∀ (β : ℕ → Core) (Γ : ℕ → F),
  (∀ n, ∀ q ∈ C, ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) →
  ∀ (v : ℕ → Lp V₂ 2 μ) (δ : ℕ → Lp V₁ 2 μ),
  (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) →
  (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) →
  (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) →
  ∀ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
  (∀ n, ∀ q ∈ C, u n q = v n q) →
  (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) →
  (∀ q ∈ C, E q = e' q ∧
    (∀ i j, g.tensor q (E q i) (E q j) = if i = j then 1 else 0) ∧
    0 < ASDGeometry.orientationForm G q (E q)) ∧
  (∀ n,
    (∫ q in C, inner ℝ (u n q) (J (u n q)) ∂μ) =
      (∫ q in C, ‖v n q‖ ^ 2 ∂μ) ∧
    (∫ q in C, D n q ∂μ) =
      ∫ q in C, 2 * (∑ j : Fin 4, (W (readOne (β n).val q) j) ^ 2) ∂μ) ∧
  ∀ n, ∀ᵐ q ∂μ.restrict C,
    let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ n p)
    let c := chartAt (Model 4) q
    let t := extChartAt (𝓡 4) q
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
      fun y => (α (t.symm y)).compContinuousLinearMap (L y)
    let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
    let z := c q
    let v₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (e q j) : Model 4)
    (∀ i : Fin 6, Γ n q ![E q (ASDGeometry.pairFirst i), E q (ASDGeometry.pairSecond i)] =
      u n q i) ∧
    J (u n q) = u n q ∧
    inner ℝ (u n q) (J (u n q)) = ‖u n q‖ ^ 2 ∧
    2 * (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth v₀)‖ ^ 2) = D n q ∧
    (∃ O : Set (Model 4), IsOpen O ∧ z ∈ O ∧ O ⊆ t.target ∧
      ContDiffOn ℝ ∞ a₀ O) ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![v₀ 1,v₀ 2,v₀ 3],extDeriv a₀ z ![v₀ 0,v₀ 3,v₀ 2],
        extDeriv a₀ z ![v₀ 0,v₀ 1,v₀ 3],extDeriv a₀ z ![v₀ 0,v₀ 2,v₀ 1]] j =
          (δ n q j : ℂ)) ∧
    ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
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
        u n q = six A A ∧
        2 * (∑ j : Fin 4, (w j) ^ 2) ≤ D n q := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ V₁ F e Dref tensor hodge readZero readOne Core τ perm J W ε e' readPositive C
    hG E hE β Γ hΓ v δ hv hj hδ u D hu hD
  have hframe (q : P) (hq : q ∈ C) :
      E q = e' q ∧
      (∀ i j, g.tensor q (E q i) (E q j) = if i = j then 1 else 0) ∧
      0 < ASDGeometry.orientationForm G q (E q) :=
    core_frame_identification S q (E q) (hE q hq).1 (hE q hq).2
  have hopen : ∀ side, IsOpen (nativeEndRegion G side) :=
    (original_b2238_regions_supply_their_actual_uncut_b2481_reads S hG).1
  have hC : MeasurableSet C :=
    ((hopen false).measurableSet.union (hopen true).measurableSet).compl
  have hpairing (n : ℕ) :
      (∫ q in C, inner ℝ (u n q) (J (u n q)) ∂μ) =
        ∫ q in C, ‖v n q‖ ^ 2 ∂μ := by
    have hfix : ∀ᵐ q ∂μ.restrict C, J (v n q) = v n q :=
      ae_restrict_of_ae (hj n)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hC, hfix] with q hq hJ
    rw [hu n q hq, hJ, real_inner_self_eq_norm_sq]
  have hcost (n : ℕ) :
      (∫ q in C, D n q ∂μ) =
        ∫ q in C, 2 * (∑ j : Fin 4, (W (readOne (β n).val q) j) ^ 2) ∂μ := by
    have hrow : ∀ᵐ q ∂μ.restrict C, ∀ j : Fin 4,
        δ n q j = W (readOne (β n).val q) j :=
      ae_restrict_of_ae (hδ n)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hC, hrow] with q hq hr
    rw [hD n q hq, EuclideanSpace.norm_sq_eq]
    apply congrArg (fun r : ℝ => 2 * r)
    apply Finset.sum_congr rfl
    intro j _
    rw [hr j, Real.norm_eq_abs, sq_abs]
  refine ⟨hframe, fun n => ⟨hpairing n, hcost n⟩, ?_⟩
  intro n
  let γ := (β n).val
  have hsmooth : CovariantSobolev.SmoothTensor ℝ (tensor γ) :=
    (β n).property.2.1
  have hreads := restricted_reads μ C hC J (v n) (δ n)
    (readPositive γ) (fun q => W (readOne γ q)) (u n) (D n)
    (hv n) (hj n) (hδ n) (hu n) (hD n)
  filter_upwards [hreads] with q hq
  obtain ⟨hmem, huq, hjq, hju, hδq, hDq⟩ := hq
  intro α c t L a₀ f z v₀
  let x : V₂ := WithLp.toLp 2 (fun i : Fin 6 =>
    γ q ![E q (ASDGeometry.pairFirst i), E q (ASDGeometry.pairSecond i)])
  have hx : x = readPositive γ q := by
    dsimp only [x]
    rw [(hframe q hmem).1]
  have hxfix : J x = x := by
    rw [hx]
    exact hjq
  have hux : u n q = x := huq.trans hx.symm
  let A : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x 0,x 1,x 2]
  let w := W (readOne γ q)
  let Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ := fun y =>
    (Complex.ofRealCLM.compContinuousAlternatingMap (γ (t.symm y))).compContinuousLinearMap
      (L y)
  obtain ⟨ho, hz, hZ, _, hgram, hfirst, hlast, hrows, hsix, hnorm, hpair, _, hlocal⟩ :=
    fixed_positive_rows_give_the_actual_uncut_chart_germ G g γ hsmooth q (E q) hxfix
  obtain ⟨hgerm, _, _, _, _, _, hactual, _, hslots, hcommon, hbudget⟩ :=
    hlocal (Γ n) (hΓ n q hmem)
  obtain ⟨_, heq, hbound⟩ := hbudget (δ n q) (D n q) hδq hDq
  have henergy : inner ℝ (u n q) (J (u n q)) = ‖u n q‖ ^ 2 := by
    rw [hux]
    exact hpair.trans hnorm.symm
  obtain ⟨O, hO, hzO, hsub, hsm, _, _⟩ := hcommon
  refine ⟨?_, hju, henergy, heq, ⟨O, hO, hzO, hsub, hsm⟩, ?_, e q, hgram, ?_⟩
  · intro i
    rw [hux]
    exact hslots i
  · intro j
    rw [hδq j]
    exact hactual j
  · intro e₀ V six
    exact ⟨t.target, Z, A, w, ho, hz, hZ, hgerm, hfirst, hlast, hrows,
      hux.trans hsix, hbound⟩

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
  ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
  (∀ q ∈ C, E q 0 = τ q • e q 0 ∧ ∀ i : Fin 3, E q i.succ = e q i.succ) →
  ∀ (β : ℕ → Core) (Γ : ℕ → F),
  (∀ n, ∀ q ∈ C, ∀ᶠ p in 𝓝 q, Γ n p = (β n).val p) →
  ∀ (v : ℕ → Lp V₂ 2 μ) (δ : ℕ → Lp V₁ 2 μ),
  (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) →
  (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) →
  (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) →
  ∀ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
  (∀ n, ∀ q ∈ C, u n q = v n q) →
  (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) →
  (∀ q ∈ C, E q = e' q ∧
    (∀ i j, g.tensor q (E q i) (E q j) = if i = j then 1 else 0) ∧
    0 < ASDGeometry.orientationForm G q (E q)) ∧
  (∀ n,
    (∫ q in C, inner ℝ (u n q) (J (u n q)) ∂μ) =
      (∫ q in C, ‖v n q‖ ^ 2 ∂μ) ∧
    (∫ q in C, D n q ∂μ) =
      ∫ q in C, 2 * (∑ j : Fin 4, (W (readOne (β n).val q) j) ^ 2) ∂μ) ∧
  ∀ n, ∀ᵐ q ∂μ.restrict C,
    let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ n p)
    let c := chartAt (Model 4) q
    let t := extChartAt (𝓡 4) q
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
      fun y => (α (t.symm y)).compContinuousLinearMap (L y)
    let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
    let z := c q
    let v₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (e q j) : Model 4)
    (∀ i : Fin 6, Γ n q ![E q (ASDGeometry.pairFirst i), E q (ASDGeometry.pairSecond i)] =
      u n q i) ∧
    J (u n q) = u n q ∧
    inner ℝ (u n q) (J (u n q)) = ‖u n q‖ ^ 2 ∧
    2 * (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth v₀)‖ ^ 2) = D n q ∧
    (∃ O : Set (Model 4), IsOpen O ∧ z ∈ O ∧ O ⊆ t.target ∧
      ContDiffOn ℝ ∞ a₀ O) ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![v₀ 1,v₀ 2,v₀ 3],extDeriv a₀ z ![v₀ 0,v₀ 3,v₀ 2],
        extDeriv a₀ z ![v₀ 0,v₀ 1,v₀ 3],extDeriv a₀ z ![v₀ 0,v₀ 2,v₀ 1]] j =
          (δ n q j : ℂ)) ∧
    ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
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
        u n q = six A A ∧
        2 * (∑ j : Fin 4, (w j) ^ 2) ≤ D n q := retained_core_supplies_the_actual_uncut_chart_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRetainedCoreSuppliesTheActualUncutChartBound
