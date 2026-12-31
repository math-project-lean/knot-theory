import KnotHolonomy.ProofExecution20261113.OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenChartResidualItselfHasOneProjectedPhysicalCore

universe u

-- Express the derivative of the family of covectors as a linear family of
-- alternating one-forms. The only index here is 0, hence no permutation.
private def asOneForm :
    (Model 4 →L[ℝ] ℝ) →L[ℝ] (Model 4 [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := Model 4) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem asOneForm_read
    (l : Model 4 →L[ℝ] ℝ) (t : Fin 1 → Model 4) :
    asOneForm l t = l (t 0) := by
  rfl

private def exteriorPart
    (D : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) :
    Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (asOneForm.comp D)

-- In degree one the two terms are indexed by the omitted slot. In
-- particular the alternation used here contains no normalization by 2.
private theorem exteriorPart_read
    (D : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (t : Fin 2 → Model 4) :
    exteriorPart D t = D (t 0) (t 1) - D (t 1) (t 0) := by
  unfold exteriorPart
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h₀ : (Fin.removeNth (0 : Fin 2) t) 0 = t 1 := by rfl
  have h₁ : (Fin.removeNth (1 : Fin 2) t) 0 = t 0 := by rfl
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    ContinuousLinearMap.comp_apply, asOneForm_read, h₀, h₁, sub_eq_add_neg]

private theorem exteriorPart_smooth
    {U : Set (Model 4)} (hU : IsOpen U)
    (Y : Model 4 → Model 4 →L[ℝ] ℝ)
    (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (fun w => exteriorPart (fderiv ℝ Y w)) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ Y) U :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hY |>.2
  have hc : ContDiffOn ℝ ∞ (fun _ : Model 4 => asOneForm) U :=
    contDiffOn_const
  have hfamily :
      ContDiffOn ℝ ∞ (fun w => asOneForm.comp (fderiv ℝ Y w)) U :=
    hc.clm_comp hd
  let alt := ContinuousAlternatingMap.alternatizeUncurryFinCLM
    (n := 1) ℝ (Model 4) ℝ
  exact alt.contDiff.comp_contDiffOn hfamily

private def residual
    (χ : Model 4 → ℝ)
    (Y : Model 4 → Model 4 →L[ℝ] ℝ)
    (g' : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ))
    (w : Model 4) : Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
  χ w • (exteriorPart (fderiv ℝ Y w) + g' w)

private theorem residual_read
    (χ : Model 4 → ℝ)
    (Y : Model 4 → Model 4 →L[ℝ] ℝ)
    (g' : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ))
    (w : Model 4) (t : Fin 2 → Model 4) :
    residual χ Y g' w t =
      χ w * (fderiv ℝ Y w (t 0) (t 1) - fderiv ℝ Y w (t 1) (t 0) + g' w t) := by
  change χ w * (exteriorPart (fderiv ℝ Y w) t + g' w t) = _
  rw [exteriorPart_read]

-- Smoothness of the two fields is local. The support condition on χ
-- gives a zero germ at every point outside that open set.
private theorem residual_test
    {U : Set (Model 4)} (hU : IsOpen U)
    (χ : Model 4 → ℝ)
    (Y : Model 4 → Model 4 →L[ℝ] ℝ)
    (g' : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ))
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (ht : tsupport χ ⊆ U)
    (hY : ContDiffOn ℝ ∞ Y U) (hg : ContDiffOn ℝ ∞ g' U) :
    ContDiff ℝ ∞ (residual χ Y g') ∧
    HasCompactSupport (residual χ Y g') ∧
    tsupport (residual χ Y g') ⊆ tsupport χ := by
  have hs : tsupport (residual χ Y g') ⊆ tsupport χ :=
    tsupport_smul_subset_left χ (fun w => exteriorPart (fderiv ℝ Y w) + g' w)
  have hclosed := isClosed_tsupport (residual χ Y g')
  have hc : IsCompact (tsupport χ) := hk
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hc.of_isClosed_subset hclosed hs, hs⟩
  intro w
  by_cases hw : w ∈ U
  · have hd := exteriorPart_smooth hU Y hY
    have hon : ContDiffOn ℝ ∞ (residual χ Y g') U :=
      hχ.contDiffOn.smul (hd.add hg)
    exact hon.contDiffAt (hU.mem_nhds hw)
  · have hn : w ∉ tsupport (residual χ Y g') := fun h => hw (ht (hs h))
    have hz : residual χ Y g' =ᶠ[𝓝 w] (fun _ => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    exact contDiffAt_const.congr_of_eventuallyEq hz

-- Pulling back a two-form acts separately on its slots. The equality
-- of tuples is propositional even when the individual entries reduce.
private theorem residual_pullback
    (χ : Model 4 → ℝ)
    (Y : Model 4 → Model 4 →L[ℝ] ℝ)
    (g' : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ))
    (w : Model 4) (J : Model 4 →L[ℝ] Model 4) (u v : Model 4) :
    (residual χ Y g' w).compContinuousLinearMap J ![u,v] =
      χ w * (fderiv ℝ Y w (J u) (J v) - fderiv ℝ Y w (J v) (J u) +
        g' w ![J u,J v]) := by
  have hpair : (J ∘ ![u,v]) = ![J u,J v] := by
    funext i
    fin_cases i
    · rfl
    · rfl
  change residual χ Y g' w (J ∘ ![u,v]) = _
  rw [hpair]
  exact residual_read χ Y g' w ![J u,J v]

-- Use the same two L² classes on both sides of the star identity.
-- This gives a common full-measure set for all six complementary pairs.
private theorem signed_representative
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (ε : P → ℝ)
    (r s : P → EuclideanSpace ℝ (Fin 6))
    (hr : MemLp r 2 μ) (hs : MemLp s 2 μ)
    (star : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ ≃ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (hstar : ∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6,
      star x q i = ε q * x q (ASDGeometry.complementaryPair i))
    (hclass : star (hr.toLp r) = hs.toLp s) :
    ∀ᵐ q ∂μ, ∀ i : Fin 6,
      s q i = ε q * r q (ASDGeometry.complementaryPair i) := by
  have he := hstar (hr.toLp r)
  rw [hclass] at he
  filter_upwards [he, hr.coeFn_toLp, hs.coeFn_toLp] with q hq hqr hqs
  intro i
  have hi := hq i
  rw [hqs, hqr] at hi
  exact hi

theorem the_chosen_chart_residual_itself_has_one_projected_physical_core :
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
  let _V₁ := EuclideanSpace ℝ (Fin 4);
  let _H₂ := Lp V₂ 2 μ;
  let _H₃ := Lp V₃ 2 μ;
  let _H₁ := Lp _V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j := fun q : P => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ (χ : Model 4 → ℝ) (Y : Model 4 → Model 4 →L[ℝ] ℝ)
      (g' : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ c.target →
    ContDiffOn ℝ ∞ Y c.target → ContDiffOn ℝ ∞ g' c.target →
    ∃ (A : F) (β : Core),
      (∀ q : P, q ∉ c.symm '' tsupport χ → A q = 0) ∧
      (∀ q ∈ c.source, ∀ u v : TangentSpace (𝓡 4) q,
        A q ![u,v] = χ (c q) *
          (fderiv ℝ Y (c q) (j q u) (j q v) -
            fderiv ℝ Y (c q) (j q v) (j q u) + g' (c q) ![j q u,j q v])) ∧
      (∀ q, β.val q = (1 / 2 : ℝ) • (A q + hodge A q)) ∧
      MemLp (readZero A) 2 μ ∧
      (∀ᵐ q ∂μ, ∀ i : Fin 6,
        readZero β.val q i = (1 / 2 : ℝ) *
          (readZero A q i + ε q * readZero A q (ASDGeometry.complementaryPair i))) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ _V₁ _H₂ _H₃ _H₁ F ε e Dref tensor hodge readZero readOne
    Core hFrames p c j χ Y g' hχ hk ht hY hg
  obtain ⟨ha, hcompact, hsub⟩ :=
    residual_test (isOpen_extChartAt_target (I := 𝓡 4) p) χ Y g' hχ hk ht hY hg
  have htarget : tsupport (residual χ Y g') ⊆ c.target := hsub.trans ht
  obtain ⟨star, hstarData⟩ :=
    OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations.one_minimum_correction_satisfies_all_the_physical_chart_equations
      S hS hFrames
  have hstar := hstarData.2.1
  have hhodge := hstarData.2.2.1
  -- Keep only the chart fields in scope after specializing the parent.
  have hlocal : ∃ (A : F) (β : Core),
      (∀ q : P, q ∉ c.symm '' tsupport (residual χ Y g') → A q = 0) ∧
      (∀ q : P, q ∈ c.source →
        A q = (residual χ Y g' (c q)).compContinuousLinearMap (j q)) ∧
      (∀ q : P, β.val q = (1 / 2 : ℝ) • (A q + hodge A q)) ∧
      MemLp (readZero A) 2 μ := by
    obtain ⟨_Jplus, _δ, _Pplus, _Gplus, _J, _proj, _c, _solve, _correct, data⟩ :=
      hstarData.2.2.2.2.2.2.2
    -- 36 fields through the graph test on Self, one witness test,
    -- seven pair estimates through the bound on differences, and two
    -- statements about minimizers and their limits precede the chart test.
    have d₁ := data.2.2.2.2.2.2.2.2.2.2
    have d₂ := d₁.2.2.2.2.2.2.2.2.2.2
    have d₃ := d₂.2.2.2.2.2.2.2.2.2.2
    have d₄ := d₃.2.2.2.2.2.2.2.2.2.2
    have hprobe := d₄.2.2.2.2.2.2
    obtain ⟨A, β, _x, hx⟩ := hprobe p (residual χ Y g') ha hcompact htarget
    exact ⟨A, β, hx.1, hx.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨A, β, hzero, hpull, hproject, hA⟩ := hlocal
  have himage : c.symm '' tsupport (residual χ Y g') ⊆ c.symm '' tsupport χ :=
    Set.image_mono hsub
  have hout : ∀ q : P, q ∉ c.symm '' tsupport χ → A q = 0 := by
    intro q hq
    exact hzero q (fun h => hq (himage h))
  refine ⟨A, β, hout, ?_, hproject, hA, ?_⟩
  · intro q hq u v
    rw [hpull q hq]
    exact residual_pullback χ Y g' (c q) (j q) u v
  · obtain ⟨hh, hclass⟩ := hhodge A hA
    have hs := signed_representative μ ε (readZero A) (readZero (hodge A))
      hA hh star hstar hclass
    have hread (q : P) (i : Fin 6) :
        readZero β.val q i =
          (1 / 2 : ℝ) * (readZero A q i + readZero (hodge A) q i) := by
      change β.val q ![e q (ASDGeometry.pairFirst i), e q (ASDGeometry.pairSecond i)] = _
      exact congrArg
        (fun T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ =>
          T ![e q (ASDGeometry.pairFirst i), e q (ASDGeometry.pairSecond i)])
        (hproject q)
    filter_upwards [hs] with q hq
    intro i
    rw [hread q i, hq i]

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
  let _V₁ := EuclideanSpace ℝ (Fin 4);
  let _H₂ := Lp V₂ 2 μ;
  let _H₃ := Lp V₃ 2 μ;
  let _H₁ := Lp _V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j := fun q : P => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ (χ : Model 4 → ℝ) (Y : Model 4 → Model 4 →L[ℝ] ℝ)
      (g' : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ c.target →
    ContDiffOn ℝ ∞ Y c.target → ContDiffOn ℝ ∞ g' c.target →
    ∃ (A : F) (β : Core),
      (∀ q : P, q ∉ c.symm '' tsupport χ → A q = 0) ∧
      (∀ q ∈ c.source, ∀ u v : TangentSpace (𝓡 4) q,
        A q ![u,v] = χ (c q) *
          (fderiv ℝ Y (c q) (j q u) (j q v) -
            fderiv ℝ Y (c q) (j q v) (j q u) + g' (c q) ![j q u,j q v])) ∧
      (∀ q, β.val q = (1 / 2 : ℝ) • (A q + hodge A q)) ∧
      MemLp (readZero A) 2 μ ∧
      (∀ᵐ q ∂μ, ∀ i : Fin 6,
        readZero β.val q i = (1 / 2 : ℝ) *
          (readZero A q i + ε q * readZero A q (ASDGeometry.complementaryPair i))) := the_chosen_chart_residual_itself_has_one_projected_physical_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenChartResidualItselfHasOneProjectedPhysicalCore
