import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalGreenAndFirstJetsNormalizeToThePeriodicCell
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPhysicalWeakBodyHasItsActualLocalizedPeriodicH2Solution
import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineH2InputUsesTheSameBoundedSixSlotTransfer

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
open scoped InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGreenSolutionHasItsNativeLocalizedH2Return

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1310:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_72683ae10d49_B1310_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    let V := Model 4;
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let mi := fun A : Mat => @Inv.inv Mat Matrix.inv A;
    let D := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let delta := fun (i : Fin 4) (u : V → ad) x => fderiv ℝ u x (D i);
    let vol := (volume : Measure V);
    ∀ (basePoint : P) (W : Set V), IsOpen W → x₀ ∈ W → W ⊆ U →
    ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
    ∀ (gLoc : V → Mat) (bLoc : Fin 4 → V → ad →L[ℝ] ad) (cLoc : V → ad →L[ℝ] ad),
      ContDiffOn ℝ ∞ gLoc W → (∀ x ∈ W, (gLoc x).PosDef) →
      (∀ i, ContDiffOn ℝ ∞ (bLoc i) W) → ContDiffOn ℝ ∞ cLoc W →
      let mW := vol.restrict W;
      let LW := Lp ad 2 mW;
      let Test := fun (v : V → ad) => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
      let Qflat := fun (v : V → ad) x =>
        -(∑ j : Fin 4, ∑ i : Fin 4, delta j (delta i (fun y => mi (gLoc y) i j • v y)) x) -
          (∑ i : Fin 4, delta i (fun y => (bLoc i y).adjoint (v y)) x) + (cLoc x).adjoint (v x);
      ∃ (r R : ℝ) (χ η : V → ℝ),
        let Q := Metric.closedBall x₀ R;
        let mQ := vol.restrict Q;
        let LQ := Lp Cf 2 mQ;
        let Z := LQ × ((Fin 4 → LQ) × (Fin 4 → Fin 4 → LQ));
        0 < r ∧ r < R ∧ IsCompact Q ∧ Q ⊆ W ∧
        ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
        (∀ x ∈ Metric.ball x₀ r, χ x = 1) ∧
        tsupport χ ⊆ interior {x | η x = 1} ∧
        tsupport χ ⊆ interior Q ∧ tsupport η ⊆ interior Q ∧
        (∀ (k : ℤ) (x : V), χ (ASDAdjoint.deckCoordinates ν k x) = χ x ∧
          η (ASDAdjoint.deckCoordinates ν k x) = η x) ∧
        ∃ (read : X →L[ℝ] Z) (Rloc : (LW × (LW × (Fin 4 → LW))) →L[ℝ] X),
          (∀ (a : Core) (x : X),
            x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
            ∀ theta : V → Cf, ContDiffOn ℝ ∞ theta U →
              (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → V),
                theta z.val v = C.fiberIsometry z
                  (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                    (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
              (fun z : V => (read x).1 z) =ᵐ[mQ] theta ∧
              (∀ i : Fin 4, (fun z : V => (read x).2.1 i z) =ᵐ[mQ]
                (fun z => fderiv ℝ theta z (D i))) ∧
              ∀ i j : Fin 4, (fun z : V => (read x).2.2 i j z) =ᵐ[mQ]
                (fun z => fderiv ℝ (fun y => fderiv ℝ theta y (D j)) z (D i))) ∧
          (∀ (u y : LW) (du : Fin 4 → LW),
            let x := Rloc (u,y,du);
            ∃ a : ℕ → Core,
              (∀ n (p : P), p.val ∉ ASDGeometry.uniformizingMap G ν C.chart '' Q →
                (a n).val.val p = 0) ∧
              Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 (a n))
                atTop (𝓝 x.val)) ∧
          ∀ (u y : LW) (du : Fin 4 → LW),
            (∀ (k : ℤ), (fun x : V => u (ASDAdjoint.deckCoordinates ν k x)) =ᵐ[mQ]
              fun x => C.isotropy k (u x)) →
            (∀ v, Test v →
              (∫ x : V, inner ℝ (u x) (Qflat v x) ∂mW) =
                ∫ x : V, inner ℝ (y x) (v x) ∂mW) →
            (∀ i v, Test v →
              (∫ x : V, inner ℝ (du i x) (v x) ∂mW) =
                -(∫ x : V, inner ℝ (u x) (delta i v x) ∂mW)) →
            (fun z : V => (read (Rloc (u,y,du))).1 z) =ᵐ[mQ]
              fun z => ContinuousMultilinearMap.uncurry0 ℝ V (χ z • u z)

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev V4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev Color := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)
private abbrev Tensor0 := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V4) Ad
private abbrev DeckType := (V4 ≃ₗᵢ[ℝ] V4) × (Ad ≃ₗᵢ[ℝ] Ad)

private def openCell : Set V4 :=
  {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi}

private theorem openCell_open : IsOpen openCell := by
  have he : openCell = ⋂ i : Fin 4, (fun z : V4 => z.ofLp i) ⁻¹' Ioo (-Real.pi) Real.pi := by
    ext z
    simp only [openCell, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem openCell_zero : (0 : V4) ∈ openCell := by
  intro i
  change (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi
  exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩

private theorem density_one {X : Type} [MeasurableSpace X] (m : Measure X) :
    m.withDensity (fun _ => ENNReal.ofReal (1 : ℝ)) = m := by
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul]

private theorem pairing_congr_left {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (m : Measure V4) {f g : V4 → F} (h : f =ᵐ[m] g) (q : V4 → F) :
    (∫ x, inner ℝ (f x) (q x) ∂m) = ∫ x, inner ℝ (g x) (q x) ∂m :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun z => inner ℝ z (q x)) hx)

private theorem inverse_read_ae {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} {g : B → A} {m : Measure A} {n : Measure B} {W : Set A} {c : ℝ≥0∞}
    (hEmb : MeasurableEmbedding f) (hMap : MeasurePreserving f (m.restrict W) (c • n))
    (hc : c ≠ 0) (hInv : LeftInverse g f) {p : A → Prop} (hp : ∀ᵐ x ∂m, p x) :
    ∀ᵐ y ∂n, p (g y) := by
  have hpW : ∀ᵐ x ∂m.restrict W, p (g (f x)) := by
    filter_upwards [ae_mono Measure.restrict_le_self hp] with x hx
    simpa only [hInv x] using hx
  have hBack := (hEmb.ae_map_iff (p := fun y => p (g y))).mpr hpW
  rwa [hMap.map_eq, Measure.ae_ennreal_smul_measure_eq hc] at hBack

private theorem tensor0_deck_value (h : DeckType) (a : Ad) :
    fullCoverTensorDeckValue 0 h (ContinuousMultilinearMap.uncurry0 ℝ V4 a) =
      ContinuousMultilinearMap.uncurry0 ℝ V4 (h.2 a) := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

private theorem average_exact_rank_zero (Γ : Subgroup DeckType) [Fintype Γ]
    (m : Measure V4) (f q : V4 → Tensor0)
    (h : ∀ γ : Γ, (fun x : V4 => fullCoverTensorDeckValue 0 γ.val (f (γ.val.1.symm x))) =ᵐ[m] q) :
    fullCoverTensorDeckAverage 0 Γ f =ᵐ[m] q := by
  have hAll : ∀ᵐ x ∂m, ∀ γ : Γ, fullCoverTensorDeckValue 0 γ.val (f (γ.val.1.symm x)) = q x :=
    ae_all_iff.mpr h
  refine hAll.mono fun x hx => ?_
  unfold fullCoverTensorDeckAverage
  rw [show (∑ γ : Γ, fullCoverTensorDeckTransform 0 γ.val f x) = ∑ _ : Γ, q x by
    apply Finset.sum_congr rfl
    intro γ _
    exact hx γ]
  have hc : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hc,one_smul]

run_cmd recordBoundary "ACTUAL_INVERSE_MEASURE_READ_AND_RANK_ZERO_AVERAGE"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_weak_solution_returns_with_original_native_second_order_jets : literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro hGeom hAdj hTan s basePoint W hW hxW hWU X hX gLoc bLoc cLoc hg hPos hb hc
  let V := Model 4
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
  let ad := ASDAdjoint.AdjointModel
  let vol : Measure V := volume
  let mW := vol.restrict W
  let LW := Lp ad 2 mW
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  obtain ⟨_,_,_,Γ,hFin,hFrom,hInto,hFix,_,hGroupBall⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s
  letI : Fintype Γ := hFin
  have hIntoForChoice := hInto
  choose deckElem hDeckGeom hDeckColor using hIntoForChoice
  let deck (j : ℤ) : V ≃ₗᵢ[ℝ] V := (deckElem j).val.1
  have hDeck (j : ℤ) : deck j x₀ = x₀ := (hFix (deckElem j)).1
  let iso : ad ≃ₗᵢ[ℝ] Color := (stdOrthonormalBasis ℝ ad).repr
  let ads : Color ≃ₗᵢ[ℝ] ad := iso.symm
  let eps : ℝ := 1 / 32
  have heps : 0 < eps := by norm_num [eps]
  have hEpsSmall : eps < 1 / 16 := by norm_num [eps]
  obtain ⟨L,hUhat,h0,hNorm,hGhat,hGPos,hBhat,hChat,hJac,hVol,_,hSmall⟩ :=
    OriginalASDSamePhysicalGreenAndFirstJetsNormalizeToThePeriodicCell.the_same_physical_weak_data_normalize_affinely_with_the_literal_operator_and_first_jets
      ad Color iso W x₀ hW hxW gLoc bLoc cLoc hg hPos hb hc deck hDeck eps heps hEpsSmall
  let coord (x : V) := x₀ + L x
  let back (x : V) := L.symm (x - x₀)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let Uhat := coord ⁻¹' W
  let ghat (x : V) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    ∑ k : Fin 4, ∑ l : Fin 4, (L (dir i)).ofLp k * gLoc (coord x) k l * (L (dir j)).ofLp l
  let bhat (i : Fin 4) (x : V) : Color →L[ℝ] Color := ∑ j : Fin 4, (L.symm (dir j)).ofLp i •
    (iso.toContinuousLinearMap.comp ((bLoc j (coord x)).comp ads.toContinuousLinearMap))
  let chat (x : V) : Color →L[ℝ] Color :=
    iso.toContinuousLinearMap.comp ((cLoc (coord x)).comp ads.toContinuousLinearMap)
  let Qflat (v : V → ad) (x : V) : ad :=
    -(∑ j : Fin 4, ∑ i : Fin 4, fderiv ℝ
      (fun z => fderiv ℝ (fun y => (gLoc y)⁻¹ i j • v y) z (dir i)) x (dir j)) -
    (∑ i : Fin 4, fderiv ℝ (fun y => (bLoc i y).adjoint (v y)) x (dir i)) + (cLoc x).adjoint (v x)
  let Qhat (v : V → Color) (x : V) : Color := iso (Qflat (fun y => ads (v (back y))) (coord x))
  let cellRegion := Uhat ∩ openCell
  have hRegion : IsOpen cellRegion := hUhat.inter openCell_open
  have hCenter : (0 : V) ∈ cellRegion := ⟨h0,openCell_zero⟩
  run_tac liftM (recordBoundary "ONE_B1309_NORMALIZATION_AND_EXACT_FIBER_ISOMETRY")
  obtain ⟨Vnear,hVnear,hNear0,_,_,_,hSolveK⟩ :=
    OriginalASDNormalizedPhysicalWeakBodyHasItsActualLocalizedPeriodicH2Solution.same_actual_normalized_physical_weak_input_has_periodic_H2_value_and_forcing
      ASDDomains.coefficientDimension cellRegion 0 hRegion hCenter inter_subset_right ghat bhat chat
      (hGhat.mono inter_subset_left) (fun x hx => hGPos x hx.1) hNorm
      (fun i => (hBhat i).mono inter_subset_left) (hChat.mono inter_subset_left) eps heps hEpsSmall
  run_tac liftM (recordBoundary "ORIGINAL_B1179_V_NEIGHBORHOOD")
  obtain ⟨Vsmall,r,R,χ,η,_,_,_,hSmallSub,_,hr,hrR,hQcompact,hQW,hQboxOpen,hKsmall,_,
    hχ,hη,hχOne,hNested,hχQ,hηQ,hInv,hχNorm,hχK,hχO,hQcont,hGreen,hWeakNorm⟩ :=
    hSmall Vnear hVnear hNear0
  run_tac liftM (recordBoundary "B1309_RETURNS_IN_THE_EXACT_B1179_V")
  let Q := Metric.closedBall x₀ R
  let Kcell := back '' Q
  let O := interior Kcell
  let mK := vol.restrict Kcell
  let mO := vol.restrict O
  let mQ := vol.restrict Q
  have hR : 0 < R := hr.trans hrR
  have hKcompact : IsCompact Kcell :=
    hQcompact.image (L.symm.continuous.comp (continuous_id.sub continuous_const))
  have hKnear : Kcell ⊆ Vnear := hKsmall.trans (subset_closure.trans (hSmallSub.trans inter_subset_right))
  have hOopen : IsOpen O := isOpen_interior
  have hOsub : O ⊆ Kcell := interior_subset
  obtain ⟨_,_,_,_,_,_,aPer,bPer,cPer,_,_,_,_,_,_,_,hPphys,
    _Au,_Bu,_Bs,_Cu,_Cs,_hAu,_hAuRead,_hBuRead,_hBsRead,_hCuRead,_hCsRead,
    J0,D0,T0,hJ0,hD0,hT0,hSolveO⟩ := hSolveK Kcell hKcompact hKnear
  run_tac liftM (recordBoundary "SAME_PERIODIC_COEFFICIENTS_AND_FOURIER_MAPS")
  obtain ⟨ret,Mχ,_,_,Solve,hRet,hMχ,_,_,_,_,hSolve⟩ :=
    hSolveO O (χ ∘ coord) hOopen hOsub hχNorm hχK hχO
  run_tac liftM (recordBoundary "SAME_B1179_NEIGHBORHOOD_CUTOFFS_AND_PERIODIC_SOLVER")
  obtain ⟨_,_,hBackPres,_,_,Transfer,_,_,_,_,_,_,hInput⟩ :=
    OriginalASDAffineH2InputUsesTheSameBoundedSixSlotTransfer.the_literal_affine_restriction_is_linear_on_the_same_six_actual_L2_inputs
      ad Color iso x₀ L hJac hVol W Q hW.measurableSet hQcompact.isClosed.measurableSet hQW
  run_tac liftM (recordBoundary "ACTUAL_B1313_LINEAR_SIX_SLOT_TRANSFER")
  let boxHalf : Set V := {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi}
  have hQbox : Q ⊆ coord '' boxHalf := hQboxOpen.trans (image_mono fun x hx i => ⟨(hx i).1,(hx i).2.le⟩)
  have hQU : Q ⊆ U := hQW.trans hWU
  have hGroup (γ : Γ) : MapsTo (γ.val.1 : V → V) Q Q ∧
      MeasurePreserving (γ.val.1.symm : V → V) mQ mQ :=
    (hGroupBall R hR).2 γ
  obtain ⟨read,hRead,hRestore⟩ :=
    OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots.the_same_native_return_and_forward_read_agree_in_all_literal_chart_jet_slots
      S hGeom hAdj hTan s basePoint Q hQcompact hQU X hX
  obtain ⟨Restore,hReturned⟩ :=
    hRestore ads x₀ L hJac hVol hQbox Γ hGroup hInto η hη (hηQ.trans interior_subset) J0 D0 T0 hJ0 hD0 hT0
  let Rloc := Restore.comp (Solve.comp Transfer)
  have hχInv (j : ℤ) (x : V) :
      χ (ASDAdjoint.deckCoordinates ν j x) = χ x ∧ η (ASDAdjoint.deckCoordinates ν j x) = η x := by
    have h : deck j x = ASDAdjoint.deckCoordinates ν j x := hDeckGeom j x
    exact ⟨(congrArg χ h).symm.trans (hInv j x).1,(congrArg η h).symm.trans (hInv j x).2⟩
  refine ⟨r,R,χ,η,hr,hrR,hQcompact,hQW,hχ,hη,hχOne,hNested,hχQ,hηQ,hχInv,
    read,Rloc,hRead,?_,?_⟩
  · intro u y du
    exact (hReturned (Solve (Transfer (u,y,du)))).2.2.2
  run_tac liftM (recordBoundary "ACTUAL_B1181_NATIVE_READ_AND_SUPPORTED_CORE_RETURN")
  intro u y du hEquiv hWeak hJet
  let tile := Transfer (u,y,du)
  let f := Solve tile
  let TestO (v : V → Color) : Prop := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O
  let mPhys := mO.withDensity (fun _ => ENNReal.ofReal (1 : ℝ))
  have hmPhys : mPhys = mO := density_one mO
  have hmOK : mO ≤ mK := Measure.restrict_mono hOsub le_rfl
  have hURaw := hWeakNorm (fun x => u x) (fun x => y x) (fun i x => du i x)
    (Lp.memLp u) (Lp.memLp y) (fun i => Lp.memLp (du i)) hWeak hJet
  have hReadU : (fun x : V => tile.1 x) =ᵐ[mO] (fun x => iso (u (coord x))) :=
    (hInput u y du).1.filter_mono (ae_mono hmOK)
  have hReadG : (fun x : V => tile.2.1 x) =ᵐ[mO] (fun x => iso (y (coord x))) :=
    (hInput u y du).2.1.filter_mono (ae_mono hmOK)
  have hReadD (i : Fin 4) : (fun x : V => tile.2.2 i x) =ᵐ[mO]
      (fun x => iso (∑ j : Fin 4, (L (dir i)).ofLp j • du j (coord x))) :=
    ((hInput u y du).2.2 i).filter_mono (ae_mono hmOK)
  have hUP : MemLp (fun x : V => tile.1 x) 2 mPhys := by
    rw [hmPhys]
    exact (Lp.memLp tile.1).mono_measure hmOK
  have hGP : MemLp (fun x : V => tile.2.1 x) 2 mPhys := by
    rw [hmPhys]
    exact (Lp.memLp tile.2.1).mono_measure hmOK
  let df (i : Fin 4) (f : V → Color) (x : V) := fderiv ℝ f x (dir i)
  let Pper (f : V → Color) (x : V) :=
    -(∑ i : Fin 4, df i (df i f) x) +
      (∑ i : Fin 4, ∑ j : Fin 4, aPer i j x • df i (df j f) x) +
      (∑ i : Fin 4, bPer i x (df i f x)) + cPer x (f x)
  let Phat (f : V → Color) (x : V) :=
    -(∑ i : Fin 4, ∑ j : Fin 4, (ghat x)⁻¹ i j • df i (df j f) x) +
      (∑ i : Fin 4, bhat i x (df i f x)) + chat x (f x)
  have hPrimalGreen (f v : V → Color) (hf : TestO f) (hv : TestO v) :
      (∫ x : V, inner ℝ (Pper f x) (v x) ∂mPhys) = ∫ x : V, inner ℝ (f x) (Qhat v x) ∂mPhys := by
    rw [hmPhys]
    have hPair : Pper f =ᵐ[mO] Phat f :=
      (ae_restrict_mem hOopen.measurableSet).mono fun x hx => hPphys f x (hOsub hx)
    exact (pairing_congr_left mO hPair v).trans (hGreen f v hf hv)
  have hWeakP (v : V → Color) (hv : TestO v) :
      (∫ x : V, inner ℝ (tile.1 x) (Qhat v x) ∂mPhys) = ∫ x, inner ℝ (tile.2.1 x) (v x) ∂mPhys := by
    rw [hmPhys]
    exact (pairing_congr_left mO hReadU (Qhat v)).trans
      ((hURaw.2.2.2.1 v hv).trans (pairing_congr_left mO hReadG v).symm)
  have hWeakD (i : Fin 4) (v : V → Color) (hv : TestO v) :
      (∫ x : V, inner ℝ (tile.2.2 i x) (v x) ∂mO) =
        -(∫ x : V, inner ℝ (tile.1 x) (fderiv ℝ v x (dir i)) ∂mO) :=
    (pairing_congr_left mO (hReadD i) v).trans
      ((hURaw.2.2.2.2 i v hv).trans (congrArg Neg.neg
        (pairing_congr_left mO hReadU (fun x => fderiv ℝ v x (dir i))).symm))
  run_tac liftM (recordBoundary "ORIGINAL_NORMALIZED_WEAK_TEST_PREMISES")
  have hSolved := hSolve (fun _ => (1 : ℝ)) contDiffOn_const (fun _ _ => zero_lt_one) Qhat
    hQcont hPrimalGreen tile.1 tile.2.1 tile.2.2 hUP hGP hWeakP hWeakD
  run_tac liftM (recordBoundary "ACTUAL_PERIODIC_J_VALUE_FOR_THE_SAME_INPUT")
  let Tor := UnitAddTorus (Fin 4)
  let muT := (volume : Measure Tor)
  let physRead (z : Tor) : V := WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let tau (x : V) (i : Fin 4) : UnitAddCircle := (((back x).ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle)
  let mass := ((2 * Real.pi)^4)⁻¹ * jac⁻¹
  obtain ⟨hChart,hChartMap,hTauLeft,hTauRight,_⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      Color x₀ L hJac hVol Q hQcompact hQbox
  have hMass : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hJac)
  let Ktor := physRead ⁻¹' Kcell
  have hJvalue : (fun z : Tor => J0 f z) =ᵐ[muT]
      fun z => χ (coord (physRead z)) • Ktor.indicator (fun z => tile.1 (physRead z)) z := by
    filter_upwards [hMχ (ret tile.1),hRet tile.1] with z hz hRetz
    change J0 f z = _
    rw [show J0 f = Mχ (ret tile.1) from hSolved.1]
    exact hz.trans (congrArg (χ (coord (physRead z)) • ·) hRetz)
  have hInverse : LeftInverse tau (coord ∘ physRead) := hTauLeft
  have hHaarMeasure : MeasurePreserving (coord ∘ physRead)
      (muT.restrict ((coord ∘ physRead) ⁻¹' Q)) (ENNReal.ofReal mass • mQ) := hChartMap
  have hJT := inverse_read_ae (g := tau) hChart hHaarMeasure
    (ENNReal.ofReal_pos.mpr hMass).ne' hInverse hJvalue
  run_tac liftM (recordBoundary "EXACT_HAAR_INVERSE_CARRIES_THE_SAME_SOLVED_VALUE")
  have hUT := hBackPres.quasiMeasurePreserving.ae ((hInput u y du).1)
  rw [Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (inv_pos.mpr hJac)).ne'] at hUT
  have hCoordInj : Injective coord := fun a b hab => L.injective (add_left_cancel hab)
  have hCB (x : V) : coord (back x) = x := by
    change x₀ + L (L.symm (x - x₀)) = _
    rw [L.apply_symm_apply]
    abel
  have hRound (x : V) (hx : x ∈ Q) : physRead (tau x) = back x :=
    hCoordInj ((hTauRight x hx).trans (hCB x).symm)
  have hEtaChi (x : V) : η x * χ x = χ x := by
    by_cases hx : χ x = 0
    · simp only [hx,mul_zero]
    · have hPlateau : x ∈ interior {y : V | η y = 1} := hNested (subset_tsupport χ hx)
      have hEta : x ∈ {y : V | η y = 1} := interior_subset hPlateau
      change η x = 1 at hEta
      rw [hEta,one_mul]
  let val (x : V) : Tensor0 := ContinuousMultilinearMap.uncurry0 ℝ V (ads (η x • J0 f (tau x)))
  let target (x : V) : Tensor0 := ContinuousMultilinearMap.uncurry0 ℝ V (χ x • u x)
  have hVal : val =ᵐ[mQ] target := by
    filter_upwards [ae_restrict_mem hQcompact.isClosed.measurableSet,hJT,hUT] with x hx hJx hUx
    have hKx : physRead (tau x) ∈ Kcell := (hRound x hx).symm ▸ mem_image_of_mem back hx
    have hJx' : J0 f (tau x) = χ x • tile.1 (back x) := by
      change J0 f (tau x) = χ (coord (physRead (tau x))) •
        Set.indicator Ktor (fun z => tile.1 (physRead z)) (tau x) at hJx
      rw [Set.indicator_of_mem (show tau x ∈ Ktor from hKx), hRound x hx, hCB] at hJx
      exact hJx
    have huBack : tile.1 (back x) = iso (u x) := by
      change tile.1 (back x) = iso (u (coord (back x))) at hUx
      rwa [hCB] at hUx
    change ContinuousMultilinearMap.uncurry0 ℝ V (ads (η x • J0 f (tau x))) = _
    rw [hJx',huBack,smul_smul,hEtaChi,map_smul]
    exact congrArg (fun z => ContinuousMultilinearMap.uncurry0 ℝ V (χ x • z)) (iso.symm_apply_apply (u x))
  have hFixed (γ : Γ) :
      (fun x : V => fullCoverTensorDeckValue 0 γ.val (val (γ.val.1.symm x))) =ᵐ[mQ] target := by
    obtain ⟨j,hj,hjColor⟩ := hFrom γ
    have hAt := (hGroup γ).2.quasiMeasurePreserving.ae ((hEquiv j).and hVal)
    filter_upwards [hAt] with x hx
    let z := γ.val.1.symm x
    have huE : u x = γ.val.2 (u z) := by
      have hxRead : ASDAdjoint.deckCoordinates ν j z = x := (hj z).symm.trans (γ.val.1.apply_symm_apply x)
      exact (congrArg u hxRead).symm.trans (hx.1.trans (hjColor (u z)).symm)
    have hχE : χ x = χ z := by
      have hxRead : ASDAdjoint.deckCoordinates ν j z = x := (hj z).symm.trans (γ.val.1.apply_symm_apply x)
      exact (congrArg χ hxRead).symm.trans (hχInv j z).1
    change fullCoverTensorDeckValue 0 γ.val (val z) = target x
    rw [show val z = target z from hx.2]
    change fullCoverTensorDeckValue 0 γ.val (ContinuousMultilinearMap.uncurry0 ℝ V (χ z • u z)) =
      ContinuousMultilinearMap.uncurry0 ℝ V (χ x • u x)
    rw [tensor0_deck_value,map_smul,← huE,← hχE]
  exact (hReturned f).1.trans (average_exact_rank_zero Γ mQ val target hFixed)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_weak_solution_returns_with_original_native_second_order_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGreenSolutionHasItsNativeLocalizedH2Return
