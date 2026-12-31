import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedEndCutoffHasItsCovariantTimeCommutator
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightedEndUsesItsActualTimeCutoffAndDrift

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1228:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem transition_derivative_support (f : ℝ → ℝ) (a b : ℝ)
    (hLow : ∀ x ≤ 2, f x = a) (hHigh : ∀ x, 3 ≤ x → f x = b) :
    tsupport (deriv f) ⊆ Icc 2 3 ∧ tsupport (deriv (deriv f)) ⊆ Icc 2 3 := by
  let K : Set ℝ := Icc 2 3
  have hClosed : IsClosed K := isClosed_Icc
  have first_zero (x : ℝ) (hx : x ∉ K) : deriv f x = 0 := by
    have hChoice : x < 2 ∨ 3 < x := by simpa only [K, mem_Icc, not_and_or, not_le] using hx
    rcases hChoice with hx | hx
    · have hGerm : f =ᶠ[𝓝 x] (fun _ => a) := by
        filter_upwards [Iio_mem_nhds hx] with y hy using hLow y (le_of_lt hy)
      exact hGerm.deriv_eq.trans (deriv_const x a)
    · have hGerm : f =ᶠ[𝓝 x] (fun _ => b) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using hHigh y (le_of_lt hy)
      exact hGerm.deriv_eq.trans (deriv_const x b)
  have second_zero (x : ℝ) (hx : x ∉ K) : deriv (deriv f) x = 0 := by
    have hGerm : deriv f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hClosed.isOpen_compl.mem_nhds hx] with y hy using first_zero y hy
    exact hGerm.deriv_eq.trans (deriv_const x 0)
  exact ⟨closure_minimal (fun x hx => by
    by_contra h
    exact hx (first_zero x h)) hClosed,
    closure_minimal (fun x hx => by
      by_contra h
      exact hx (second_zero x h)) hClosed⟩

private theorem coordinate_operator_germ
    {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (q : Fin 4 → Fin 4 → ℝ) (dir : Fin 4 → V)
    (L : Fin 4 → A →L[ℝ] A) (Z : A →L[ℝ] A) {x : V}
    {f g : V → A} (h : f =ᶠ[𝓝 x] g) :
    let read := fun (r : V → A) =>
      -(∑ i : Fin 4, ∑ j : Fin 4, q i j • fderiv ℝ (fun y => fderiv ℝ r y (dir j)) x (dir i)) +
        (∑ i : Fin 4, L i (fderiv ℝ r x (dir i))) + Z (r x);
    read f = read g := by
  intro read
  have hFirst : fderiv ℝ f x = fderiv ℝ g x := h.fderiv_eq
  have hSecond (j : Fin 4) :
      fderiv ℝ (fun y => fderiv ℝ f y (dir j)) x =
        fderiv ℝ (fun y => fderiv ℝ g y (dir j)) x := by
    have hJet : (fun y => fderiv ℝ f y (dir j)) =ᶠ[𝓝 x] (fun y => fderiv ℝ g y (dir j)) :=
      (h.fderiv (𝕜 := ℝ)).mono fun _ hp => DFunLike.congr_fun hp (dir j)
    exact hJet.fderiv_eq
  dsimp only [read]
  simp only [hFirst, hSecond, h.eq_of_nhds]

private theorem cutoff_commutator_of_germ
    {V A : Type*} [TopologicalSpace V] [SMul ℝ A] [Sub A]
    (N : (V → A) → V → A) (cut profile : V → ℝ) (f : V → A) (x : V)
    (hLocal : ∀ r s : V → A, r =ᶠ[𝓝 x] s → N r x = N s x)
    (hCut : cut =ᶠ[𝓝 x] profile) :
    N (fun y => cut y • f y) x - cut x • N f x =
      N (fun y => profile y • f y) x - profile x • N f x := by
  have hG : (fun y => cut y • f y) =ᶠ[𝓝 x] (fun y => profile y • f y) :=
    hCut.mono fun y h => congrArg (fun a : ℝ => a • f y) h
  rw [hLocal _ _ hG, hCut.eq_of_nhds]

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_actual_end_and_body_cutoffs_have_the_original_regular_drift_commutators :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  let cylinder := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let χ := fun t : ℝ => Real.sin (angle t);
  let ζ := fun t : ℝ => Real.cos (angle t);
  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
  (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
  (∀ t : ℝ, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
  (∀ t : ℝ, t ≤ 2 → χ t = 0 ∧ ζ t = 1) ∧
  (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) ∧
  tsupport χ ⊆ Set.Ioi 1 ∧
  tsupport (deriv χ) ⊆ Set.Icc 2 3 ∧ HasCompactSupport (deriv χ) ∧
  tsupport (deriv ζ) ⊆ Set.Icc 2 3 ∧
  tsupport (deriv (deriv χ)) ⊆ Set.Icc 2 3 ∧
  tsupport (deriv (deriv ζ)) ⊆ Set.Icc 2 3 ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e x, 0 ≤ endWeight e x ∧ endWeight e x ≤ 1) ∧
    (∀ x, 0 ≤ bodyWeight x ∧ bodyWeight x ≤ 1) ∧
    (∀ e (z : UnitS3 × Completion.PositiveTime),
      endWeight e (cylinder e z) = χ z.2.val ∧ endWeight (!e) (cylinder e z) = 0 ∧
      bodyWeight (cylinder e z) = ζ z.2.val) ∧
    (∀ (x : M), x ∉ Set.range (cylinder false) ∪ Set.range (cylinder true) →
      bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ (x : M), bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) ∧
    tsupport bodyWeight ⊆ {x : M | height x ≤ 3} ∧
    (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) ∧
    ∀ (s : Completion.Surface disk) (endSide : Bool),
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let V := Model 4;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let em := cylinder endSide;
      let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
      let time := height ∘ F;
      let κ := @ite ℝ (reducible endSide) (Classical.propDecidable _) (-(S.delta endSide)) 0;
      let cEnd := endWeight endSide ∘ F;
      let cBody := bodyWeight ∘ F;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
        ASDAdjoint.coverPoint ν C.chart z;
      let EndA := ad →L[ℝ] ad;
      ∃ w : V → ℝ, ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) ∧
        Set.EqOn w (fun x => Real.exp (κ * time x)) O ∧
        Set.EqOn (fun x => (w x)⁻¹) (fun x => Real.exp (-κ * time x)) O ∧
      ∃ (gc : SmoothMetric (n := 4) (Model 4))
          (B : Model 4 → Model 4 →L[ℝ] ad →L[ℝ] ad),
        ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
          gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
            (ASDAdjoint.coverTangent ν C.chart z v)) ∧
        let gram := fun x : Model 4 => (fun i j : Fin 4 =>
          gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
        let Γ := fun (i j k : Fin 4) (x : Model 4) =>
          (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
        let I := ContinuousLinearMap.id ℝ ad;
        let Bφ := fun (i : Fin 4) (x : Model 4) =>
          B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
        let lower := fun (k : Fin 4) (x : Model 4) =>
          (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
        let zero := fun x : Model 4 =>
          (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
              ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);
        ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
        (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
        (∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
          CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
            θ z.val = C.fiberIsometry z (T (pc z) 0)) →
          ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
            C.fiberIsometry z (((S.weight (pc z))⁻¹) •
                scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
              -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z.val)) i j) •
                  fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z.val (dir i)) +
              (∑ i : Fin 4, lower i z.val (fderiv ℝ θ z.val (dir i))) + zero z.val (θ z.val)) ∧
        let m := fun (x u v : V) =>
          gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
        let gi := fun x => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x);
        let N := fun (f : V → ad) (x : V) =>
          -(∑ i : Fin 4, ∑ j : Fin 4, gi x i j •
            fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
          (∑ i : Fin 4, lower i x (fderiv ℝ f x (dir i))) + zero x (f x);
        IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
        (∀ x ∈ O, ∀ u v : V,
          (fderiv ℝ (fderiv ℝ time) x) u v =
            fderiv ℝ time x (originalCoverChristoffelLinear gc x u v)) ∧
        ∃ T : V → V,
          ContDiffOn ℝ ∞ T O ∧
          (∀ x ∈ O, ∀ v, m x (T x) v = fderiv ℝ time x v) ∧
          (∀ x ∈ O, m x (T x) (T x) = 1 ∧ fderiv ℝ time x (T x) = 1) ∧
          (∀ x ∈ O, ∀ v, fderiv ℝ T x v + originalCoverChristoffelLinear gc x v (T x) = 0) ∧
          (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ O →
            ∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val → em p = F z.val →
              ∀ hp : em p ∉ Set.range (Completion.surfaceMap disk),
                ∃ h : ASDGeometry.endPoint G endSide p hp = ASDAdjoint.coverPoint ν C.chart z,
                  Eq.mp (congrArg (fun q : P => TangentSpace (𝓡 4) q) h)
                    (ASDGeometry.endVector G endSide p hp (0,1)) =
                    ASDAdjoint.coverTangent ν C.chart z (T z.val)) ∧
          Set.EqOn cEnd (χ ∘ time) O ∧ Set.EqOn cBody (ζ ∘ time) O ∧
          (∀ x ∈ O, (w x)⁻¹ * fderiv ℝ w x (T x) = κ ∧
            fderiv ℝ (fun y => (w y)⁻¹) x (T x) = (-κ) * (w x)⁻¹) ∧
          let covTime := fun (f : V → ad) (x : V) =>
            fderiv ℝ f x (T x) + B x (T x) (f x) + κ • f x;
          let comm := fun (cut : V → ℝ) (f : V → ad) x =>
            N (fun y => cut y • f y) x - cut x • N f x;
          ∀ (f : V → ad), ContDiffOn ℝ ∞ f O → ∀ x ∈ O,
            comm cEnd f x = -(deriv (deriv χ) (time x) • f x) -
              (2 * deriv χ (time x)) • covTime f x ∧
            comm cBody f x = -(deriv (deriv ζ) (time x) • f x) -
              (2 * deriv ζ (time x)) • covTime f x ∧
            (time x ∉ Set.Icc (2 : ℝ) 3 → comm cEnd f x = 0 ∧ comm cBody f x = 0) := by
  classical
  intro K disk ν omega S G P V0 M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref ad hS reducible hReg cylinder height angle χ ζ
  obtain ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hχDSupp,hχDCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,hOutside,
    hSquares,hBodySupp,hEndSupp,hCharts⟩ :=
    OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets.the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets
      S hS
  have hχTransition : tsupport (deriv χ) ⊆ Icc 2 3 ∧ tsupport (deriv (deriv χ)) ⊆ Icc 2 3 :=
    transition_derivative_support χ 0 1 (fun t ht => (hLow t ht).1) (fun t ht => (hHigh t ht).1)
  have hζTransition : tsupport (deriv ζ) ⊆ Icc 2 3 ∧ tsupport (deriv (deriv ζ)) ⊆ Icc 2 3 :=
    transition_derivative_support ζ 1 0 (fun t ht => (hLow t ht).2) (fun t ht => (hHigh t ht).2)
  refine ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hχDSupp,hχDCompact,
    hζTransition.1,hχTransition.2,hζTransition.2,endWeight,bodyWeight,hEndSmooth,hBodySmooth,
    hBodyCompact,hEndRange,hBodyRange,hAtEnd,hOutside,hSquares,hBodySupp,hEndSupp,?_⟩
  run_tac liftM (recordBoundary "SAME_AMBIENT_CUTOFF_PROFILES")
  have hRegular :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS reducible hReg
  intro s endSide C U V F em O time κ cEnd cBody dir pc EndA
  obtain ⟨w,hw,hRead,_,hPos,_,hEnd⟩ := hRegular.2.2.2 s
  obtain ⟨_,_,hExp,hInv,hDrift⟩ := hEnd endSide
  obtain ⟨_,hCutEnd⟩ := (hCharts s).2.2.2.2 endSide
  have hEndEq : Set.EqOn cEnd (χ ∘ time) O := hCutEnd.2.2.2.1
  have hBodyEq : Set.EqOn cBody (ζ ∘ time) O := hCutEnd.2.2.2.2.1
  refine ⟨w,hw,hPos,hRead,hExp,hInv,?_⟩
  obtain ⟨gc,B,hConn,hMetric,hCoeff⟩ :=
    OriginalASDActualWeightedEndCutoffHasItsCovariantTimeCommutator.actual_weight_normalized_end_operator_has_its_literal_time_cutoff_commutator
      S hS hRegular.2.1 s endSide w hw hPos hRead
  obtain ⟨hGram,hGramPos,hLower,hZero,hFull⟩ := hCoeff
  run_tac liftM (recordBoundary "SAME_WEIGHT_AND_PARENT_COEFFICIENTS")
  let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let x₀ : V := C.chart.chart.symm (Completion.surfaceMap disk s)
  have hx₀ : x₀ ∈ U :=
    (OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s).1
  have hxcl : x₀ ∈ closure Ω := actual_full_source_subset_closure_off_axis ν C.chart hx₀
  obtain ⟨xOff,hOff⟩ := closure_nonempty_iff.mp ⟨x₀,hxcl⟩
  let zOff : Ω := ⟨xOff,hOff⟩
  let a0 : ASDAdjoint.CovariantTensor E 0 := 0
  let θ0 : V → ad := 0
  have hA0 : CovariantSobolev.SmoothTensor ad a0 :=
    CovariantSobolev.SmoothTensor_zero ad 0
  have hθ0 : ContDiffOn ℝ ∞ θ0 U := contDiffOn_const
  have hRead0 (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
      θ0 z.val = C.fiberIsometry z (a0 (pc z) 0) := by
    simp only [θ0,a0,Pi.zero_apply,zero_apply,map_zero]
  have hSample := hFull a0 θ0 hA0 hθ0 hRead0 zOff
  obtain ⟨hOpen,hTime,hHess,T,hT,hDual,hUnit,hParallel,hPhysical,hFormula⟩ := hSample.2
  run_tac liftM (recordBoundary "ACTUAL_OFF_AXIS_TEST_EXPOSES_SAME_OPERATOR")
  have hDriftT (x : V) (hx : x ∈ O) :
      (w x)⁻¹ * fderiv ℝ w x (T x) = κ ∧
        fderiv ℝ (fun y => (w y)⁻¹) x (T x) = (-κ) * (w x)⁻¹ := by
    have h := hDrift x hx (T x)
    simpa only [(hUnit x hx).2,mul_one] using h
  refine ⟨gc,B,hConn,hMetric,?_⟩
  intro gram Γ I Bφ lower zero
  refine ⟨hGram,hGramPos,hLower,hZero,?_,?_⟩
  · intro a θ ha hθ hθread z
    exact (hFull a θ ha hθ hθread z).1
  intro m gi N
  refine ⟨hOpen,hTime,hHess,T,hT,hDual,hUnit,hParallel,hPhysical,hEndEq,hBodyEq,hDriftT,?_⟩
  intro covTime comm f hf x hx
  have hLocal (a b : V → ad) (hab : a =ᶠ[𝓝 x] b) : N a x = N b x :=
    coordinate_operator_germ (gi x) dir (fun i => lower i x) (zero x) hab
  have same_cutoff (cut : V → ℝ) (profile : ℝ → ℝ)
      (hEq : Set.EqOn cut (profile ∘ time) O) (hProfile : ContDiff ℝ ∞ profile) :
      comm cut f x = -(deriv (deriv profile) (time x) • f x) -
        (2 * deriv profile (time x)) • covTime f x := by
    have hCut : cut =ᶠ[𝓝 x] profile ∘ time := hEq.eventuallyEq_of_mem (hOpen.mem_nhds hx)
    have hCom :=
      cutoff_commutator_of_germ N cut (profile ∘ time) f x hLocal hCut
    have hParent : N (fun y => profile (time y) • f y) x - profile (time x) • N f x =
        -(deriv (deriv profile) (time x) • f x) -
          (2 * deriv profile (time x)) • (fderiv ℝ f x (T x) + B x (T x) (f x) +
            ((w x)⁻¹ * fderiv ℝ w x (T x)) • f x) := hFormula profile f hProfile hf x hx
    rw [(hDriftT x hx).1] at hParent
    exact hCom.trans hParent
  have hχCut := same_cutoff cEnd χ hEndEq hχ
  have hζCut := same_cutoff cBody ζ hBodyEq hζ
  refine ⟨hχCut,hζCut,?_⟩
  intro ht
  have hχ1 : deriv χ (time x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => ht (hχTransition.1 hz))
  have hχ2 : deriv (deriv χ) (time x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => ht (hχTransition.2 hz))
  have hζ1 : deriv ζ (time x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => ht (hζTransition.1 hz))
  have hζ2 : deriv (deriv ζ) (time x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => ht (hζTransition.2 hz))
  constructor
  · rw [hχCut,hχ1,hχ2]
    simp only [zero_smul,neg_zero,mul_zero,sub_zero]
  · rw [hζCut,hζ1,hζ2]
    simp only [zero_smul,neg_zero,mul_zero,sub_zero]

run_cmd recordBoundary "SAME_ORIGINAL_REGULAR_COMMUTATORS"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightedEndUsesItsActualTimeCutoffAndDrift
