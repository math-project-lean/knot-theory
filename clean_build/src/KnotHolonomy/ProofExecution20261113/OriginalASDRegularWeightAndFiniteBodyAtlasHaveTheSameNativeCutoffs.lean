import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightAndFiniteBodyAtlasHaveTheSameNativeCutoffs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1227:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b2c1e22e1417_B1227_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := Model 4

private theorem deck_invariant_of_supported_on
    (Q : Set V4) (g : V4 ≃ₗᵢ[ℝ] V4) (cut : V4 → ℝ)
    (hQ : tsupport cut ⊆ Q)
    (hi : MapsTo (g.symm : V4 → V4) Q Q)
    (h : ∀ x ∈ Q, cut (g x) = cut x) (x : V4) : cut (g x) = cut x := by
  by_cases hx : x ∈ Q
  · exact h x hx
  · have hgx : g x ∉ Q := by
      intro hmem
      exact hx (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hi hmem)
    have h₁ : cut (g x) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hgx (hQ h))
    have h₂ : cut x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hQ h))
    exact h₁.trans h₂.symm

private theorem regular_cutoff_in_same_chart
    {P : Type u} [TopologicalSpace P] [ChartedSpace V4 P] [IsManifold (𝓡 4) ∞ P]
    {M : Type} (inc : P → M) (hInc : Function.Injective inc) (p : P)
    (Q : Set V4) (s η : V4 → ℝ) (f : P → ℝ) (hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f)
    (hQ : tsupport s ⊆ Q) (hη : tsupport s ⊆ interior {x : V4 | η x = 1}) :
    let c := extChartAt (𝓡 4) p;
    tsupport s ⊆ c.target →
    (∀ q : P, inc q ∉ (inc ∘ c.symm) '' tsupport s → f q = 0) →
    ∃ cut : V4 → ℝ,
      ContDiff ℝ ∞ cut ∧ tsupport cut ⊆ tsupport s ∧ tsupport cut ⊆ Q ∧
      EqOn cut (f ∘ c.symm) c.target ∧
      (∀ q : P, q ∈ c.source → cut (c q) = f q) ∧
      ∀ x ∈ tsupport cut, η =ᶠ[𝓝 x] (fun _ => 1) := by
  classical
  intro c hs hzero
  let cut : V4 → ℝ := fun x => if x ∈ c.target then f (c.symm x) else 0
  have hEq : EqOn cut (f ∘ c.symm) c.target := by
    intro x hx
    exact ite_eq_left hx
  have hz (x : V4) (hx : x ∉ tsupport s) : cut x = 0 := by
    by_cases ht : x ∈ c.target
    · have hNot : inc (c.symm x) ∉ (inc ∘ c.symm) '' tsupport s := by
        rintro ⟨y,hy,he⟩
        have hyx : y = x := c.symm.injOn (hs hy) ht (hInc he)
        exact hx (hyx ▸ hy)
      exact (hEq ht).trans (hzero (c.symm x) hNot)
    · exact ite_eq_right ht
  have hSupport : tsupport cut ⊆ tsupport s := by
    apply closure_minimal _ (isClosed_tsupport s)
    intro x hx
    by_contra h
    exact hx (hz x h)
  have hC : ContDiffOn ℝ ∞ cut c.target :=
    (hSmooth.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn.congr hEq
  have hOpen : IsOpen c.target := isOpen_extChartAt_target p
  refine ⟨cut,?_,hSupport,hSupport.trans hQ,hEq,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ c.target
    · exact (hC x hx).contDiffAt (hOpen.mem_nhds hx)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hout : x ∉ tsupport s := fun h => hx (hs h)
      filter_upwards [(isClosed_tsupport s).isOpen_compl.mem_nhds hout] with y hy using hz y hy
  · intro q hq
    exact (hEq (c.map_source hq)).trans (congrArg f (c.left_inv hq))
  · intro x hx
    exact mem_interior_iff_mem_nhds.mp (hη (hSupport hx))

run_cmd recordBoundary "SAME_CHART_ZERO_EXTENSION_AND_GLOBAL_DECK_SUPPORT"

set_option linter.style.haveILetI false in
private def literalOriginalJudgment : Prop :=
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
  ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
  ∀ (W : P → Set M) (Ureg : P → Set V),
    (∀ p : P, IsOpen (W p) ∧ p.val ∈ W p ∧ IsOpen (Ureg p) ∧
      extChartAt (𝓡 4) p p ∈ Ureg p) →
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let χ := fun t : ℝ => Real.sin (angle t);
  let ζ := fun t : ℝ => Real.cos (angle t);
  S.EndWeightConditions reducible ∧
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight ∧
  (∀ p : P, 0 < S.weight p ∧ S.weight p ≤ 1) ∧
  ∃ weightLift : Completion.Surface disk → V → ℝ,
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let w := weightLift s;
      ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        w z.val = S.weight (ASDAdjoint.coverPoint ν C.chart z)) ∧
      (∀ (k : ℤ) x, x ∈ U → w (ASDAdjoint.deckCoordinates ν k x) = w x) ∧
      ∀ e : Bool,
        let O := U ∩ F ⁻¹' (em e '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
        let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
        Set.EqOn w (fun x => Real.exp (κ * height (F x))) O) ∧
    ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
  (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
  (∀ t : ℝ, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
  (∀ t : ℝ, t ≤ 2 → χ t = 0 ∧ ζ t = 1) ∧
  (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) ∧
  tsupport χ ⊆ Set.Ioi 1 ∧
  tsupport (deriv χ) ⊆ Set.Icc 2 3 ∧ HasCompactSupport (deriv χ) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e x, 0 ≤ endWeight e x ∧ endWeight e x ≤ 1) ∧
    (∀ x, 0 ≤ bodyWeight x ∧ bodyWeight x ≤ 1) ∧
    (∀ e (z : UnitS3 × Completion.PositiveTime),
      endWeight e (em e z) = χ z.2.val ∧ endWeight (!e) (em e z) = 0 ∧
      bodyWeight (em e z) = ζ z.2.val) ∧
    (∀ (x : M), x ∉ Set.range (em false) ∪ Set.range (em true) →
      bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ (x : M), bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) ∧
    tsupport bodyWeight ⊆ {x : M | height x ≤ 3} ∧
    (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) ∧
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let V := Model 4;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let time := height ∘ F;
      let bodyLift := bodyWeight ∘ F;
      let endLift := fun e => endWeight e ∘ F;
      ContDiffOn ℝ ∞ bodyLift U ∧ (∀ e, ContDiffOn ℝ ∞ (endLift e) U) ∧
      (∀ k : ℤ, Set.EqOn (bodyLift ∘ ASDAdjoint.deckCoordinates ν k) bodyLift U ∧
        ∀ e, Set.EqOn ((endLift e) ∘ ASDAdjoint.deckCoordinates ν k) (endLift e) U) ∧
      (∀ z ∈ U, F z ∉ tsupport bodyWeight → bodyLift z = 0) ∧
      ∀ e : Bool,
        let O := U ∩ F ⁻¹' (em e '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
        ∃ gc : SmoothMetric (n := 4) V,
          let m := fun (x u v : V) =>
            gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
          let H := fun (a : V → ℝ) (x u v : V) =>
            (fderiv ℝ (fderiv ℝ a) x) u v -
              fderiv ℝ a x (originalCoverChristoffelLinear gc x u v);
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : V,
            m z.val u v = S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
              (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v)) ∧
          IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
          Set.EqOn (endLift e) (χ ∘ time) O ∧ Set.EqOn bodyLift (ζ ∘ time) O ∧
          ∀ x ∈ O, ∀ u v : V,
            (fderiv ℝ time x v)^2 ≤ m x v v ∧
            fderiv ℝ (endLift e) x v = deriv χ (time x) * fderiv ℝ time x v ∧
            fderiv ℝ bodyLift x v = deriv ζ (time x) * fderiv ℝ time x v ∧
            H (endLift e) x u v =
              deriv (deriv χ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v ∧
            H bodyLift x u v =
              deriv (deriv ζ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v) ∧

    let A := tsupport bodyWeight;
    let liftOn := fun (f : P → ℝ) (s : Completion.Surface disk) (v : V → ℝ) =>
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ContDiffOn ℝ ∞ v U ∧
      (∀ (k : ℤ) (x : V), x ∈ U → v (ASDAdjoint.deckCoordinates ν k x) = v x) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        v z.val = f (ASDAdjoint.coverPoint ν C.chart z);
    ∃ (n : ℕ) (center : Fin n → M) (plates : Fin n → Set M)
      (bumps : Fin n → M → ℝ) (wides : Fin n → Set M)
      (sites : Fin n → Option (Completion.Surface disk))
      (smallQs : Fin n → Set V) (seeds : Fin n → V → ℝ),
      let β := fun p : P => bodyWeight p.val;
      let ψ := fun i (p : P) => bumps i p.val;
      let normSq := fun p : P => ∑ i, (ψ i p)^2;
      let χ := fun i p => β p * ψ i p / Real.sqrt (normSq p);
      A ⊆ (⋃ i : Fin n, plates i) ∧
      (∀ i,
        let z := center i;
        let plate := plates i;
        let Φ := bumps i;
        let wide := wides i;
        let smallQ := smallQs i;
        let seed := seeds i;
        z ∈ A ∧ z ∈ plate ∧
        ((∃ s : Completion.Surface disk,
          sites i = some s ∧ z = Completion.surfaceMap disk s ∧
            let C := S.atlas.charts s;
            let U := ASDGeometry.uniformizingSource G ν C.chart;
            let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
            let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
              ASDAdjoint.coverPoint ν C.chart z;
            let EndA := ad →L[ℝ] ad;
            ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
              (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) ∧
              Set.EqOn w (weightLift s) U ∧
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
              let V := Model 4;
              let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
              let F := ASDGeometry.uniformizingMap G ν C.chart;
              let Mat := Matrix (Fin 4) (Fin 4) ℝ;
              let mi := fun (Gm : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv Gm;
              let mOne : Mat := fun i j => if i = j then 1 else 0;
              let bin := fun (Gm : Mat) (u v : V) =>
                ∑ i : Fin 4, ∑ j : Fin 4, u.ofLp i * Gm i j * v.ofLp j;
              let op := fun (A : V → Mat) (b : Fin 4 → V → EndA) (c : V → EndA)
                  (f : V → ad) (x : V) =>
                -(∑ i : Fin 4, ∑ j : Fin 4, mi (A x) i j • fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
                  (∑ i : Fin 4, b i x (fderiv ℝ f x (dir i))) + c x (f x);
              x₀ ∈ U ∧ ASDGeometry.normalProjection x₀ = 0 ∧ F x₀ = Completion.surfaceMap disk s ∧
                ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
                  let same := fun (h : Gamma) (j : ℤ) =>
                    (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                    (∀ v : ad, h.val.2 v = C.isotropy j v);
                  (∀ h : Gamma, ∃ j : ℤ, same h j) ∧ (∀ j : ℤ, ∃ h : Gamma, same h j) ∧
                  (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (h : Gamma),
                    h.val.1 z.val = z.val → h = 1) ∧
                  ∃ L : V ≃L[ℝ] V,
                    let coord := fun x : V => x₀ + L x;
                    let back := fun x : V => L.symm (x - x₀);
                    let Uhat := coord ⁻¹' U;
                    let Ghat := fun x => (fun i j => bin (gram (coord x)) (L (dir i)) (L (dir j)) : Mat);
                    let bhat := fun i x => ∑ j : Fin 4, (L.symm (dir j)).ofLp i • lower j (coord x);
                    let chat := zero ∘ coord;
                    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
                    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
                    IsOpen Uhat ∧ 0 ∈ Uhat ∧ Ghat 0 = mOne ∧
                    ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) ∧
                    (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
                    0 < jac ∧ Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume ∧
                    (∀ f : V → ad, ContDiff ℝ ∞ f → ∀ x ∈ Uhat,
                      op Ghat bhat chat (f ∘ coord) x = op gram lower zero f (coord x)) ∧
                    ∃ Vsmall : Set V, IsOpen Vsmall ∧ 0 ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
                      closure Vsmall ⊆ Uhat ∩ box ∧
                      (∀ i j z, z ∈ Vsmall → |mOne i j - mi (Ghat z) i j| ≤ ε) ∧
                      ∃ r R : ℝ, 0 < r ∧ r < R ∧
                        let Q := Metric.closedBall x₀ R;
                        let μQ := (volume : Measure V).restrict Q;
                        IsCompact Q ∧ Q ⊆ U ∧ back '' Q ⊆ Vsmall ∧
                        (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧
                          MeasurePreserving (h.val.1.symm : V → V) μQ μQ) ∧
                        ∃ (χ₀ η : V → ℝ),
                          let Aχ₀ := F '' tsupport χ₀;
                          plate = F '' (U ∩ interior {z : V | χ₀ z = 1}) ∧
                          wide = Aχ₀ ∧ smallQ = tsupport χ₀ ∧ seed = (fun x => (χ₀ x)^2) ∧
                          ContDiff ℝ ∞ χ₀ ∧ ContDiff ℝ ∞ η ∧
                          (∀ z : V, χ₀ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
                          (∀ z ∈ Metric.ball x₀ r, χ₀ z = 1) ∧
                          tsupport χ₀ ⊆ interior {z : V | η z = 1} ∧
                          tsupport η ⊆ interior Q ∧ tsupport χ₀ ⊆ interior Q ∧
                          (∀ (k : ℤ) (z : V), χ₀ (ASDAdjoint.deckCoordinates ν k z) = χ₀ z ∧
                            η (ASDAdjoint.deckCoordinates ν k z) = η z) ∧
                          IsCompact Aχ₀ ∧ IsOpen plate ∧ Completion.surfaceMap disk s ∈ plate ∧
                          Continuous Φ ∧ (∀ p : M, 0 ≤ Φ p) ∧ tsupport Φ ⊆ Aχ₀ ∧
                          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) ∧
                          (∀ p ∈ plate, Φ p = 1) ∧ (∀ z ∈ U, Φ (F z) = (χ₀ z)^2) ∧
                          (∀ t : Completion.Surface disk,
                            let Ct := S.atlas.charts t;
                            let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
                            let Ft := ASDGeometry.uniformizingMap G ν Ct.chart;
                            let f := Φ ∘ Ft;
                            ContDiffOn ℝ ∞ f Ut ∧
                            ∀ k : ℤ, Set.EqOn (f ∘ ASDAdjoint.deckCoordinates ν k) f Ut) ∧
                          ∃ cut : V → ℝ,
                            liftOn (χ i) s cut ∧ ContDiff ℝ ∞ cut ∧
                            tsupport cut ⊆ tsupport χ₀ ∧ tsupport cut ⊆ Q ∧
                            (∀ (k : ℤ) x, cut (ASDAdjoint.deckCoordinates ν k x) = cut x) ∧
                            ∀ x ∈ tsupport cut, η =ᶠ[𝓝 x] (fun _ => 1)

          ) ∨ (∃ p : P, sites i = none ∧ z = p.val ∧
            let c := extChartAt (𝓡 4) p;
            let toAmbient := (Subtype.val : P → M) ∘ c.symm;
            ∃ (Q : Set V) (χ₁ η : V → ℝ) (Ψ : M → ℝ),
              let Aχ₁ := toAmbient '' tsupport χ₁;
              let Aη := toAmbient '' tsupport η;
              IsCompact Q ∧ Q ⊆ c.target ∩ Ureg p ∧ toAmbient '' Q ⊆ W p ∧
              ContDiff ℝ ∞ χ₁ ∧ ContDiff ℝ ∞ η ∧
              (∀ z : V, χ₁ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
              tsupport χ₁ ⊆ interior {z : V | η z = 1} ∧ tsupport η ⊆ interior Q ∧ tsupport χ₁ ⊆ interior Q ∧
              IsCompact Aχ₁ ∧ IsCompact Aη ∧
              ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Ψ ∧
              (∀ x : M, Φ x ∈ Icc (0 : ℝ) 1 ∧ Ψ x ∈ Icc (0 : ℝ) 1) ∧
              tsupport Φ ⊆ Aχ₁ ∧ tsupport Ψ ⊆ Aη ∧
              (∀ q : P, q ∈ c.source → Φ q.val = χ₁ (c q) ∧ Ψ q.val = η (c q)) ∧
              wide = Aχ₁ ∧ smallQ = tsupport χ₁ ∧ seed = χ₁ ∧
              IsOpen plate ∧ p.val ∈ plate ∧ plate ⊆ Aχ₁ ∧ (∀ x ∈ plate, Φ x = 1) ∧
              (∀ s : Completion.Surface disk,
                let C := S.atlas.charts s;
                let Us := ASDGeometry.uniformizingSource G ν C.chart;
                let F := ASDGeometry.uniformizingMap G ν C.chart;
                let lift := fun u : M → ℝ => u ∘ F;
                ContDiffOn ℝ ∞ (lift Φ) Us ∧ ContDiffOn ℝ ∞ (lift Ψ) Us ∧
                (∀ k : ℤ, Set.EqOn ((lift Φ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Φ) Us ∧
                  Set.EqOn ((lift Ψ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Ψ) Us) ∧
                ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  lift Φ z.val = Φ (ASDAdjoint.coverPoint ν C.chart z).val ∧
                  lift Ψ z.val = Ψ (ASDAdjoint.coverPoint ν C.chart z).val) ∧
              ∃ cut : V → ℝ,
                ContDiff ℝ ∞ cut ∧ tsupport cut ⊆ tsupport χ₁ ∧ tsupport cut ⊆ Q ∧
                Set.EqOn cut (χ i ∘ c.symm) c.target ∧
                (∀ q : P, q ∈ c.source → cut (c q) = χ i q) ∧
                ∀ x ∈ tsupport cut, η =ᶠ[𝓝 x] (fun _ => 1)
          ))) ∧
      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
      (∀ i (p : P), p.val ∉ A ∩ wides i → χ i p = 0) ∧
      (∀ p : P, (∑ i, (χ i p)^2) + (endWeight false p.val)^2 +
        (endWeight true p.val)^2 = 1) ∧
      (∀ i s, ∃ cv : V → ℝ, liftOn (χ i) s cv) ∧
      ∀ i s, sites i = some s → ∃ ci : V → ℝ,
        liftOn (χ i) s ci ∧ ContDiff ℝ ∞ ci ∧ tsupport ci ⊆ smallQs i

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_regular_weight_and_actual_chosen_body_atoms_share_the_same_native_cutoffs :
    literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
  classical
  intro K disk ν omega S G P V M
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
  intro E J g Aref Dref ad hS reducible hReg ε hε hε' W Ureg hOn em height angle χ ζ
  obtain ⟨hEndCond,hWeightSm,hWeightBounds,hWeightLift⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS reducible hReg
  choose weightLift hwSm hwRead hwDeck hwPos hwUnique hwEnd using hWeightLift
  refine ⟨hEndCond,hWeightSm,hWeightBounds,weightLift,?_,?_⟩
  · intro s
    exact ⟨hwSm s,hwPos s,hwRead s,hwDeck s,fun e => (hwEnd s e).2.2.1⟩
  run_tac liftM (recordBoundary "SAME_B1225_CHOSEN_NATIVE_WEIGHT_AND_EXACT_END_PROFILE")
  obtain ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,hEndJets,hAtlas⟩ :=
    OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas.the_actual_body_residual_has_its_same_finite_regular_and_axis_cover
      S hS hWeightSm (fun s => ⟨weightLift s,hwSm s,hwPos s,hwRead s⟩) ε hε hε' W Ureg hOn
  refine ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,hEndJets,?_⟩
  intro A liftOn
  obtain ⟨n,center,plates,bumps,wides,sites,smallQs,seeds,hCover,hAtom,hSm,hSupp,hSquare,hLifts,hSites⟩ := hAtlas
  refine ⟨n,center,plates,bumps,wides,sites,smallQs,seeds,?_⟩
  intro β ψ normSq cutNative
  refine ⟨hCover,?_,hSm,hSupp,hSquare,hLifts,hSites⟩
  run_tac liftM (recordBoundary "SAME_B1220_ATLAS_AND_FULL_END_JETS_RETAINED")
  intro i z plate Φ wide smallQ seed
  obtain ⟨hZA,hZP,hi⟩ := hAtom i
  refine ⟨hZA,hZP,?_⟩
  rcases hi with ha | hr
  · obtain ⟨s,hs,hz,w,hw,hwp,hwr,gc,B,hB,hPull,hGram,hPos,hLower,hZero,hOp,
      hxU,hxNormal,hxMap,Γ,fi,hTo,hFrom,hFree,L,hUhat,hZeroU,hOneGram,hGhat,hPosG,hBhat,hChat,
      hJac,hMeasure,hAffine,Vsmall,hOpenV,hVZero,hCompactV,hSubV,hSmallInv,
      r,R,hr,hrR,hQc,hQU,hBack,hDeckQ,
      χ₀,η,hplate,hwide,hsmall,hseed,hχ₀,hη,hRange,hBall,hPlateauη,hSuppη,hSuppχ,hDeck,
      hCompact,hOpen,hAtCenter,hCont,hNonneg,hPhiSupp,hPhiDiff,hPlateau,hRead,hAllLift⟩ := ha
    have hSame := hwUnique s w hw.continuousOn hwr
    obtain ⟨cut,hLift,hCut,hCutSmall⟩ := hSites i s hs
    let Q := Metric.closedBall ((S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) R
    have hc0 : tsupport cut ⊆ tsupport χ₀ := by
      change smallQs i = tsupport χ₀ at hsmall
      simpa only [hsmall] using hCutSmall
    have hcQ : tsupport cut ⊆ Q := hc0.trans (hSuppχ.trans interior_subset)
    have hCutInv (k : ℤ) (x : V) : cut (ASDAdjoint.deckCoordinates ν k x) = cut x := by
      obtain ⟨a,ha,_⟩ := hFrom k
      have ha' : ∀ y : V, a.val.1 y = ASDAdjoint.deckCoordinates ν k y := ha
      have hi : MapsTo (a.val.1.symm : V → V) Q Q := (hDeckQ a⁻¹).1
      have hLoc (y : V) (hy : y ∈ Q) : cut (a.val.1 y) = cut y :=
        (congrArg cut (ha' y)).trans (hLift.2.1 k y (hQU hy))
      rw [← ha' x]
      exact deck_invariant_of_supported_on Q a.val.1 cut hcQ hi hLoc x
    have hGerm (x : V) (hx : x ∈ tsupport cut) : η =ᶠ[𝓝 x] (fun _ => 1) :=
      mem_interior_iff_mem_nhds.mp (hPlateauη (hc0 hx))
    run_tac liftM (recordBoundary "SAME_AXIS_WEIGHT_AND_GLOBAL_NORMALIZED_DECK_TAPER")
    apply Or.inl
    refine ⟨s,hs,hz,w,hw,hwp,hwr,hSame,gc,B,hB,hPull,hGram,hPos,hLower,hZero,hOp,
      hxU,hxNormal,hxMap,Γ,fi,hTo,hFrom,hFree,L,?_⟩
    refine ⟨hUhat,hZeroU,hOneGram,hGhat,hPosG,hBhat,hChat,hJac,hMeasure,hAffine,
      Vsmall,hOpenV,hVZero,hCompactV,hSubV,hSmallInv,r,R,hr,hrR,hQc,hQU,hBack,hDeckQ,?_⟩
    exact ⟨χ₀,η,hplate,hwide,hsmall,hseed,hχ₀,hη,hRange,hBall,hPlateauη,hSuppη,hSuppχ,hDeck,
      hCompact,hOpen,hAtCenter,hCont,hNonneg,hPhiSupp,hPhiDiff,hPlateau,hRead,hAllLift,
      cut,hLift,hCut,hc0,hcQ,hCutInv,hGerm⟩
  · obtain ⟨p,hs,hz,Q,χ₁,η,Ψ,hQ,hQRegion,hQAmbient,hχ₁,hη,hRange,hηPlat,hSuppη,hSuppχ,
      hχCompl,hηCompl,hΦSm,hΨSm,hRangeBoth,hΦSupp,hΨSupp,hCoord,hwide,hsmall,hseed,
      hOpen,hpPlate,hPlateA,hPlateau,hAllLift⟩ := hr
    let c := extChartAt (𝓡 4) p
    let inc : P → M := Subtype.val
    have hq (x : V) (hx : x ∈ tsupport χ₁) : x ∈ Q := interior_subset (hSuppχ hx)
    have ht : tsupport χ₁ ⊆ c.target := fun x hx => (hQRegion (hq x hx)).1
    have hw (q : P) (hq : inc q ∉ (inc ∘ c.symm) '' tsupport χ₁) : cutNative i q = 0 := by
      apply hSupp i q
      intro hm
      have hw' : q.val ∈ wides i := hm.2
      change wides i = (inc ∘ c.symm) '' tsupport χ₁ at hwide
      exact hq (hwide ▸ hw')
    have hNew := regular_cutoff_in_same_chart inc Subtype.val_injective p Q χ₁ η
      (cutNative i) (hSm i).1 hq hηPlat ht hw
    run_tac liftM (recordBoundary "SAME_REGULAR_PHYSICAL_CUTOFF_ZERO_EXTENDS_ON_ORIGINAL_COORDINATES")
    exact Or.inr ⟨p,hs,hz,Q,χ₁,η,Ψ,hQ,hQRegion,hQAmbient,hχ₁,hη,hRange,hηPlat,hSuppη,hSuppχ,
      hχCompl,hηCompl,hΦSm,hΨSm,hRangeBoth,hΦSupp,hΨSupp,hCoord,hwide,hsmall,hseed,
      hOpen,hpPlate,hPlateA,hPlateau,hAllLift,hNew⟩
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightAndFiniteBodyAtlasHaveTheSameNativeCutoffs
