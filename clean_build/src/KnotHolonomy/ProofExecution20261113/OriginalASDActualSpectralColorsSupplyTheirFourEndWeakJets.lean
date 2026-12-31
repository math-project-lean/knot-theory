import KnotHolonomy.ProofExecution20261113.OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseSuppliesEachActualNativeEndTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedEndSlicesEnterTheActualTwoMinimalHessianGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundaryCartanDataUsesTheSamePhysicalCutoffInverse

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open scoped SchwartzMap LineDeriv

set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualSpectralColorsSupplyTheirFourEndWeakJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1288:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a19e81e19dd3_B1288_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 380000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_two_end_spectral_colors_have_their_actual_four_cut_weak_jets :
∀ (K : Representative) (n : ℕ) (hn : n ≠ 0)
  (ell : ℕ) (z₀ : Circle) (b : Complement K) (c : Circle) (R S : ℝ),
  0 < R → ∀ hR : R ≤ innerRadius K, R ≤ S →
  ∀ (conn : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K),
    let A := conn.val;
    let hA := conn.property.1;
    let hreg := conn.property.2;
    ∀ (q : ℚ), (n : ℝ) * (q : ℝ) = (ell : ℝ) →
    ∀ (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
      (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)),
      NativeCollarNormalForm K A (q : ℝ) beta S →
      ∀ (chi : 𝓢(Spatial, ℝ)), HasCompactSupport (chi : Spatial → ℝ) →
        tsupport chi ⊆ tubeArclengthSpatialRegion K c R →
        let hν : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn;
        let Hn := FixedCone.H K (n : ℝ);
        let Graph := (maximalHessian K hν z₀ A hA hreg).graph;
        let dt := (volume : Measure ℝ);
        let U := wholeRegularCoverL2Map K hn ell z₀ b hR;
        let B := regularLongitudeMultiplier K R beta hbeta (nativeLongitudeBound K beta hbeta)
          (nativeLongitudeBound_spec K beta hbeta);
        let Rloc := fun v : Hn => complexifyRealL2 (regularArclengthL2 K c R (U v));
        let G := fun v w : Hn => complexifyRealL2 (regularArclengthL2 K c R (U w - B (U v)));
        let L := realSchwartz chi;
        letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1;
        ∃ (C : ℝ) (Z : Graph →L[ℝ] SpatialH1),
          0 < C ∧ ‖Z‖ ≤ C ∧
          (∀ p : Graph, EuclideanDerivatives.value (Z p) = schwartzL2Product L (Rloc p.val.1) ∧
            spatialH1Operator (Z p) = schwartzL2Product L (G p.val.1 p.val.2) +
              cutoffCommutator L (Rloc p.val.1)) ∧
          (∀ (u g : ℝ → Hn), MemLp u 2 dt → MemLp g 2 dt →
            (∀ᵐ t ∂dt, (u t,g t) ∈ Graph) →
            ∃ p : ℝ → Graph,
              MemLp p 2 dt ∧ (∀ᵐ t ∂dt, (p t).val = (u t,g t)) ∧
              MemLp (fun t => Z (p t)) 2 dt ∧
              eLpNorm (fun t => Z (p t)) 2 dt ≤ ENNReal.ofReal C * (eLpNorm u 2 dt + eLpNorm g 2 dt) ∧
              ∀ᵐ t ∂dt,
                EuclideanDerivatives.value (Z (p t)) = schwartzL2Product L (Rloc (u t)) ∧
                spatialH1Operator (Z (p t)) = schwartzL2Product L (G (u t) (g t)) +
                  cutoffCommutator L (Rloc (u t))) ∧
          let V := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4;
          let dx := (volume : Measure Spatial);
          let dv := (volume : Measure V);
          let Zst := WithLp 2 (ℝ × Spatial);
          let pack : ℝ × Spatial → Zst := WithLp.toLp 2;
          let d3 := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ);
          let d4 := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
          ∃ (Read : Hn →L[ℝ] SpatialL2) (E : Zst ≃ₗᵢ[ℝ] V),
            let coord := E ∘ pack;
            (∀ (t : ℝ) (x : Spatial), (coord (t,x)).ofLp 0 = t ∧
              ∀ j : Fin 3, (coord (t,x)).ofLp j.succ = x.ofLp j) ∧
            MeasurePreserving coord (dt.prod dx) dv ∧
            (∀ a : Hn, Read a = schwartzL2Product L (Rloc a)) ∧
            let baseVol := patchedConeMeasure K (n : ℝ);
            let EndR := Lp SU2HilbertTrace.HilbertSU2 2 baseVol;
            let Tmin := FixedCone.minimalHessian K hν z₀ A hA hreg;
            ∀ (Vm : Type u) [NormedAddCommGroup Vm] [InnerProductSpace ℂ Vm] [CompleteSpace Vm],
              ∀ (b : HilbertBasis ℕ ℂ Vm) (freq : Bool → ℕ → ℝ) (e : Bool)
                (ColorIso : Vm ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)) (ι : EndR →ₗᵢ[ℝ] Hn),
                (∀ f : EndR, (fun y : Complement K => ι f y) =ᵐ[baseVol]
                  fun y => FixedCone.zeroFormInclusion (f y)) →
                (∀ j : ℕ, 0 ≤ freq e j) →
                (∀ x : Vm, ColorIso ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(ColorIso x).snd,(ColorIso x).fst)) →
                let W := WithLp 2 (Hn × Hn);
                let includePair : Vm → W := fun v => WithLp.toLp 2 (ι (ColorIso v).fst, ι (ColorIso v).snd);
                let pairGraph : W → W → Prop := fun x y =>
                  (x.fst,y.fst) ∈ Tmin.graph ∧ (x.snd,y.snd) ∈ Tmin.graph;
                (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
                  pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
                ∀ (TB : Vm →ₗ.[ℂ] Vm),
                  (∀ x y : Vm, (x,y) ∈ TB.graph ↔
                    ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
                let dt := (volume : Measure ℝ);
                let Lm := Lp (α := ℝ) Vm 2 dt;
                let LW := Lp (α := ℝ) W 2 dt;
                let F := scalarFourierModes b;
                let q := normalWeight freq e;
                let τ := normalTimeFrequency;
                let ang := fun a : ℝ × ℕ => freq e a.2;
                ∀ (T₀ : Lm →L[ℂ] Lm),
                  (∀ f : Lm, (fun a => F (T₀ f) a) =ᵐ[ScalarModeMeasure]
                    fun a => (q a : ℂ)⁻¹ * F f a) →
                  ∃ Tt Ttt Tw Ttw Tww : Lm →L[ℂ] Lm,
                    ‖Tt‖ ≤ 1 ∧ ‖Ttt‖ ≤ 1 ∧ ‖Tw‖ ≤ 1 ∧ ‖Ttw‖ ≤ 1 ∧ ‖Tww‖ ≤ 1 ∧
                    (∀ f : Lm, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
                      fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) ∧
                    (∀ f : Lm, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
                      fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) ∧
                    (∀ f : Lm, (fun a => F (Tw f) a) =ᵐ[ScalarModeMeasure]
                      fun a => ((ang a : ℂ) / (q a : ℂ)) * F f a) ∧
                    (∀ f : Lm, (fun a => F (Ttw f) a) =ᵐ[ScalarModeMeasure]
                      fun a => (Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)) * F f a) ∧
                    (∀ f : Lm, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
                      fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) ∧
                    (∀ f : Lm, ∀ (j : ℕ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                      let I := fun (g : Lm) (ψ : ℝ → ℝ) =>
                        ∫ t : ℝ, b.repr (g t) j * (ψ t : ℂ) ∂dt;
                      I (Tt f) φ = -I (T₀ f) (deriv φ) ∧
                      I (Ttt f) φ = -I (Tt f) (deriv φ) ∧
                      I (Ttw f) φ = -I (Tw f) (deriv φ)) ∧
                    (∀ (δ : ℝ) (B : Lm →L[ℂ] Lm),
                      (∀ f : Lm, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
                        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
                      let κ := normalShift δ e;
                      B = Tww - Ttt - ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T₀) ∧
                    ∃ (A At : Lm →L[ℝ] LW),
                      ‖A‖ ≤ 1 ∧ ‖At‖ ≤ 1 ∧
                      (∀ f : Lm, ∀ᵐ t ∂dt,
                        pairGraph (includePair (T₀ f t)) (A f t) ∧
                        pairGraph (A f t) (includePair (Tww f t)) ∧
                        pairGraph (includePair (Tt f t)) (At f t) ∧
                        ‖A f t‖ = ‖Tw f t‖ ∧ ‖At f t‖ = ‖Ttw f t‖) ∧
                      (∀ (f : Lm) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                        (∫ t : ℝ, φ t • At f t ∂dt) = -(∫ t : ℝ, deriv φ t • A f t ∂dt)) ∧
                      ∃ (Inc : Vm →L[ℝ] W) (Pick : Bool → W →L[ℝ] Hn),
                        (∀ v : Vm, Inc v = includePair v) ∧
                        (∀ x : W, Pick false x = x.fst ∧ Pick true x = x.snd) ∧
                        ‖Inc‖ ≤ 1 ∧ (∀ j, ‖Pick j‖ ≤ 1) ∧
                        ∀ (f : Lm) (j : Bool),
                          let Cj := (Pick j).comp Inc;
                          let u := fun t : ℝ => Cj (T₀ f t);
                          let ut := fun t : ℝ => Cj (Tt f t);
                          let utt := fun t : ℝ => Cj (Ttt f t);
                          let g := fun t : ℝ => Pick j (A f t);
                          let gt := fun t : ℝ => Pick j (At f t);
                          let g2 := fun t : ℝ => Cj (Tww f t);
                          MemLp u 2 dt ∧ MemLp ut 2 dt ∧ MemLp utt 2 dt ∧
                          MemLp g 2 dt ∧ MemLp gt 2 dt ∧ MemLp g2 2 dt ∧
                          (∀ᵐ t ∂dt, (u t,g t) ∈ Tmin.graph ∧ (ut t,gt t) ∈ Tmin.graph ∧
                            (g t,g2 t) ∈ Tmin.graph) ∧
                          (∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                            (∫ t : ℝ, φ t • ut t ∂dt) = -(∫ t : ℝ, deriv φ t • u t ∂dt) ∧
                            (∫ t : ℝ, φ t • utt t ∂dt) = -(∫ t : ℝ, deriv φ t • ut t ∂dt) ∧
                            (∫ t : ℝ, φ t • gt t ∂dt) = -(∫ t : ℝ, deriv φ t • g t ∂dt)) ∧
                            let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
                            let far := Real.sin ∘ angle;
                            let body := Real.cos ∘ angle;
                            ∀ bodySlot : Bool,
                              let θ := fun t : ℝ => if bodySlot then body t * far t else far t;
                              let ht := fun t : ℝ => Read (θ t • ut t + deriv θ t • u t);
                              ∃ (h : ℝ → SpatialH1),
                                MemLp h 2 dt ∧ MemLp ht 2 dt ∧
                                eLpNorm h 2 dt ≤ ENNReal.ofReal C * (eLpNorm u 2 dt + eLpNorm g 2 dt) ∧
                                (∀ᵐ t ∂dt, EuclideanDerivatives.value (h t) = θ t • Read (u t) ∧
                                  spatialH1Operator (h t) =
                                    θ t • (schwartzL2Product L (G (u t) (g t)) + cutoffCommutator L (Rloc (u t)))) ∧
                                (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
                                  (∫ t : ℝ, φ t • ht t ∂dt) =
                                    -(∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂dt)) ∧
                                let H4 := Lp ComplexForm 2 dv;
                                ∃ (A : H4) (D : Fin 4 → H4),
                                  (∀ᵐ t ∂dt, (fun x : Spatial => A (coord (t,x))) =ᵐ[dx]
                                    fun x => (EuclideanDerivatives.value (h t)) x) ∧
                                  (∀ᵐ t ∂dt, (fun x : Spatial => D 0 (coord (t,x))) =ᵐ[dx]
                                    fun x => ht t x) ∧
                                  (∀ j : Fin 3, ∀ᵐ t ∂dt,
                                    (fun x : Spatial => D j.succ (coord (t,x))) =ᵐ[dx]
                                      fun x => (EuclideanDerivatives.derivative (d3 j) (h t)) x) ∧
                                  ∀ (ψ : V → ComplexForm), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                                    ∀ i : Fin 4,
                                      Integrable (fun x : V => inner ℂ (D i x) (ψ x)) dv ∧
                                      Integrable (fun x : V => inner ℂ (A x) (fderiv ℝ ψ x (d4 i))) dv ∧
                                      (∫ x : V, inner ℂ (D i x) (ψ x) ∂dv) =
                                        -(∫ x : V, inner ℂ (A x) (fderiv ℝ ψ x (d4 i)) ∂dv) := by
  intro K n hn ell z₀ b c R S hR0 hR hRS conn A hA hreg q hcompat beta hbeta hcollar
    chi hchi hchiRegion hν Hn Graph dt U B Rloc G L
  letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1
  obtain ⟨C,Z,hC,hZ,hValues,hProfile,hChart⟩ :=
    OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets.the_same_cut_end_field_has_its_actual_four_ambient_weak_jets
      K n hn ell z₀ b c R S hR0 hR hRS conn q hcompat beta hbeta hcollar chi hchi hchiRegion
  refine ⟨C,Z,hC,hZ,hValues,hProfile,?_⟩
  intro V dx dv Zst pack d3 d4
  obtain ⟨Read,E,hCoord,hPres,hRead,hCut⟩ := hChart
  refine ⟨Read,E,hCoord,hPres,hRead,?_⟩
  run_tac liftM (recordBoundary "SAME_B1271_OPERATOR_READ_AND_AMBIENT_CHART")
  intro baseVol EndR Tmin Vm _ _ _ basis freq e ColorIso ι _hZeroForm hNonneg hI
    W includePair pairGraph hMode TB hTB dt' Lm LW F weight τ ang T₀ hT₀
  have hClosed : IsClosed (Tmin.graph : Set (Hn × Hn)) :=
    FixedCone.minimalHessian_isClosed K hν z₀ A hA hreg
  have hSym (x a y z : Hn) (hx : (x,a) ∈ Tmin.graph) (hy : (y,z) ∈ Tmin.graph) :
      inner ℝ a y = inner ℝ x z := by
    have hx' : (x,a) ∈ closedCompactHessianGraph K hν z₀ A hA hreg := by
      rw [← minimalHessian_graph K hν z₀ A hA hreg]
      exact hx
    have hy' : (y,z) ∈ closedCompactHessianGraph K hν z₀ A hA hreg := by
      rw [← minimalHessian_graph K hν z₀ A hA hreg]
      exact hy
    exact closedCompactHessianGraph_green K hν z₀ A hA hreg hx' hy'
  have hGraphIncl : Tmin.graph ≤ Graph :=
    LinearPMap.le_graph_of_le (minimalHessian_le_maximal K hν z₀ A hA hreg)
  run_tac liftM (recordBoundary "ORIGINAL_MINIMAL_HESSIAN_CLOSED_SYMMETRIC_AND_GRAPH_INCLUSION")
  obtain ⟨Tt,Ttt,Tw,Ttw,Tww,hTtNorm,hTttNorm,hTwNorm,hTtwNorm,hTwwNorm,
    hTt,hTtt,hTw,hTtw,hTww,hModalWeak,hSymbol,hTime⟩ :=
    OriginalASDNormalInverseSuppliesEachActualNativeEndTimeProfile.the_same_normal_inverse_supplies_the_actual_two_native_time_profile_pairs
      Vm EndR Hn basis freq e ColorIso ι Tmin hNonneg hI hClosed hSym hMode TB hTB T₀ hT₀
  refine ⟨Tt,Ttt,Tw,Ttw,Tww,hTtNorm,hTttNorm,hTwNorm,hTtwNorm,hTwwNorm,
    hTt,hTtt,hTw,hTtw,hTww,hModalWeak,hSymbol,?_⟩
  obtain ⟨Aprofile,At,hANorm,hAtNorm,hPair,hAngularWeak,hColors⟩ := hTime
  refine ⟨Aprofile,At,hANorm,hAtNorm,hPair,hAngularWeak,?_⟩
  obtain ⟨Inc,Pick,hInc,hPick,hIncNorm,hPickNorm,hColor⟩ := hColors
  refine ⟨Inc,Pick,hInc,hPick,hIncNorm,hPickNorm,?_⟩
  run_tac liftM (recordBoundary "SAME_B1273_FIVE_MODAL_OPERATORS_AND_EXACT_TWO_COLORS")
  intro f j Cj u ut utt g gt g2
  obtain ⟨hu,hut,hutt,hg,hgt,hg2,hMin,hWeak⟩ := hColor f j
  refine ⟨hu,hut,hutt,hg,hgt,hg2,hMin,hWeak,?_⟩
  have hMax : ∀ᵐ t ∂dt, (u t,g t) ∈ Graph := by
    filter_upwards [hMin] with t ht
    exact hGraphIncl ht.1
  have hFirst (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ) :
      (∫ t : ℝ, φ t • ut t ∂dt) = -(∫ t : ℝ, deriv φ t • u t ∂dt) :=
    (hWeak φ hφ hCompact).1
  exact hCut u g ut hu hg hut hMax hFirst

run_cmd recordBoundary "EXACT_BOTH_CUTS_ALL_FOUR_WEAK_JETS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualSpectralColorsSupplyTheirFourEndWeakJets
