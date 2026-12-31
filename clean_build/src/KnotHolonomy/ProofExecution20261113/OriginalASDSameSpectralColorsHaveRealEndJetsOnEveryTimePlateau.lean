import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndProfilesHaveWeakJetsForEveryActualTimePlateau
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSpectralColorsSupplyTheirFourEndWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCutReadsTheActualPhysicalZeroForm
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndFrameRecoversItsPhysicalColor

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsHaveRealEndJetsOnEveryTimePlateau

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1308:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7b494dbd102d_B1308_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Ambient4 := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
private abbrev ScalarColor := SU2HilbertTrace.HilbertSU2

private theorem real_smul_on_complex_form (r : ℝ) (v : ComplexForm) :
    (r : ℂ) • v = r • v := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  change (r : ℂ) * (v.ofLp i).ofLp j = r • (v.ofLp i).ofLp j
  exact Complex.real_smul.symm

set_option linter.style.haveILetI false in
private theorem projected_weak_jet
    (Q : ComplexForm →L[ℝ] ScalarColor) {μ : Measure Ambient4}
    (A D : Ambient4 → ComplexForm) (dir : Ambient4)
    (hWeak : ∀ ψ : Ambient4 → ComplexForm, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x => inner ℂ (D x) (ψ x)) μ ∧
      Integrable (fun x => inner ℂ (A x) (fderiv ℝ ψ x dir)) μ ∧
      (∫ x, inner ℂ (D x) (ψ x) ∂μ) = -(∫ x, inner ℂ (A x) (fderiv ℝ ψ x dir) ∂μ))
    (ψ : Ambient4 → ScalarColor) (hψ : ContDiff ℝ ∞ ψ) (hψK : HasCompactSupport ψ) :
    Integrable (fun x => inner ℝ (Q (D x)) (ψ x)) μ ∧
    Integrable (fun x => inner ℝ (Q (A x)) (fderiv ℝ ψ x dir)) μ ∧
    (∫ x, inner ℝ (Q (D x)) (ψ x) ∂μ) =
      -(∫ x, inner ℝ (Q (A x)) (fderiv ℝ ψ x dir) ∂μ) := by
  letI : InnerProductSpace ℝ ComplexForm := InnerProductSpace.rclikeToReal ℂ ComplexForm
  let ψc : Ambient4 → ComplexForm := Q.adjoint ∘ ψ
  have hψc : ContDiff ℝ ∞ ψc := Q.adjoint.contDiff.comp hψ
  have hψcK : HasCompactSupport ψc := hψK.comp_left Q.adjoint.map_zero
  have hDeriv (x : Ambient4) : fderiv ℝ ψc x dir = Q.adjoint (fderiv ℝ ψ x dir) :=
    congrArg (fun L : Ambient4 →L[ℝ] ComplexForm => L dir)
      (Q.adjoint.hasFDerivAt.comp x ((hψ.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hPair (z : ComplexForm) (v : ScalarColor) :
      RCLike.re (inner ℂ z (Q.adjoint v)) = inner ℝ (Q z) v :=
    Q.adjoint_inner_right z v
  obtain ⟨hLeft,hRight,hEq⟩ := hWeak ψc hψc hψcK
  let left := fun x => inner ℂ (D x) (ψc x)
  let right := fun x => inner ℂ (A x) (fderiv ℝ ψc x dir)
  have hL : (fun x => RCLike.re (left x)) = fun x => inner ℝ (Q (D x)) (ψ x) :=
    funext (fun x => hPair (D x) (ψ x))
  have hR : (fun x => RCLike.re (right x)) = fun x => inner ℝ (Q (A x)) (fderiv ℝ ψ x dir) := by
    funext x
    change RCLike.re (inner ℂ (A x) (fderiv ℝ ψc x dir)) = _
    rw [hDeriv]
    exact hPair (A x) (fderiv ℝ ψ x dir)
  refine ⟨hL ▸ hLeft.re,hR ▸ hRight.re,?_⟩
  rw [← hL, ← hR, integral_re (show Integrable left μ from hLeft),
    integral_re (show Integrable right μ from hRight)]
  rw [hEq]
  exact Complex.neg_re _

run_cmd recordBoundary "CONSTANT_REAL_PROJECTION_TRANSPORTS_THE_ACTUAL_COMPLEX_WEAK_TEST"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 36000000 in
set_option synthInstance.maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedTactic false in
theorem the_same_two_real_native_spectral_colors_have_four_weak_jets_for_any_bounded_time_cut :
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
                            ∀ (θ : ℝ → ℝ), ContDiff ℝ ∞ θ →
                              (∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ t, |θ t| ≤ Cθ ∧ |deriv θ t| ≤ Cθ) →
                              let ht := fun t : ℝ => Read (θ t • ut t + deriv θ t • u t);
                              ∃ (h : ℝ → SpatialH1),
                                MemLp h 2 dt ∧ MemLp ht 2 dt ∧
                                (∀ Cθ : ℝ, 0 ≤ Cθ → (∀ t, |θ t| ≤ Cθ) →
                                  eLpNorm h 2 dt ≤ ENNReal.ofReal (C * Cθ) * (eLpNorm u 2 dt + eLpNorm g 2 dt)) ∧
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
                                  (∀ (ψ : V → ComplexForm), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                                    ∀ i : Fin 4,
                                      Integrable (fun x : V => inner ℂ (D i x) (ψ x)) dv ∧
                                      Integrable (fun x : V => inner ℂ (A x) (fderiv ℝ ψ x (d4 i))) dv ∧
                                      (∫ x : V, inner ℂ (D i x) (ψ x) ∂dv) =
                                        -(∫ x : V, inner ℂ (A x) (fderiv ℝ ψ x (d4 i)) ∂dv)) ∧
                                  let Color := SU2HilbertTrace.HilbertSU2;
                                  let projectZero : ComplexForm →L[ℝ] Color :=
                                    FixedCone.zeroFormInclusion.adjoint.comp SU2OneForm.realRecovery;
                                  let Ac := fun x : V => projectZero (A x);
                                  let Dc := fun (i : Fin 4) (x : V) => projectZero (D i x);
                                  let Ω := tubeArclengthSpatialRegion K c R ∩
                                    {x : Spatial | (arclengthSpatialCoordinates.symm x).2 ≠ 0};
                                  let arc := tubeArclengthSpatialChart K c;
                                  let fj := fun t : ℝ => if j then (ColorIso (T₀ f t)).snd
                                    else (ColorIso (T₀ f t)).fst;
                                  MemLp Ac 2 dv ∧ (∀ i, MemLp (Dc i) 2 dv) ∧
                                  (∀ᵐ t ∂dt, ∀ᵐ x ∂dx.restrict Ω,
                                    ∀ hx : arc.symm x ∈ nativeTubeSourceOpen K,
                                      Ac (coord (t, x)) = (θ t * chi x) •
                                        projectZero (SU2OneForm.realEmbedding
                                          (regularCoverFiberMap K n ell z₀ ⟨arc.symm x,hx⟩
                                            (FixedCone.zeroFormInclusion
                                              (fj t (nativeTubeCoveredParam K n ⟨arc.symm x,hx⟩)))))) ∧
                                  ∀ (ψ : V → Color), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                                    ∀ i : Fin 4,
                                      Integrable (fun x : V => inner ℝ (Dc i x) (ψ x)) dv ∧
                                      Integrable (fun x : V => inner ℝ (Ac x) (fderiv ℝ ψ x (d4 i))) dv ∧
                                      (∫ x : V, inner ℝ (Dc i x) (ψ x) ∂dv) =
                                        -(∫ x : V, inner ℝ (Ac x) (fderiv ℝ ψ x (d4 i)) ∂dv) := by
  intro K n hn ell z₀ b c R S hR0 hR hRS conn A hA hreg q hcompat beta hbeta hcollar
    chi hchi hchiRegion hν Hn Graph dt U B Rloc G L
  letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1
  obtain ⟨C,Z,hC,hZ,hValues,hProfile,hChart⟩ :=
    OriginalASDArclengthEndProfilesHaveWeakJetsForEveryActualTimePlateau.the_same_end_field_has_its_four_ambient_weak_jets_for_any_bounded_smooth_time_cut
      K n hn ell z₀ b c R S hR0 hR hRS conn q hcompat beta hbeta hcollar chi hchi hchiRegion
  obtain ⟨_,_,_,_,_,_,hSpectralChart⟩ :=
    OriginalASDActualSpectralColorsSupplyTheirFourEndWeakJets.the_same_two_end_spectral_colors_have_their_actual_four_cut_weak_jets
      K n hn ell z₀ b c R S hR0 hR hRS conn q hcompat beta hbeta hcollar chi hchi hchiRegion
  refine ⟨C,Z,hC,hZ,hValues,hProfile,?_⟩
  intro V dx dv Zst pack d3 d4
  obtain ⟨Read,E,hCoord,hPres,hRead,hPlateau⟩ := hChart
  obtain ⟨_,_,_,_,_,hSpectral⟩ := hSpectralChart
  refine ⟨Read,E,hCoord,hPres,hRead,?_⟩
  let coord := E ∘ pack
  run_tac liftM (recordBoundary "SAME_B1303_H1_GRAPH_READ_AND_COORDINATES")
  intro baseVol EndR Tmin Vm _ _ _ basis freq e ColorIso ι hι hNonneg hI
    W includePair pairGraph hMode TB hTB dt' Lm LW F weight τ ang T₀ hT₀
  obtain ⟨Tt,Ttt,Tw,Ttw,Tww,hTtNorm,hTttNorm,hTwNorm,hTtwNorm,hTwwNorm,
    hTt,hTtt,hTw,hTtw,hTww,hModalWeak,hSymbol,hTime⟩ :=
    hSpectral Vm basis freq e ColorIso ι hι hNonneg hI hMode TB hTB T₀ hT₀
  refine ⟨Tt,Ttt,Tw,Ttw,Tww,hTtNorm,hTttNorm,hTwNorm,hTtwNorm,hTwwNorm,
    hTt,hTtt,hTw,hTtw,hTww,hModalWeak,hSymbol,?_⟩
  obtain ⟨Aprofile,At,hANorm,hAtNorm,hPair,hAngularWeak,hColors⟩ := hTime
  refine ⟨Aprofile,At,hANorm,hAtNorm,hPair,hAngularWeak,?_⟩
  obtain ⟨Inc,Pick,hInc,hPick,hIncNorm,hPickNorm,hColor⟩ := hColors
  refine ⟨Inc,Pick,hInc,hPick,hIncNorm,hPickNorm,?_⟩
  obtain ⟨_,hPhysicalRead⟩ :=
    OriginalASDArclengthEndCutReadsTheActualPhysicalZeroForm.the_native_arclength_cut_reads_the_original_zero_form_in_the_actual_cover_frame
      K n hn ell z₀ b c R hR chi ι hι
  run_tac liftM (recordBoundary "SAME_B1288_TWO_SPECTRAL_COLORS_AND_ACTUAL_B1290_READ")
  intro f j Cj u ut utt g gt g2
  obtain ⟨hu,hut,hutt,hg,hgt,hg2,hMin,hWeak,_⟩ := hColor f j
  refine ⟨hu,hut,hutt,hg,hgt,hg2,hMin,hWeak,?_⟩
  intro θ hθ hθBound ht
  have hGraphIncl : Tmin.graph ≤ Graph :=
    LinearPMap.le_graph_of_le (minimalHessian_le_maximal K hν z₀ A hA hreg)
  have hMax : ∀ᵐ t ∂dt, (u t,g t) ∈ Graph := by
    filter_upwards [hMin] with t htMin
    exact hGraphIncl htMin.1
  have hFirst (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ) :
      (∫ t : ℝ, φ t • ut t ∂dt) = -(∫ t : ℝ, deriv φ t • u t ∂dt) :=
    (hWeak φ hφ hCompact).1
  obtain ⟨h,hh,hHt,hBound,hReads,hTimeCut,hAmbient⟩ :=
    hPlateau u g ut hu hg hut hMax hFirst θ hθ hθBound
  run_tac liftM (recordBoundary "SAME_MINIMAL_GRAPH_PROFILES_UNDER_THE_GIVEN_TIME_PLATEAU")
  refine ⟨h,hh,hHt,hBound,hReads,hTimeCut,?_⟩
  intro H4
  obtain ⟨Acplx,Dcplx,hAread,hDtime,hDspace,hCplxWeak⟩ := hAmbient
  refine ⟨Acplx,Dcplx,hAread,hDtime,hDspace,hCplxWeak,?_⟩
  let projectZero : ComplexForm →L[ℝ] ScalarColor :=
    FixedCone.zeroFormInclusion.adjoint.comp SU2OneForm.realRecovery
  let Ω := tubeArclengthSpatialRegion K c R ∩ {x : Spatial | (arclengthSpatialCoordinates.symm x).2 ≠ 0}
  let arc := tubeArclengthSpatialChart K c
  let fj (t : ℝ) : EndR := if j then (ColorIso (T₀ f t)).snd else (ColorIso (T₀ f t)).fst
  have huValue (t : ℝ) : u t = ι (fj t) := by
    change Pick j (Inc (T₀ f t)) = ι (fj t)
    rw [hInc]
    cases j
    · exact (hPick (includePair (T₀ f t))).1
    · exact (hPick (includePair (T₀ f t))).2
  have hScalarSlice : ∀ᵐ t ∂dt, ∀ᵐ x ∂dx.restrict Ω,
      ∀ hx : arc.symm x ∈ nativeTubeSourceOpen K,
        projectZero (Acplx (coord (t,x))) = (θ t * chi x) •
          projectZero (SU2OneForm.realEmbedding
            (regularCoverFiberMap K n ell z₀ ⟨arc.symm x,hx⟩
              (FixedCone.zeroFormInclusion
                (fj t (nativeTubeCoveredParam K n ⟨arc.symm x,hx⟩))))) := by
    filter_upwards [hAread,hReads] with t hAt htRead
    have hAt' : (fun x : Spatial => Acplx (coord (t,x))) =ᵐ[dx]
        fun x => (θ t • Read (ι (fj t))) x := by
      rw [← huValue t, ← htRead.1]
      exact hAt
    have hScaled := (Lp.coeFn_smul (θ t) (Read (ι (fj t)))).filter_mono
      (ae_mono (Measure.restrict_le_self (s := Ω)))
    filter_upwards [hAt'.filter_mono (ae_mono Measure.restrict_le_self), hScaled,
      hPhysicalRead (fj t)] with x hxA hxScale hxRead
    intro hx
    change Acplx (coord (t,x)) = (θ t • Read (ι (fj t))) x at hxA
    have hPhysical := (congrArg (fun field : SpatialL2 => field x) (hRead (ι (fj t)))).trans
      (hxRead hx)
    change (θ t • Read (ι (fj t))) x = θ t • Read (ι (fj t)) x at hxScale
    rw [hxA,hxScale,hPhysical,real_smul_on_complex_form,← mul_smul,map_smul]
  run_tac liftM (recordBoundary "ORIGINAL_ZERO_FORM_READ_ON_THE_SAME_TWO_PLATEAU_SLICES")
  refine ⟨projectZero.comp_memLp Acplx,fun i => projectZero.comp_memLp (Dcplx i),hScalarSlice,?_⟩
  intro ψ hψ hψK i
  exact projected_weak_jet projectZero Acplx (Dcplx i) (d4 i)
    (fun test hTest hComp => hCplxWeak test hTest hComp i) ψ hψ hψK

run_cmd recordBoundary "SAME_FOUR_REAL_SCALAR_WEAK_DERIVATIVES"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsHaveRealEndJetsOnEveryTimePlateau
