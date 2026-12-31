import KnotHolonomy.ProofExecution20261113.OriginalNativeSU2HasTheSameFramesOnPhysicalFourBalls
import KnotHolonomy.ProofExecution20261113.OriginalAxisCurvatureUsesItsLiteralFirstLineClutchWinding
import KnotHolonomy.ProofExecution20261113.OriginalAxisAdaptedFrameReadsTheIntrinsicLineCurvature

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Module MeasureTheory KnotHolonomy.Topology.CircleFundamentalGroup
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle InnerProductSpace unitInterval Interval ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 9500000

namespace KnotHolonomy.ProofExecution20261113.OriginalIntrinsicLineCurvatureGivesTheActualSignedWindingMass

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B918:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a43ee0f8b77c_B918_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B918" then
    IO.FS.withFile "B918_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"



private theorem imaginary_of_real_scaled {z w : ℂ} {r : ℝ}
    (h : z = r • w) : z.im = r * w.im := by
  rw [h, Complex.real_smul, Complex.mul_im]
  simp

private theorem real_part_of_winding_multiplier (z : ℂ) :
    ((Complex.I / (2 * (Real.pi : ℂ))) * z).re = -z.im / (2 * Real.pi) := by
  have hDen : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [div_mul_eq_mul_div, hDen, Complex.div_ofReal_re]
  simp [Complex.mul_re]

private theorem imaginary_winding_mass {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {line : P → ℂ} {k : ℤ} (hInt : Integrable line μ)
    (hMass : (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p, line p ∂μ) = -(k : ℂ)) :
    Integrable (fun p => (line p).im) μ ∧
      -(∫ p, (line p).im ∂μ) / (2 * Real.pi) = -(k : ℝ) := by
  have hIntegrable : Integrable (fun p => (line p).im) μ := Complex.imCLM.integrable_comp hInt
  have hIm : (∫ p, (line p).im ∂μ) = (∫ p, line p ∂μ).im :=
    Complex.imCLM.integral_comp_comm hInt
  refine ⟨hIntegrable, ?_⟩
  rw [hIm]
  simpa only [real_part_of_winding_multiplier, Complex.neg_re, Complex.intCast_re] using
    congrArg Complex.re hMass

run_cmd recordBoundary "EXACT_IMAGINARY_CURL_AND_SIGNED_REAL_MASS"


theorem the_original_intrinsic_line_curvature_gives_the_actual_signed_winding_mass :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd)) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        (∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)) →
        let readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        ∀ (axisBivector : (p : Axis) → ⋀[ℝ]^2 (V p)) (lineCurvature : Axis → ℂ),
          (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
            axisBivector p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]) →
          (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
            let curv := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
              E A hA hC a (p : S4) hp (axisBivector p);
            lineCurvature p = Matrix.trace (readProj a p * curv)) →
          Continuous lineCurvature →
          (
          let E2 := EuclideanSpace ℝ (Fin 2);
          let E4 := S4StereographicMetric.E4;
          let F := ASDSectors.SU2Model;
          let emb := fun x : E2 => (!₂[x 0,x 1,0,0] : E4);
          let axis := fun (c : Bool) (x : E2) => S4StereographicMetric.sphereMap c (emb x);
          let b₂ := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2);
          let Frame := Fin 2 → (p : S4) → E.Fiber p;
          ∀ (c : Bool) (ax : E2 → Axis) (U : Set E2) (W : Set S4) (s : Frame),
            (∀ x, (ax x : S4) = axis c x) →
            IsOpen U → IsOpen W → MapsTo (axis c) U W →
            (∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
              (fun p => Bundle.TotalSpace.mk' F p (s i p)) W) →
            (∀ p ∈ W, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
              E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
              ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) →
            (∀ x ∈ U, proj (ax x) (s 0 (ax x : S4)) = s 0 (ax x : S4) ∧
              proj (ax x) (s 1 (ax x : S4)) = 0) →
            let Γ := fun (j : Fin 2) (x : E2) =>
              Matrix.of (fun a b : Fin 2 => inner ℂ (s a (axis c x))
                (A (s b) (axis c x) (mfderiv 𝓘(ℝ,E2) (𝓡 4) (axis c) x (b₂ j))));
            (∀ x ∈ U, ∀ j, Γ j x 0 1 = 0 ∧ Γ j x 1 0 = 0) →
            let β := fun j x => Γ j x 0 0;
            (∀ j, ContDiffOn ℝ ∞ (β j) U) ∧
            (∀ x ∈ U,
              fderiv ℝ (β 1) x (b₂ 0) - fderiv ℝ (β 0) x (b₂ 1) =
                (S4StereographicMetric.conformalFactor (emb x))^2 • lineCurvature (ax x)) ∧
            ∀ x ∈ U,
              (fderiv ℝ (β 1) x (b₂ 0) - fderiv ℝ (β 0) x (b₂ 1)).im =
                (S4StereographicMetric.conformalFactor (emb x))^2 * (lineCurvature (ax x)).im) ∧
          let X := EuclideanSpace ℝ (Fin 2);
          let E4 := S4StereographicMetric.E4;
          letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
          letI : BorelSpace S4 := S4RoundVolume.borelSpace;
          let emb := fun x : X => (!₂[x 0, x 1, 0, 0] : E4);
          let q := fun (c : Bool) (x : X) => S4StereographicMetric.sphereMap c (emb x);
          let U := Metric.ball (0 : X) 2;
          let native := fun c : Bool => if c then RoundS4CyclicGeometry.chartInfinityOPH
            else RoundS4CyclicGeometry.chartZeroOPH;
          let readDisk := fun (c : Bool) (p : S4) => (!₂[native c p 0, native c p 1] : X);
          let W := fun c : Bool => (native c).source ∩ readDisk c ⁻¹' U;
          let b := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : X);
          let col := fun (c : Bool) (x v : X) => mfderiv 𝓘(ℝ, X) (𝓡 4) (q c) x v;
          let weight := fun x : X => (S4StereographicMetric.conformalFactor (emb x))^2;
          ∀ axChart : X → Axis,
            (∀ x : X, (axChart x : S4) = q false x) → Measurable axChart →
            let area := Measure.map axChart ((volume : Measure X).withDensity
              (fun x => ENNReal.ofReal (weight x)));
            ∃ n : ℕ,
              let F := EuclideanSpace ℂ (Fin n);
              ∃ (J : (q : S4) → E.Fiber q →L[ℂ] F)
                (R : (q : S4) → F →L[ℂ] E.Fiber q),
                (∀ (q : S4) (v : E.Fiber q) (w : F),
                  inner ℂ (J q v) w = inner ℂ v (R q w)) ∧
                (∀ (q : S4) (v : E.Fiber q), R q (J q v) = v) ∧
                (∀ a : S4,
                  let e := S4LocalTwistedCharts.fundamentalChart E a;
                  ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℂ] F) ∞
                    (fun q => (J q).comp (e.symmL ℂ q)) e.baseSet ∧
                  ContMDiffOn (𝓡 4) 𝓘(ℝ, F →L[ℂ] ASDSectors.SU2Model) ∞
                    (fun q => (e.continuousLinearMapAt ℂ q).comp (R q)) e.baseSet) ∧
              ∃ (hfix : ∀ (c : Bool) (x : X), q c x ∈ RoundS4CyclicGeometry.axis)
                (e : Bool → Fin 2 → X → F),
                let ax := fun (c : Bool) (x : X) => (⟨q c x, hfix c x⟩ : Axis);
                let raw := fun (c : Bool) (i : Fin 2) (p : S4) => R p (e c i (readDisk c p));
                let det := fun (c : Bool) (p : S4) => E.determinant p ![raw c 0 p,raw c 1 p];
                let W₁ := fun c : Bool => W c ∩ {p | det c p ≠ 0};
                let s := fun (c : Bool) (i : Fin 2) (p : S4) =>
                  if i = 0 then raw c 0 p else (det c p)⁻¹ • raw c 1 p;
                let β := fun (c : Bool) (i : Fin 2) (x : X) =>
                  inner ℂ (s c 0 (q c x)) (A (s c 0) (q c x) (col c x (b i)));
                (∀ c : Bool, IsOpen (W₁ c) ∧ MapsTo (q c) U (W₁ c) ∧
                  (∀ i : Fin 2, ContDiffOn ℝ ∞ (e c i) U ∧
                    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
                      (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s c i p)) (W₁ c) ∧
                    ContDiffOn ℝ ∞ (β c i) U) ∧
                  ∀ x ∈ U,
                    s c 0 (q c x) = R (q c x) (e c 0 x) ∧
                    Orthonormal ℂ (fun i : Fin 2 => s c i (q c x)) ∧
                    E.determinant (q c x) (fun i : Fin 2 => s c i (q c x)) = 1 ∧
                    proj (ax c x) (s c 0 (q c x)) = s c 0 (q c x) ∧
                    proj (ax c x) (s c 1 (q c x)) = 0 ∧
                    A (s c 0) (q c x) (col c x (b 0)) = β c 0 x • s c 0 (q c x) ∧
                    A (s c 0) (q c x) (col c x (b 1)) = β c 1 x • s c 0 (q c x) ∧
                    fderiv ℝ (β c 1) x (b 0) - fderiv ℝ (β c 0) x (b 1) =
                      weight x • lineCurvature (ax c x)) ∧
                let x₀ := fun t : ℝ => (!₂[Real.cos t, Real.sin t] : X);
                let x₁ := fun t : ℝ => (!₂[-Real.cos t, Real.sin t] : X);
                let p := fun t : ℝ => q false (x₀ t);
                let z := fun t : ℝ => inner ℂ (s true 0 (p t)) (s false 0 (p t));
                (∀ t : ℝ, q true (x₁ t) = p t ∧ ‖z t‖ = 1 ∧
                  (Matrix.of (fun i j : Fin 2 => inner ℂ (s true i (p t)) (s false j (p t)))) =
                    Matrix.diagonal ![z t, (z t)⁻¹] ∧
                  (-Real.sin t) • β false 0 (x₀ t) + Real.cos t • β false 1 (x₀ t) -
                    (Real.sin t • β true 0 (x₁ t) + Real.cos t • β true 1 (x₁ t)) =
                    deriv z t / z t) ∧
                ContDiff ℝ ∞ z ∧ Function.Periodic z (2 * Real.pi) ∧
                Integrable lineCurvature area ∧
                ∃ (phase : ℝ → ℝ) (k : ℤ) (loop : Path (1 : Circle) 1),
                  ContinuousOn phase (Set.Icc (-Real.pi) Real.pi) ∧
                  (∀ t ∈ Set.Icc (-Real.pi) Real.pi, z t = Complex.exp (Complex.I * (phase t : ℂ))) ∧
                  phase Real.pi - phase (-Real.pi) = 2 * Real.pi * (k : ℝ) ∧
                  (∀ t : unitInterval, ((loop t : Circle) : ℂ) =
                    z (-Real.pi + (2 * Real.pi) * (t : ℝ)) / z (-Real.pi)) ∧
                  circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd k ∧
                  (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p : Axis, lineCurvature p ∂area) = -(k : ℂ) ∧
                  Integrable (fun p : Axis => (lineCurvature p).im) area ∧
                  -(∫ p : Axis, (lineCurvature p).im ∂area) / (2 * Real.pi) = -(k : ℝ) := by
  intro E A hA hC S4 Axis E5 V Adapted ν ell hPos hLt θ eigFirst eigOther lift d
    hEigen hAdapted hLift proj rot hCov readProj axisBivector lineCurvature hBiv hCurv hCurvature
  refine ⟨?_, ?_⟩
  · intro E2 E4 F emb axis b₂ Frame c ax U W s hAx hU hW hMap hSmooth hUnit hProj Γ hDiag β
    have hAxis :=
      OriginalAxisAdaptedFrameReadsTheIntrinsicLineCurvature.the_original_axis_adapted_frame_reads_the_intrinsic_line_curvature.{u}
        E A hA hC ν ell hPos hLt lift hEigen hAdapted axisBivector lineCurvature hBiv hCurv
          c ax U W s hAx hU hW hMap hSmooth hUnit hProj hDiag
    exact ⟨hAxis.1, hAxis.2, fun x hx => imaginary_of_real_scaled (hAxis.2 x hx)⟩
  · intro X E4
    let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    let _ : BorelSpace S4 := S4RoundVolume.borelSpace
    intro emb q U native readDisk W b col weight axChart hChart hMeas area
    obtain ⟨n,J,R,hAdj,hLeft,hRead,_⟩ :=
      OriginalNativeSU2HasTheSameFramesOnPhysicalFourBalls.the_original_native_su2_has_the_same_frames_on_its_physical_four_balls.{u}
        E
    have hWinding :=
      OriginalAxisCurvatureUsesItsLiteralFirstLineClutchWinding.the_original_axis_curvature_uses_its_literal_first_line_clutch_winding.{u}
        E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift n J R hAdj hLeft hRead hCov
          axisBivector lineCurvature hBiv hCurv hCurvature axChart hChart hMeas
    obtain ⟨hfix,e,hFrames,hBoundary,hSmoothZ,hPeriod,hInt,phase,k,loop,
      hPhaseCont,hPhaseVal,hPhaseJump,hLoop,hWindingInt,hMass⟩ := hWinding
    refine ⟨n,J,R,hAdj,hLeft,hRead,hfix,e,?_⟩
    intro ax raw det W₁ s β
    refine ⟨hFrames, ?_⟩
    intro x₀ x₁ p z
    exact ⟨hBoundary,hSmoothZ,hPeriod,hInt,phase,k,loop,hPhaseCont,hPhaseVal,hPhaseJump,
      hLoop,hWindingInt,hMass,@imaginary_winding_mass Axis _ area lineCurvature k hInt hMass⟩


run_cmd recordBoundary "EXACT_SAME_LINE_AND_ORDERED_WINDING_MASS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalIntrinsicLineCurvatureGivesTheActualSignedWindingMass
