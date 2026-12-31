import KnotHolonomy.ProofExecution20261113.OriginalNativeChernIntegralIsItsQuaternionJacobian
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereJacobianGivesItsCanonicalIntegralDegree

noncomputable section
open Set Manifold Bundle MeasureTheory KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 CategoryTheory DifferentialGeometry.Topology
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise Interval ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeChernNumberIsItsActualIntegralClutchDegree

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B834:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_50361c39f8a2_B834_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B834" then
    IO.FS.withFile "B834_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem normalizedIntegralCast (z : ℂ) (I : ℝ) (m : ℤ)
    (hz : z = (1 / (2 * (Real.pi : ℂ) ^ 2)) * (I : ℂ))
    (hI : I = (m : ℝ) * (2 * Real.pi ^ 2)) :
    z = (m : ℂ) := by
  rw [hz, hI]
  push_cast
  have hn : (2 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [one_div, mul_left_comm, inv_mul_cancel₀ hn, mul_one]

run_cmd recordBoundary "ACTUAL_COMPLEX_NORMALIZATION"



theorem the_original_native_chern_number_is_its_actual_integral_clutch_degree :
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
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p), wedgeForm p e = wedge a p hp e) →
  (∀ (p : S4) (e : Fin 4 → V p),
    wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p) →
let E4 := S4StereographicMetric.E4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let S := ↥(Metric.sphere (0 : E4) 1);
let σ := (volume : Measure E4).toSphere;
let O := {x : E4 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2};
let U := Metric.ball (0 : E4) 2;
let qIn := S4StereographicMetric.sphereMap true;
let qOut := S4StereographicMetric.sphereMap false;
let b := S4StereographicMetric.basis;
let Frame := Fin 2 → (p : S4) → E.Fiber p;
let Good := fun (W : Set S4) (s : Frame) =>
  IsOpen W ∧
    (∀ j : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s j p)) W) ∧
    ∀ p ∈ W, Orthonormal ℂ (fun j : Fin 2 => s j p) ∧
      E.determinant p (fun j : Fin 2 => s j p) = 1 ∧
      ∀ v : E.Fiber p, (∑ j : Fin 2, inner ℂ (s j p) v • s j p) = v;
Integrable density μ →
∃ sIn sOut : Frame, Good (qIn '' U) sIn ∧ Good (qOut '' U) sOut ∧
  let g := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
    inner ℂ (sOut i (qIn x)) (sIn j (qIn x)));
  let h := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
    inner ℂ (sIn i (qIn x)) (sOut j (qIn x)));
  let θ := fun (i : Fin 4) (x : E4) =>
    h x * fderiv ℝ g x (b i);
  let T := fun (i j k : Fin 4) (x : E4) => Matrix.trace
    (θ i x * θ j x * θ k x + θ j x * θ k x * θ i x + θ k x * θ i x * θ j x -
      θ i x * θ k x * θ j x - θ k x * θ j x * θ i x - θ j x * θ i x * θ k x);
  let flux := fun u : S =>
    ((u : E4) 0 : ℂ) * T 1 2 3 u - ((u : E4) 1 : ℂ) * T 0 2 3 u +
    ((u : E4) 2 : ℂ) * T 0 1 3 u - ((u : E4) 3 : ℂ) * T 0 1 2 u;
  let F := fun x : E4 => (!₂[(g x 0 0).re, (g x 0 0).im,
    (g x 0 1).re, (g x 0 1).im] : E4);
  let eq := Metric.sphere (0 : E4) 1;
  let D := fun x : E4 =>
    Matrix.det (Matrix.of fun (i j : Fin 4) =>
      (fderiv ℝ F x (b j)) i + F x i * x j);
  ContDiffOn ℝ ∞ g O ∧ ContDiffOn ℝ ∞ h O ∧
  (∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    h x = (g x).conjTranspose) ∧
  Integrable flux σ ∧
  (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) =
    (-1 / (24 * (Real.pi : ℂ)^2)) * (∫ u : S, flux u ∂σ) ∧
  IsOpen O ∧ eq ⊆ O ∧ MapsTo F O eq ∧ ContDiffOn ℝ ∞ F O ∧
  ∃ (f : S → S) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
    (∀ u : S, F u = (f u : E4)) ∧
    (∀ u : S, flux u = (-12 : ℂ) * (D u : ℂ)) ∧
    Integrable (fun u : S => D u) σ ∧ σ Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2) ∧
    (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) =
      (1 / (2 * (Real.pi : ℂ)^2)) * ((∫ u : S, D u ∂σ) : ℂ) ∧
    let H := integralSingularHomology 3 S;
    let fCont : ContinuousMap S S := ⟨f, hf.continuous⟩;
    ∃! k : ℤ,
      integralSingularHomologyMap 3 fCont = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
      (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) = (k : ℂ) := by
  intro E A hA hC S4 V₄ K wedge wedgeForm density hWedge hOut E4
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ S σ O U qIn qOut b Frame Good hDensity
  obtain ⟨sIn, sOut, hIn, hOut, hg, hh, hUnit, hFlux, hFluxInt, hO, hSphereSub,
    hMaps, hSmooth, f, hf, hRead, hFluxValue, hJacIntegrable, hMass, hJacInt⟩ :=
    OriginalNativeChernIntegralIsItsQuaternionJacobian.the_original_native_chern_integral_is_its_quaternion_jacobian
      E A hA hC wedgeForm density hWedge hOut hDensity
  run_tac do liftM (recordBoundary "ACTUAL_B824_SAME_PHYSICAL_FRAMES_AND_MAP")
  let g : E4 → Matrix (Fin 2) (Fin 2) ℂ := fun x => Matrix.of (fun i j =>
    inner ℂ (sOut i (qIn x)) (sIn j (qIn x)))
  let F : E4 → E4 := fun x => !₂[(g x 0 0).re, (g x 0 0).im,
    (g x 0 1).re, (g x 0 1).im]
  let D : E4 → ℝ := fun x => Matrix.det (Matrix.of fun (i j : Fin 4) =>
    (fderiv ℝ F x (b j)) i + F x i * x j)
  have hTarget : (Set.univ : Set S).Nonempty := by
    obtain ⟨x, hx⟩ : (Metric.sphere (0 : E4) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr (by norm_num)
    exact ⟨⟨x, hx⟩, Set.mem_univ _⟩
  obtain ⟨y, _, _, _, _, hV, _, _, _, _, _, hDegree, hDensityFormula⟩ :=
    OriginalQuaternionSphereJacobianGivesItsCanonicalIntegralDegree.the_original_quaternion_sphere_jacobian_gives_its_canonical_integral_degree
      O F f Set.univ hO hSphereSub hMaps hSmooth hf hRead isOpen_univ hTarget
  run_tac do liftM (recordBoundary "ACTUAL_B830_SIGNED_FIBER_OF_SAME_F_AND_f")
  let V := f ⁻¹' ({y} : Set S)
  let _ : Fintype V := hV.fintype
  let m : ℤ := ∑ x : V, if 0 < D (x : S) then (1 : ℤ) else -1
  have hMassOne : (∫ _ : S, (1 : ℝ) ∂σ) = 2 * Real.pi ^ 2 := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, hMass]
    exact ENNReal.toReal_ofReal (by positivity)
  have hOne : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun _ : S => (1 : ℝ)) :=
    contMDiff_const
  have hIntegral : (∫ u : S, D u ∂σ) = (m : ℝ) * (2 * Real.pi ^ 2) := by
    have hOneFormula := (hDensityFormula (fun _ => (1 : ℝ)) hOne).2.2
    change (∫ u : S, D u * (1 : ℝ) ∂σ) = (m : ℝ) * (∫ _ : S, (1 : ℝ) ∂σ) at hOneFormula
    rw [hMassOne] at hOneFormula
    simpa only [mul_one] using hOneFormula
  have hJacIntCast : (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) =
      (1 / (2 * (Real.pi : ℂ)^2)) * Complex.ofReal (∫ u : S, D u ∂σ) := by
    have h := hJacInt
    change (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) =
      (1 / (2 * (Real.pi : ℂ)^2)) * (∫ u : S, Complex.ofReal (D u) ∂σ) at h
    rw [integral_complex_ofReal] at h
    exact h
  have hChern : (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) = (m : ℂ) :=
    normalizedIntegralCast _ _ _ hJacIntCast hIntegral
  run_tac do liftM (recordBoundary "SAME_MEASURE_MASS_AND_COMPLEX_INTEGER")
  refine ⟨sIn, sOut, hIn, hOut, hg, hh, hUnit, hFlux, hFluxInt, hO, hSphereSub,
    hMaps, hSmooth, f, hf, hRead, hFluxValue, hJacIntegrable, hMass, hJacInt, ?_⟩
  exact ⟨m, ⟨(hDegree m).mpr rfl, hChern⟩, fun n hn => (hDegree n).mp hn.1⟩


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNativeChernNumberIsItsActualIntegralClutchDegree
