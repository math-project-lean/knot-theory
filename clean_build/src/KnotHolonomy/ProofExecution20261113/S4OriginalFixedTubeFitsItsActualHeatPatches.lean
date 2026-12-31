import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisNormalTubeAndGaussianPhase
import KnotHolonomy.ProofExecution20261113.S4SameSpectralHeatRadialCurvatureCoefficients

noncomputable section
open Set Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalFixedTubeFitsItsActualHeatPatches

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B757:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d9be6f3462e8_B757_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B757" then
    IO.FS.withFile "B757_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem smallForAll (k : ℕ) (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 4 ∧ ∀ i, 2 * ε < r i := by
  classical
  have forSet (s : Finset (Fin k)) :
      ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 4 ∧ ∀ i ∈ s, 2 * ε < r i := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨Real.pi / 8, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
        simp
    | insert a s _ ih =>
        obtain ⟨δ, hδ, hδπ, hδr⟩ := ih
        refine ⟨min δ (r a / 4), lt_min hδ (by linarith [hr a]),
          (min_le_left _ _).trans_lt hδπ, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with heq | hi
        · subst i
          have hsmall : min δ (r a / 4) ≤ r a / 4 := min_le_right _ _
          linarith [hr a]
        · have hsmall : min δ (r a / 4) ≤ δ := min_le_left _ _
          linarith [hδr i hi]
  obtain ⟨ε, hε, hπ, hεr⟩ := forSet Finset.univ
  exact ⟨ε, hε, hπ, fun i => hεr i (Finset.mem_univ _)⟩

private theorem sincTimesRadius (s : ℝ) : Real.sinc s * s = Real.sin s := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [Real.sinc_of_ne_zero hs, div_mul_cancel₀ _ hs]

private theorem rotationAngleBound (θ radius : ℝ) (h0 : 0 ≤ radius) (hπ : radius < Real.pi / 2) :
    2 * Real.arcsin (|Real.sin (θ / 2)| * Real.sin radius) ≤ 2 * radius := by
  have hs : 0 ≤ Real.sin radius :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hArg : |Real.sin (θ / 2)| * Real.sin radius ≤ Real.sin radius :=
    mul_le_of_le_one_left hs (Real.abs_sin_le_one _)
  calc
    _ ≤ 2 * Real.arcsin (Real.sin radius) :=
      mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin hArg) (by norm_num)
    _ = 2 * radius := by rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hπ.le]

private theorem sphereMap_zero_original (v : S4StereographicMetric.E4) :
    S4StereographicMetric.sphereMap false v = RoundS4CyclicGeometry.chartZero v := by
  apply Subtype.ext
  change S4StereographicMetric.sigmaZero v = RoundS4CyclicGeometry.chartZeroAmbient v
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · fin_cases j <;> rfl

private theorem sphereMap_infinity_original (v : S4StereographicMetric.E4) :
    S4StereographicMetric.sphereMap true v = RoundS4CyclicGeometry.chartInfinity v := by
  apply Subtype.ext
  change S4StereographicMetric.sigmaInfinity v = RoundS4CyclicGeometry.chartInfinityAmbient v
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change 2 * S4StereographicMetric.reflection v j / S4StereographicMetric.denominator v =
      RoundS4CyclicGeometry.chartInfinityAmbient v j.succ
    fin_cases j
    · change 2 * (-v 0) / (1 + ‖v‖ ^ 2) = (-2 * v 0) / (1 + ‖v‖ ^ 2)
      ring
    · rfl
    · rfl
    · rfl

private theorem native_stereo_rotation (c : Bool) (θ : ℝ) (v : S4StereographicMetric.E4) :
    S4StereographicMetric.sphereMap c (RoundS4CyclicGeometry.normalRotate θ v) =
      RoundS4CyclicGeometry.sphereRotate θ (S4StereographicMetric.sphereMap c v) := by
  cases c
  · simp only [sphereMap_zero_original]
    exact (RoundS4CyclicGeometry.chartZero_equivariant θ v).symm
  · simp only [sphereMap_infinity_original]
    exact (RoundS4CyclicGeometry.chartInfinity_equivariant θ v).symm

run_cmd recordBoundary "UNIFORM_RADIUS_AND_LITERAL_STEREOGRAPHIC_ROTATION"

set_option linter.unusedTactic false in
theorem the_original_fixed_tube_uses_its_same_heat_patch_inverse :
let E5 := RoundS4CyclicGeometry.E5;
let S4 := RoundS4CyclicGeometry.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
let radius := fun (z : W) => Real.sqrt (z.1^2 + z.2^2);
let normal := fun (z : W) =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let E4 := S4StereographicMetric.E4;
let Z := E4 × E4;
∀ (k : ℕ) (c : Fin k → Bool) (r : Fin k → ℝ) (Y O : Fin k → Set E4)
  (ρ : Fin k → S4 → ℝ) (χ : Fin k → Z → ℝ)
  (N : Fin k → Z → S4) (Linv : Fin k → Z → Z),
  (∀ i, 0 < r i) →
  let p := fun i => S4StereographicMetric.sphereMap (c i);
  let Ω := fun i => Metric.ball (0 : E4) (r i) ×ˢ Y i;
  let Fnormal := fun i z => if c i then RoundS4CyclicGeometry.chartInfinityOPH (N i z)
    else RoundS4CyclicGeometry.chartZeroOPH (N i z);
  let Coord := fun i (z : Z) => (Fnormal i z,z.2);
  let V := fun i => Coord i '' Ω i;
  (∀ i, V i = {w : Z | w.2 ∈ Y i ∧ InnerProductGeometry.angle (p i w.2 : E5) (p i w.1 : E5) < r i}) →
  (∀ i z, z ∈ Ω i → Fnormal i z ∈ O i ∧ z.2 ∈ O i ∧ p i (Fnormal i z) = N i z) →
  (∀ i, ∀ b ∈ Y i, Coord i (0,b) = (b,b)) →
  (∀ i w, w ∈ V i → Linv i w ∈ Ω i ∧ Coord i (Linv i w) = w ∧ (Linv i w).2 = w.2) →
  (∀ i y, ρ i y ≠ 0 → ∃ b ∈ Y i, p i b = y ∧ χ i (b,b) = 1) →
  ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 4 ∧ (∀ i, 2 * ε < r i) ∧
  ∀ (Tube : Axis × W → S4),
    (∀ (center : Axis) (z : W), (Tube (center,z) : E5) =
      Real.cos (radius z) • ((center : S4) : E5) + Real.sinc (radius z) • normal z) →
  ∀ (center : Axis) (z : W), radius z < ε →
    let y := Tube (center,z);
    (∃ φ : ℝ,
      (y : E5) = Real.cos (radius z) • ((center : S4) : E5) + Real.sin (radius z) •
        (Real.cos φ • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
          Real.sin φ • (EuclideanSpace.single 4 (1 : ℝ) : E5))) ∧
    ∀ (θ : ℝ),
      let x := RoundS4CyclicGeometry.sphereRotate (-θ) y;
      InnerProductGeometry.angle (y : E5) (x : E5) ≤ 2 * radius z ∧
      ∀ (i : Fin k), ρ i y ≠ 0 →
        ∃ b ∈ Y i,
          let w : Z := (RoundS4CyclicGeometry.normalRotate (-θ) b,b);
          let ζ := Linv i w;
          p i b = y ∧ χ i (b,b) = 1 ∧ p i w.1 = x ∧ w ∈ V i ∧
            ζ ∈ Ω i ∧ Coord i ζ = w ∧ ζ.2 = b ∧ N i ζ = x ∧ N i (0,b) = y := by
  intro E5 S4 Axis W radius normal E4 Z k c r Y O ρ χ N Linv hr p Ω Fnormal Coord V
    hV hChart hDiagonal hInverse hCover
  obtain ⟨ε, hε, hεπ, hrε⟩ := smallForAll k r hr
  have hεπ₂ : ε < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨_, tube, _, hTube, _, hPolar, hPhase⟩ :=
    S4ActualFixedAxisNormalTubeAndGaussianPhase.the_original_fixed_axis_has_its_actual_normal_tube_and_phase
  refine ⟨ε, hε, hεπ, hrε, ?_⟩
  intro Tube hTubeValue center z hz y
  have hSame : y = tube (center,z) := by
    apply Subtype.ext
    exact (hTubeValue center z).trans (hTube center z).symm
  have hRadius0 : 0 ≤ radius z := Real.sqrt_nonneg _
  have hRadiusπ : radius z < Real.pi / 2 := hz.trans hεπ₂
  have hPolarValue : ∃ φ : ℝ,
      (y : E5) = Real.cos (radius z) • ((center : S4) : E5) + Real.sin (radius z) •
        (Real.cos φ • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
          Real.sin φ • (EuclideanSpace.single 4 (1 : ℝ) : E5)) := by
    obtain ⟨φ, hφ⟩ := hPolar z
    have hFirst : z.1 = radius z * Real.cos φ := congrArg Prod.fst hφ
    have hSecond : z.2 = radius z * Real.sin φ := congrArg Prod.snd hφ
    let v₃ : E5 := EuclideanSpace.single 3 (1 : ℝ)
    let v₄ : E5 := EuclideanSpace.single 4 (1 : ℝ)
    have hNormal : normal z =
        radius z • (Real.cos φ • v₃ + Real.sin φ • v₄) := by
      calc
        _ = (radius z * Real.cos φ) • v₃ + (radius z * Real.sin φ) • v₄ :=
          congrArg₂ (fun a b : ℝ => a • v₃ + b • v₄) hFirst hSecond
        _ = _ := by simp only [smul_add, smul_smul]
    refine ⟨φ, ?_⟩
    change (Tube (center,z) : E5) = Real.cos (radius z) • ((center : S4) : E5) +
      Real.sin (radius z) • (Real.cos φ • v₃ + Real.sin φ • v₄)
    rw [hTubeValue center z, hNormal, smul_smul, sincTimesRadius]
  run_tac do liftM (recordBoundary "SAME_TUBE_VALUE_AND_POLAR_FORMULA")
  refine ⟨hPolarValue, ?_⟩
  intro θ x
  have hAngle : InnerProductGeometry.angle (y : E5) (x : E5) ≤ 2 * radius z := by
    have hPhaseExact := ((hPhase ε hε hεπ₂).2.2.1 center z hz).2 θ
    have heq :
        InnerProductGeometry.angle (y : E5) (x : E5) =
          2 * Real.arcsin (|Real.sin (θ / 2)| * Real.sin (radius z)) := by
      change InnerProductGeometry.angle (y : E5)
        (RoundS4CyclicGeometry.sphereRotate (-θ) y : E5) = _
      rw [hSame]
      exact hPhaseExact
    rw [heq]
    exact rotationAngleBound θ (radius z) hRadius0 hRadiusπ
  refine ⟨hAngle, ?_⟩
  intro i hi
  obtain ⟨b, hb, hp, hχ⟩ := hCover i y hi
  let w : Z := (RoundS4CyclicGeometry.normalRotate (-θ) b,b)
  have hp₁ : p i w.1 = x := by
    change S4StereographicMetric.sphereMap (c i) (RoundS4CyclicGeometry.normalRotate (-θ) b) =
      RoundS4CyclicGeometry.sphereRotate (-θ) y
    exact (native_stereo_rotation (c i) (-θ) b).trans
      (congrArg (RoundS4CyclicGeometry.sphereRotate (-θ)) hp)
  have hw : w ∈ V i := by
    rw [hV i]
    change w.2 ∈ Y i ∧ InnerProductGeometry.angle (p i w.2 : E5) (p i w.1 : E5) < r i
    refine ⟨hb, ?_⟩
    have hp₂ : p i w.2 = y := hp
    rw [hp₂, hp₁]
    exact hAngle.trans_lt ((by linarith : 2 * radius z < 2 * ε).trans (hrε i))
  let point : Z := Linv i w
  obtain ⟨hPoint, hCoord, hSecond⟩ := hInverse i w hw
  have hf : Fnormal i point = w.1 := congrArg Prod.fst hCoord
  have hImage : N i point = x :=
    (hChart i point hPoint).2.2.symm.trans ((congrArg (p i) hf).trans hp₁)
  have hBase : (0,b) ∈ Ω i := ⟨Metric.mem_ball_self (hr i), hb⟩
  have hf₀ : Fnormal i (0,b) = b := congrArg Prod.fst (hDiagonal i b hb)
  have hImage₀ : N i (0,b) = y :=
    (hChart i (0,b) hBase).2.2.symm.trans ((congrArg (p i) hf₀).trans hp)
  run_tac do liftM (recordBoundary "ACTIVE_PATCH_SAME_COORD_LINV_AND_NATIVE_POINTS")
  exact ⟨b, hb, hp, hχ, hp₁, hw, hPoint, hCoord, hSecond, hImage, hImage₀⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalFixedTubeFitsItsActualHeatPatches
