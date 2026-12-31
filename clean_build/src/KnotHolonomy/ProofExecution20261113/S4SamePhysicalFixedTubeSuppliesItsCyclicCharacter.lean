import KnotHolonomy.ProofExecution20261113.S4SameAmbientTwistedHeatInActualFixedTube
import KnotHolonomy.ProofExecution20261113.S4FixedSurfaceNormalHeatLocalization
import KnotHolonomy.ProofExecution20261113.S4SameCyclicSpectralDiagonalCharacter

noncomputable section
open Set Filter Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology Matrix ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

namespace KnotHolonomy.ProofExecution20261113.S4SamePhysicalFixedTubeSuppliesItsCyclicCharacter

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B759:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_67f5482b988c_B759_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B759" then
    IO.FS.withFile "B759_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem sineHalfNonzero {r ν : ℕ} (hr : 0 < r) (hrν : r < ν) :
    Real.sin ((2 * Real.pi * (r : ℝ) / (ν : ℝ)) / 2) ≠ 0 := by
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hr.trans hrν
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrν' : (r : ℝ) < (ν : ℝ) := by exact_mod_cast hrν
  rw [show (2 * Real.pi * (r : ℝ) / (ν : ℝ)) / 2 = Real.pi * (r : ℝ) / (ν : ℝ) by ring]
  exact (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hr') hν)
    ((div_lt_iff₀ hν).2 (by simpa only [mul_comm] using mul_lt_mul_of_pos_left hrν' Real.pi_pos))).ne'

private theorem sumWithoutZero (N : ℕ) (f : ℕ → ℂ) (hf : f 0 = 0) :
    (∑ j ∈ Finset.Icc 0 N, f j) = ∑ j ∈ Finset.Icc 1 N, f j := by
  have hIndices : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hNotMem : 0 ∉ Finset.Icc 1 N := fun h => by
    have := (Finset.mem_Icc.mp h).1
    omega
  rw [hIndices, Finset.sum_insert hNotMem, hf, zero_add]

run_cmd recordBoundary "HALF_ANGLE_AND_ZERO_INDEX"


set_option linter.unusedTactic false in
theorem the_same_actual_fixed_tube_heat_gives_its_original_cyclic_character :
let S4 := S4StereographicMetric.S4;
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let radius := fun z : W => Real.sqrt (z.1^2 + z.2^2);
let radiusS := fun y : S4 => radius ((y : E5) 3,(y : E5) 4);
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);

∀ (n k ν r m : ℕ) (ε : ℝ), 0 < r → r < ν → 0 < ε → ε < Real.pi / 2 →
  let V := EuclideanSpace ℂ (Fin (n+n));
  let M := V →L[ℂ] V;
  let tr := fun L : M => LinearMap.trace ℂ V L.toLinearMap;
  let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
  let θgen := 2 * Real.pi / (ν : ℝ);
  let x := fun y : S4 => ((RoundS4CyclicGeometry.sphereRotate (-θgen))^[r]) y;
  let angle := fun y : S4 => InnerProductGeometry.angle (y : E5) (x y : E5);



  let tube := {y : S4 | radiusS y < Real.sin ε};
  ∀ (Γ : M) (Heat : ℝ → S4 × S4 → M)
    (ρ : Fin k → S4 → ℝ) (Uloc : Fin k → ℕ → S4 × S4 → M)
    (Tpow : ℕ → S4 → M) (B : ℝ), 0 ≤ B →
    Continuous (Tpow r) →
    (∀ i : Fin k, Continuous (ρ i)) →
    (∀ (i : Fin k) (j : ℕ), Continuous (Uloc i j)) →
    let K := fun (t : ℝ) (y : S4) => ∑ i : Fin k, ρ i y •
      ((((4 * Real.pi * t)^2)⁻¹ * Real.exp (-(angle y)^2 / (4*t))) •
        ∑ j ∈ Finset.range (m+2+1), t^j • Uloc i j (x y,y));
    (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 → ∀ y : S4,
      ‖Heat t (x y,y) - K t y‖ ≤ B * t^(m+1)) →
    (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      Integrable (fun y : S4 => tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y))))) μ) →
    let a := fun (j : ℕ) (y : S4) => ∑ i : Fin k, (ρ i y : ℂ) *
      tr (Γ.comp ((Tpow r y).comp (Uloc i j (x y,y))));
    ∀ (ell : ℕ) (charge : ℤ) (lineCurvature : Axis → ℂ)
      (axChart : E2 → Axis),
      (∀ u : E2, (axChart u : S4) = S4StereographicMetric.sphereMap false (emb u)) →
      let area := Measure.map axChart ((volume : Measure E2).withDensity
        (fun u : E2 => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb u))^2)));
      Integrable lineCurvature area →
      (Complex.I / (2 * (Real.pi : ℂ))) * (∫ y : Axis, lineCurvature y ∂area) = (charge : ℂ) →
      (∀ y ∈ tube, a 0 y = 0) →
      let s := Real.sin (θ / 2);
      (∀ y : Axis, a 1 (y : S4) = (4 * (s : ℂ)) *
        (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
          Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) * lineCurvature y) →
      ∀ (VK : Type u) [AddCommGroup VK] [Module ℂ VK] [FiniteDimensional ℂ VK]
        (ρK : Representation ℂ (Multiplicative (ZMod (2 * ν))) VK),
        let traceK := LinearMap.trace ℂ VK (ρK (Multiplicative.ofAdd (r : ZMod (2 * ν))));
        let physicalTrace := fun t : ℝ =>
          ∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y)))) ∂μ;
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, physicalTrace t = -traceK) →
        Tendsto physicalTrace (𝓝[Set.Ioi 0] 0)
          (𝓝 (-(charge : ℂ) * ((Real.sin ((ell : ℝ) * θ) : ℂ) / (s : ℂ)))) ∧
        traceK = (charge : ℂ) * (Real.sin ((ell : ℝ) * θ) : ℂ) / (s : ℂ) := by
  intro S4 E2 E4 E5 Axis W
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ radius radiusS emb n k ν r m ε hr hrν hε hHalf V M tr θ θgen x angle tube
  intro Γ Heat ρ Uloc Tpow B hB hT hρ hU K hHeat hIntegrable a
  intro ell charge lineCurvature axChart hChart area hCurvature hCharge hZero s hOne
  intro VK _ _ _ ρK traceK physicalTrace hCharacter
  let weight := fun (t : ℝ) (y : S4) => (Real.exp (-(angle y)^2 / (4*t)) : ℂ)
  let phase := fun z : W => 4 * (Real.arcsin (|s| * Real.sin (radius z)))^2
  let ball := {q : Axis × W | radius q.2 < ε}
  let jac := fun z : W => (Real.cos (radius z))^2 * Real.sinc (radius z)
  let coeff := fun (t : ℝ) (j : ℕ) => (t : ℂ)^j / ((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2)
  let remainder := fun (t : ℝ) =>
    (∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y) - K t y))) ∂μ) +
      ∑ j ∈ Finset.Icc 0 (m+2), coeff t j * ∫ y in tubeᶜ, weight t y * a j y ∂μ
  have hTube :=
    S4SameAmbientTwistedHeatInActualFixedTube.same_ambient_twisted_heat_localizes_on_its_actual_fixed_tube
      n k ν r m ε hr hrν hε hHalf Γ Heat ρ Uloc Tpow B hB hT hρ hU hHeat hIntegrable
  obtain ⟨F, axisChart, _, _, _, _, hAxisChart, ⟨e, hE⟩, hFinite, hA, _, hRemainder, hExpansion⟩ :=
    hTube
  have axisChartEq : axisChart = axChart :=
    funext fun u => Subtype.ext ((hAxisChart u).trans (hChart u).symm)
  subst axisChart
  letI : IsFiniteMeasure area := hFinite
  let A := fun (j : ℕ) (q : Axis × W) =>
    if radius q.2 < ε then (jac q.2 : ℂ) * a j (F q) else 0
  let weighted := fun (t : ℝ) (f : Axis × W → ℂ) =>
    ∫ q, (if radius q.2 < ε then (Real.exp (-phase q.2 / (4*t)) : ℂ) * f q else 0)
      ∂(area.prod (volume : Measure W))
  have nativeE : ∀ q : ↥ball, (e q : S4) = F q.1 := hE
  have nativeExpansion (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      physicalTrace t = remainder t + ∑ j ∈ Finset.Icc 0 (m+2), coeff t j * weighted t (A j) :=
    hExpansion t ht
  run_tac do liftM (recordBoundary "SAME_B731_TUBE_AND_AXIS_AREA")
  have hAZero (q : Axis × W) : A 0 q = 0 := by
    change (if radius q.2 < ε then (jac q.2 : ℂ) * a 0 (F q) else 0) = 0
    split
    · rename_i hq
      let qb : ↥ball := ⟨q, hq⟩
      have hFq : F q ∈ tube := by
        rw [← nativeE qb]
        exact (e qb).2
      rw [hZero (F q) hFq, mul_zero]
    · rfl
  have hWZero (t : ℝ) : weighted t (A 0) = 0 := by
    simp only [weighted, hAZero, mul_zero, ite_self, integral_zero]
  have hPositiveIndices (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      physicalTrace t = remainder t + ∑ j ∈ Finset.Icc 1 (m+2), coeff t j * weighted t (A j) := by
    rw [nativeExpansion t ht, sumWithoutZero (m+2) _ (by rw [hWZero, mul_zero])]
  have hAnalytic (j : ℕ) : Measurable (A j) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖A j q‖ ≤ C) ∧
      (∀ y : Axis, ContinuousAt (fun z : W => A j (y,z)) 0) := by
    obtain ⟨hm, hb, hc, _⟩ := hA j
    exact ⟨hm, hb, hc⟩
  have hFirst (y : Axis) : A 1 (y,(0 : W)) = (4 * (s : ℂ)) *
      (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
        Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) * lineCurvature y := by
    exact ((hA 1).2.2.2 y).trans (hOne y)
  have hs : s ≠ 0 := sineHalfNonzero hr hrν
  have hLimit : Tendsto
      (fun t : ℝ => remainder t + ∑ j ∈ Finset.Icc 1 (m+2), coeff t j * weighted t (A j))
      (𝓝[Set.Ioi 0] 0) (𝓝 (-(charge : ℂ) * (Real.sin ((ell : ℝ) * θ) : ℂ) / (s : ℂ))) :=
    S4FixedSurfaceNormalHeatLocalization.round_nonidentity_fixed_surface_coefficient
      Axis area θ ε ell (m+2) hs hε hHalf (by omega) A lineCurvature charge remainder
      hAnalytic hCurvature hCharge hFirst hRemainder
  run_tac do liftM (recordBoundary "SAME_AGY04_FIRST_COEFFICIENT_LIMIT")
  have hBand : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, t ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  have hPhysical : Tendsto physicalTrace (𝓝[Set.Ioi 0] 0)
      (𝓝 (-(charge : ℂ) * ((Real.sin ((ell : ℝ) * θ) : ℂ) / (s : ℂ)))) := by
    rw [← mul_div_assoc]
    refine hLimit.congr' ?_
    filter_upwards [hBand] with t ht
    exact (hPositiveIndices t ht).symm
  have hFromSpectral : Tendsto physicalTrace (𝓝[Set.Ioi 0] 0) (𝓝 (-traceK)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hBand] with t ht
    exact (hCharacter t ht).symm
  refine ⟨hPhysical, ?_⟩
  apply neg_injective
  simpa only [neg_mul, mul_div_assoc] using tendsto_nhds_unique hFromSpectral hPhysical


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SamePhysicalFixedTubeSuppliesItsCyclicCharacter
