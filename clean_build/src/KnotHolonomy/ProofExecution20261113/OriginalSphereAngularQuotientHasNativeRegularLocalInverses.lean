import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian
import KnotHolonomy.ProofExecution20261113.OriginalKillingTransitionsAreSmoothOnTheirActualRegularOverlaps

noncomputable section
open Set Filter Function Complex KnotHolonomy.ProofExecution20261113
open scoped BigOperators Matrix Matrix.Norms.Elementwise _root_.Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientHasNativeRegularLocalInverses

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B851:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B837_B838_B847"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S4 := S4StereographicMetric.S4

private def planeCoord (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def sphereCoord (p : E5) : ℂ := (p 3 : ℂ) + (p 4 : ℂ) * Complex.I
private def angular (ν : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν

private def regularPlane : Set E4 := {x | planeCoord x ≠ 0}
private def regularSphere : Set S4 := {p | sphereCoord (p : E5) ≠ 0}

private def readChart (c : Bool) : OpenPartialHomeomorph S4 E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem eq_plane {x y : E4}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (hz : planeCoord x = planeCoord y) : x = y := by
  have h2 : x 2 = y 2 := by simpa [planeCoord] using congrArg Complex.re hz
  have h3 : x 3 = y 3 := by simpa [planeCoord] using congrArg Complex.im hz
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem eq_ambient {x y : E5}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (hz : sphereCoord x = sphereCoord y) : x = y := by
  have h3 : x 3 = y 3 := by simpa [sphereCoord] using congrArg Complex.re hz
  have h4 : x 4 = y 4 := by simpa [sphereCoord] using congrArg Complex.im hz
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem angular_ne_zero_iff (ν : ℕ) (z : ℂ) : angular ν z ≠ 0 ↔ z ≠ 0 := by
  constructor
  · rintro hz rfl
    exact hz (by simp [angular])
  · intro hz
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact mul_ne_zero hn (pow_ne_zero _ (div_ne_zero hz hn))

private theorem regularPlane_open : IsOpen regularPlane := by
  have h2 : Continuous (fun x : E4 => x 2) := (PiLp.proj (𝕜 := ℝ) 2 _ 2).continuous
  have h3 : Continuous (fun x : E4 => x 3) := (PiLp.proj (𝕜 := ℝ) 2 _ 3).continuous
  exact isOpen_ne_fun
    ((Complex.continuous_ofReal.comp h2).add ((Complex.continuous_ofReal.comp h3).mul continuous_const))
    continuous_const

private theorem regularSphere_open : IsOpen regularSphere := by
  have h3 : Continuous (fun x : E5 => x 3) := (PiLp.proj (𝕜 := ℝ) 2 _ 3).continuous
  have h4 : Continuous (fun x : E5 => x 4) := (PiLp.proj (𝕜 := ℝ) 2 _ 4).continuous
  have hz : Continuous sphereCoord :=
    (Complex.continuous_ofReal.comp h3).add ((Complex.continuous_ofReal.comp h4).mul continuous_const)
  exact isOpen_ne_fun (hz.comp continuous_subtype_val) continuous_const

private theorem sphereCoord_north : sphereCoord RoundS4CyclicGeometry.north = 0 := by
  simp [sphereCoord, RoundS4CyclicGeometry.north]

private theorem sphereCoord_south : sphereCoord (-RoundS4CyclicGeometry.north) = 0 := by
  simp [sphereCoord, RoundS4CyclicGeometry.north]

private theorem read_source (c : Bool) (p : S4) (hp : p ∈ regularSphere) :
    p ∈ (readChart c).source := by
  change sphereCoord (p : E5) ≠ 0 at hp
  cases c
  · exact (RoundS4CyclicGeometry.chartZero_source p).2 (fun h => hp (h ▸ sphereCoord_south))
  · exact (RoundS4CyclicGeometry.chartInfinity_source p).2 (fun h => hp (h ▸ sphereCoord_north))

private theorem read_left (c : Bool) (p : S4) (hp : p ∈ regularSphere) :
    S4StereographicMetric.sphereMap c (readChart c p) = p := by
  have hs := read_source c p hp
  have hc := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← hc.1]
    exact RoundS4CyclicGeometry.chartZero_leftInverse p
      ((RoundS4CyclicGeometry.chartZero_source p).1 hs)
  · rw [← hc.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_leftInverse p
      ((RoundS4CyclicGeometry.chartInfinity_source p).1 hs)

private theorem read_right (c : Bool) (x : E4) :
    readChart c (S4StereographicMetric.sphereMap c x) = x := by
  have hc := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← hc.1]
    exact RoundS4CyclicGeometry.chartZero_inverse x
  · rw [← hc.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_inverse x

private theorem read_smooth (c : Bool) (p : S4) (hp : p ∈ regularSphere) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ (readChart c) p := by
  have hs := read_source c p hp
  cases c
  · exact RoundS4CyclicGeometry.chartZeroOPH_smooth.contMDiffAt
      (RoundS4CyclicGeometry.chartZeroOPH.open_source.mem_nhds hs)
  · exact RoundS4CyclicGeometry.chartInfinityOPH_smooth.contMDiffAt
      (RoundS4CyclicGeometry.chartInfinityOPH.open_source.mem_nhds hs)

private theorem sphereMap_normal (c : Bool) (x : E4) :
    sphereCoord (S4StereographicMetric.sphereMap c x : E5) =
      (S4StereographicMetric.conformalFactor x : ℂ) * planeCoord x := by
  cases c <;>
    change ((2 * x 2 / S4StereographicMetric.denominator x : ℝ) : ℂ) +
      ((2 * x 3 / S4StereographicMetric.denominator x : ℝ) : ℂ) * Complex.I =
      ((2 / S4StereographicMetric.denominator x : ℝ) : ℂ) *
        ((x 2 : ℂ) + (x 3 : ℂ) * Complex.I)
  all_goals push_cast; ring

private theorem read_regular (c : Bool) (p : S4) (hp : p ∈ regularSphere) :
    readChart c p ∈ regularPlane := by
  intro hz
  have h := sphereMap_normal c (readChart c p)
  rw [read_left c p hp, show planeCoord (readChart c p) = 0 from hz, mul_zero] at h
  exact hp h

run_cmd recordBoundary "ACTUAL_CHART_SOURCES_READBACK_AND_SMOOTHNESS"

private def angularMap (ν : ℕ) (x : E4) : E4 :=
  !₂[x 0, x 1, (angular ν (planeCoord x)).re, (angular ν (planeCoord x)).im]

private theorem angularMap_normal (ν : ℕ) (x : E4) :
    planeCoord (angularMap ν x) = angular ν (planeCoord x) :=
  Complex.re_add_im _

private theorem angularMap_smooth (ν : ℕ) : ContDiffOn ℝ ∞ (angularMap ν) regularPlane :=
  (OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian.1 ν).1

private theorem angularMap_inverse (ν ell : ℕ) (hpos : 0 < 2 * ell) (hlt : 2 * ell < ν)
    (x : E4) (hx : x ∈ regularPlane) :
    ∃ r4 : E4 → E4,
      r4 (angularMap ν x) = x ∧ ContDiffAt ℝ ∞ r4 (angularMap ν x) ∧
      (∀ᶠ y in 𝓝 (angularMap ν x), angularMap ν (r4 y) = y) ∧
      (∀ᶠ y in 𝓝 x, r4 (angularMap ν y) = y) := by
  obtain ⟨Q, _, _, hcoords, hinv, _⟩ :=
    OriginalKillingTransitionsAreSmoothOnTheirActualRegularOverlaps.the_original_Killing_transitions_are_smooth_on_their_actual_regular_overlaps ν ell hpos hlt
  have hQ : (Q : E4 → E4) = angularMap ν := by
    funext y
    obtain ⟨h0, h1, hz⟩ := hcoords y
    exact eq_plane h0 h1 (hz.trans (angularMap_normal ν y).symm)
  simpa only [hQ] using hinv x hx

private theorem angular_commutes (ν ell : ℕ) (hpos : 0 < 2 * ell) (hlt : 2 * ell < ν)
    (q : ContinuousMap S4 S4)
    (hq : ∀ p : S4, (q p : E5) 0 = (p : E5) 0 ∧
      (q p : E5) 1 = (p : E5) 1 ∧ (q p : E5) 2 = (p : E5) 2 ∧
      sphereCoord (q p : E5) = angular ν (sphereCoord (p : E5))) :
    ∀ (c : Bool) (x : E4), q (S4StereographicMetric.sphereMap c x) =
      S4StereographicMetric.sphereMap c (angularMap ν x) := by
  obtain ⟨Q4, Q5, _, q4, _, _, _, _, h4, h5, _, _, _, hq4, _, _, _, _, hcomm, _⟩ :=
    OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts.the_original_sphere_angular_quotient_commutes_with_its_two_native_charts ν ell hpos hlt
  have hPlane (x : E4) : Q4 x = angularMap ν x := by
    obtain ⟨h0, h1, hz, _⟩ := h4 x
    exact eq_plane h0 h1 (hz.trans (angularMap_normal ν x).symm)
  have hSphere (p : S4) : q p = q4 p := by
    apply Subtype.ext
    refine (?_ : (q p : E5) = Q5 p).trans (hq4 p).symm
    obtain ⟨hq0, hq1, hq2, hqz⟩ := hq p
    obtain ⟨h50, h51, h52, h5z, _⟩ := h5 (p : E5)
    exact eq_ambient (hq0.trans h50.symm) (hq1.trans h51.symm) (hq2.trans h52.symm)
      (hqz.trans h5z.symm)
  intro c x
  rw [hSphere, hcomm, hPlane]

run_cmd recordBoundary "PUBLISHED_ANGULAR_MAPS_AND_LOCAL_INVERSES_IDENTIFIED"

theorem the_original_sphere_angular_quotient_has_native_regular_local_inverses :
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S4 := S4StereographicMetric.S4;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let regular : Set S4 := {p | z5 (p : E5) ≠ 0};
let normal := fun (ν : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν;
let read : Bool → OpenPartialHomeomorph S4 E4 := fun c => if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH;
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  ∀ (q : ContinuousMap S4 S4),
    (∀ p : S4, (q p : E5) 0 = (p : E5) 0 ∧
      (q p : E5) 1 = (p : E5) 1 ∧ (q p : E5) 2 = (p : E5) 2 ∧
      z5 (q p : E5) = normal ν (z5 (p : E5))) →
    IsOpen regular ∧
    (∀ p : S4, q p ∈ regular ↔ p ∈ regular) ∧
    (∀ (c : Bool) (p : S4), p ∈ regular →
      p ∈ (read c).source ∧ z4 (read c p) ≠ 0 ∧
      S4StereographicMetric.sphereMap c (read c p) = p ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ (read c) p) ∧
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ q regular ∧
    ∀ p ∈ regular, ∀ c : Bool,
      ∃ r4 : E4 → E4,
        let r := fun y : S4 => S4StereographicMetric.sphereMap c (r4 (read c y));
        r4 (read c (q p)) = read c p ∧
        ContDiffAt ℝ ∞ r4 (read c (q p)) ∧
        r (q p) = p ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ r (q p) ∧
        (∀ᶠ y in 𝓝 (q p), q (r y) = y) ∧ (∀ᶠ y in 𝓝 p, r (q y) = y)
:= by
  intro _ _ _ _ _ _ _ _ ν ell hpos hlt q hq
  have hcomm := angular_commutes ν ell hpos hlt q hq
  have hreg (p : S4) : q p ∈ regularSphere ↔ p ∈ regularSphere := by
    change sphereCoord (q p : E5) ≠ 0 ↔ sphereCoord (p : E5) ≠ 0
    have hz : sphereCoord (q p : E5) = angular ν (sphereCoord (p : E5)) := (hq p).2.2.2
    rw [hz, angular_ne_zero_iff]
  have hreadq (c : Bool) (p : S4) (hp : p ∈ regularSphere) :
      readChart c (q p) = angularMap ν (readChart c p) := by
    calc
      readChart c (q p) =
          readChart c (q (S4StereographicMetric.sphereMap c (readChart c p))) := by
            rw [read_left c p hp]
      _ = angularMap ν (readChart c p) := by rw [hcomm, read_right]
  refine ⟨regularSphere_open, hreg, ?_, ?_, ?_⟩
  · intro c p hp
    exact ⟨read_source c p hp, read_regular c p hp, read_left c p hp, read_smooth c p hp⟩
  · intro p hp
    have hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞
        (fun y : S4 => S4StereographicMetric.sphereMap false (angularMap ν (readChart false y))) p :=
      (S4StereographicMetric.sphereMap_smooth false ∞).contMDiffAt.comp p
        (((angularMap_smooth ν).contDiffAt
          (regularPlane_open.mem_nhds (read_regular false p hp))).contMDiffAt.comp p
            (read_smooth false p hp))
    apply (hf.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [regularSphere_open.mem_nhds hp] with y hy
    change q y = S4StereographicMetric.sphereMap false (angularMap ν (readChart false y))
    rw [← hcomm, read_left false y hy]
  · intro p hp c
    let x := readChart c p
    have hqp : q p ∈ regularSphere := (hreg p).2 hp
    obtain ⟨r4, hr4, hs4, hl4, hr4'⟩ := angularMap_inverse ν ell hpos hlt x (read_regular c p hp)
    have hpoint : readChart c (q p) = angularMap ν x := hreadq c p hp
    have hv : r4 (readChart c (q p)) = x := hpoint ▸ hr4
    have hs : ContDiffAt ℝ ∞ r4 (readChart c (q p)) := hpoint ▸ hs4
    refine ⟨r4, hv, hs, ?_, ?_, ?_, ?_⟩
    · change S4StereographicMetric.sphereMap c (r4 (readChart c (q p))) = p
      rw [hv]
      exact read_left c p hp
    · exact (S4StereographicMetric.sphereMap_smooth c ∞).contMDiffAt.comp (q p)
        (hs.contMDiffAt.comp (q p) (read_smooth c (q p) hqp))
    · have hto : Tendsto (readChart c) (𝓝 (q p)) (𝓝 (angularMap ν x)) := by
        rw [← hpoint]
        exact (read_smooth c (q p) hqp).continuousAt
      have he : ∀ᶠ y in 𝓝 (q p), angularMap ν (r4 (readChart c y)) = readChart c y := hto hl4
      filter_upwards [regularSphere_open.mem_nhds hqp, he] with y hy hey
      change q (S4StereographicMetric.sphereMap c (r4 (readChart c y))) = y
      rw [hcomm, hey, read_left c y hy]
    · have hto : Tendsto (readChart c) (𝓝 p) (𝓝 x) := (read_smooth c p hp).continuousAt
      have he : ∀ᶠ y in 𝓝 p, r4 (angularMap ν (readChart c y)) = readChart c y := hto hr4'
      filter_upwards [regularSphere_open.mem_nhds hp, he] with y hy hey
      change S4StereographicMetric.sphereMap c (r4 (readChart c (q y))) = y
      rw [hreadq c y hy, hey, read_left c y hy]

run_cmd recordBoundary "EXACT_NATIVE_REGULAR_LOCAL_INVERSES"
end KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientHasNativeRegularLocalInverses

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B851:SOURCE_EOF:NOT_PASS"
  out.flush
