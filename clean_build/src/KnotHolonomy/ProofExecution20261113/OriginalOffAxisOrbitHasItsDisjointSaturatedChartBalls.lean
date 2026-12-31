import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalKillingCocycleBuildsItsSmoothCoarseBundle
import KnotHolonomy.ProofExecution20261113.OriginalNativeTubeTransitionsPreserveNormalRays

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalOffAxisOrbitHasItsDisjointSaturatedChartBalls

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B881:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bfad93998c7e_B881_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B881" then
    IO.FS.withFile "B881_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open Filter Function
open scoped _root_.Topology

private abbrev S := S4StereographicMetric.S4
private abbrev E5 := RoundS4CyclicGeometry.E5
private abbrev axis := RoundS4CyclicGeometry.axis

private def angle (ν : ℕ) : ℝ := 2 * Real.pi / (ν : ℝ)

private def orbit (ν j : ℕ) (x : S) : S :=
  RoundS4CyclicGeometry.sphereRotate ((j : ℝ) * angle ν) x

private theorem axis_closed : IsClosed axis := by
  have hAmbient (i : Fin 5) : Continuous (fun p : E5 => p i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i
  have hc (i : Fin 5) : Continuous (fun p : S => (p : E5) i) :=
    (hAmbient i).comp continuous_subtype_val
  exact (isClosed_eq (hc 3) continuous_const).inter (isClosed_eq (hc 4) continuous_const)

private theorem fixed_rotation_on_axis (φ : ℝ) (hφ : 0 < φ) (hφ' : φ < 2 * Real.pi)
    (x : S) (hfix : RoundS4CyclicGeometry.sphereRotate φ x = x) : x ∈ axis := by
  have hcne : Real.cos φ ≠ 1 := by
    intro hc
    have hzero := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hφ').mp hc
    linarith
  have h3 := congrArg (fun p : S => (p : E5) 3) hfix
  have h4 := congrArg (fun p : S => (p : E5) 4) hfix
  change Real.cos φ * x.1 3 - Real.sin φ * x.1 4 = x.1 3 at h3
  change Real.sin φ * x.1 3 + Real.cos φ * x.1 4 = x.1 4 at h4
  have hdet : 0 < (Real.cos φ - 1) ^ 2 + (Real.sin φ) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hcne)) (sq_nonneg _)
  have hzero₃ : ((Real.cos φ - 1) ^ 2 + (Real.sin φ) ^ 2) * x.1 3 = 0 := by
    linear_combination (Real.cos φ - 1) * h3 + Real.sin φ * h4
  have hzero₄ : ((Real.cos φ - 1) ^ 2 + (Real.sin φ) ^ 2) * x.1 4 = 0 := by
    linear_combination -Real.sin φ * h3 + (Real.cos φ - 1) * h4
  exact ⟨(mul_eq_zero.mp hzero₃).resolve_left hdet.ne',
    (mul_eq_zero.mp hzero₄).resolve_left hdet.ne'⟩

private theorem orbit_centers_distinct (ν : ℕ) (hν : 0 < ν) (x : S) (hx : x ∉ axis) :
    Injective (fun j : Fin ν => orbit ν j.val x) := by
  have hνr : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  have hθ : 0 < angle ν := div_pos Real.two_pi_pos hνr
  have hPeriodAngle : (ν : ℝ) * angle ν = 2 * Real.pi := by
    unfold angle
    field_simp [hνr.ne']
  have hSeparated (i j : ℕ) (hij : i < j) (hj : j < ν) : orbit ν i x ≠ orbit ν j x := by
    intro he
    have hijr : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    have hjr : (j : ℝ) < (ν : ℝ) := by exact_mod_cast hj
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
    let φ : ℝ := ((j : ℝ) - (i : ℝ)) * angle ν
    have hφ : 0 < φ := mul_pos (sub_pos.mpr hijr) hθ
    have hφ' : φ < 2 * Real.pi := by
      rw [← hPeriodAngle]
      exact mul_lt_mul_of_pos_right (show (j : ℝ) - (i : ℝ) < (ν : ℝ) by linarith) hθ
    have hFix : RoundS4CyclicGeometry.sphereRotate φ x = x := calc
      _ = RoundS4CyclicGeometry.sphereRotate (-((i : ℝ) * angle ν)) (orbit ν j x) := by
        rw [orbit, RoundS4CyclicGeometry.sphereRotate_add]
        congr 1
        dsimp [φ]
        ring
      _ = RoundS4CyclicGeometry.sphereRotate (-((i : ℝ) * angle ν)) (orbit ν i x) :=
        congrArg (RoundS4CyclicGeometry.sphereRotate (-((i : ℝ) * angle ν))) he.symm
      _ = _ := by
        rw [orbit, RoundS4CyclicGeometry.sphereRotate_add, neg_add_cancel,
          RoundS4CyclicGeometry.sphereRotate_zero]
    exact hx (fixed_rotation_on_axis φ hφ hφ' x hFix)
  intro i j he
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hSeparated i.val j.val h j.isLt he
  · exact hSeparated j.val i.val h i.isLt he.symm

private theorem orbit_add (ν j k : ℕ) (x : S) :
    orbit ν k (orbit ν j x) = orbit ν (k + j) x := by
  simp only [orbit, RoundS4CyclicGeometry.sphereRotate_add, Nat.cast_add, add_mul]

private theorem orbit_mod (ν : ℕ) (hν : 0 < ν) (n : ℕ) (x : S) :
    orbit ν (n % ν) x = orbit ν n x := by
  let g : S → S := RoundS4CyclicGeometry.gamma ν hν
  have hP : g^[ν] = id := funext (RoundS4CyclicGeometry.gamma_iterate ν hν)
  have hM : g^[ν * (n / ν)] = id := by
    rw [Function.iterate_mul, hP, Function.iterate_id]
  have hIter : g^[n] x = g^[n % ν] x := calc
    _ = g^[n % ν + ν * (n / ν)] x :=
      congrArg (fun k : ℕ => g^[k] x) (Nat.mod_add_div n ν).symm
    _ = _ := by rw [Function.iterate_add_apply, hM]; rfl
  simpa only [g, RoundS4CyclicGeometry.gamma, RoundS4CyclicGeometry.sphereRotate_iterate, angle, orbit]
    using hIter.symm

private theorem orbit_image_ball (ν j : ℕ) (x : S) (ε : ℝ) :
    orbit ν j '' Metric.ball x ε = Metric.ball (orbit ν j x) ε := by
  have hI : Isometry (orbit ν j) := RoundS4CyclicGeometry.sphereRotate_isometry ((j : ℝ) * angle ν)
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    change dist (orbit ν j p) (orbit ν j x) < ε
    rw [hI.dist_eq]
    exact hp
  · intro hy
    let p : S := RoundS4CyclicGeometry.sphereRotate (-((j : ℝ) * angle ν)) y
    have hp : orbit ν j p = y := by
      change RoundS4CyclicGeometry.sphereRotate ((j : ℝ) * angle ν)
        (RoundS4CyclicGeometry.sphereRotate (-((j : ℝ) * angle ν)) y) = y
      rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel,
        RoundS4CyclicGeometry.sphereRotate_zero]
    refine ⟨p, ?_, hp⟩
    change dist p x < ε
    rw [← hI.dist_eq p x, hp]
    exact hy

run_cmd recordBoundary "ORIGINAL_OFF_AXIS_DISTINCT_CENTERS_ISOMETRY_AND_PERIOD"

private theorem choose_radius (ν : ℕ) (c : Fin ν → S) (hc : Injective c) (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∀ i j : Fin ν, i ≠ j → 2 * ε ≤ dist (c i) (c j) := by
  let d : Fin ν × Fin ν → ℝ := fun p =>
    if p.1 = p.2 then r else dist (c p.1) (c p.2) / 2
  let radii : Finset ℝ := insert r (Finset.univ.image d)
  have hNonempty : radii.Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
  let ε : ℝ := radii.min' hNonempty
  have hMin : ε ∈ radii := Finset.min'_mem _ hNonempty
  have hPos : 0 < ε := by
    rcases Finset.mem_insert.mp hMin with he | he
    · exact he.symm ▸ hr
    · obtain ⟨⟨i, j⟩, _, hEq⟩ := Finset.mem_image.mp he
      rw [← hEq]
      by_cases h : i = j
      · simpa only [d, ite_eq_left h] using hr
      · have hDist : 0 < dist (c i) (c j) := dist_pos.mpr (fun he => h (hc he))
        simpa only [d, ite_eq_right h] using div_pos hDist (by norm_num : (0 : ℝ) < 2)
  refine ⟨ε, hPos, Finset.min'_le _ _ (Finset.mem_insert_self _ _), ?_⟩
  intro i j hij
  have hd : d (i, j) ∈ radii :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hLe : ε ≤ d (i, j) := Finset.min'_le radii _ hd
  have hHalf : ε ≤ dist (c i) (c j) / 2 := by simpa only [d, ite_eq_right hij] using hLe
  linarith

private theorem ball_orbit_package (ν : ℕ) (hν : 0 < ν) (q : ContinuousMap S S)
    (hFiber : ∀ x y : S, q x = q y ↔ ∃ j : ℕ, j < ν ∧ y = orbit ν j x)
    (x : S) (O : Set S) (hx : x ∉ axis) (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧
      let B := Metric.ball x ε
      let V := fun j : Fin ν => orbit ν j.val '' B
      let U := ⋃ j : Fin ν, V j
      B ⊆ O ∩ axisᶜ ∧
      (∀ j : Fin ν, V j = Metric.ball (orbit ν j.val x) ε) ∧
      (∀ i j : Fin ν, i ≠ j → Disjoint (V i) (V j)) ∧
      (∀ j : Fin ν, ContMDiff (𝓡 4) (𝓡 4) ∞ (orbit ν j.val)) ∧
      (∀ j k : Fin ν, orbit ν k.val '' V j =
        V ⟨(k.val + j.val) % ν, Nat.mod_lt _ hν⟩) ∧
      IsOpen U ∧ x ∈ U ∧ U ⊆ axisᶜ ∧
      ∀ p ∈ U, ∀ y : S, q p = q y → y ∈ U := by
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (hO.inter axis_closed.isOpen_compl) x ⟨hxO, hx⟩
  let c : Fin ν → S := fun j => orbit ν j.val x
  obtain ⟨ε, hε, hεr, hSep⟩ := choose_radius ν c (orbit_centers_distinct ν hν x hx) r hr
  let B : Set S := Metric.ball x ε
  let V : Fin ν → Set S := fun j => orbit ν j.val '' B
  let U : Set S := ⋃ j : Fin ν, V j
  have hB : B ⊆ O ∩ axisᶜ := (Metric.ball_subset_ball hεr).trans hBall
  have hV (j : Fin ν) : V j = Metric.ball (c j) ε := orbit_image_ball ν j.val x ε
  have hDisj (i j : Fin ν) (hij : i ≠ j) : Disjoint (V i) (V j) := by
    rw [hV i, hV j]
    refine Set.disjoint_left.mpr ?_
    intro z hi hj
    have h₁ : dist (c i) z < ε := by rw [dist_comm]; exact hi
    have h₂ : dist z (c j) < ε := hj
    have hLt : dist (c i) (c j) < 2 * ε :=
      (dist_triangle (c i) z (c j)).trans_lt (by linarith)
    exact (not_lt_of_ge (hSep i j hij)) hLt
  have hModulo (j k : Fin ν) : orbit ν k.val '' V j =
      V ⟨(k.val + j.val) % ν, Nat.mod_lt _ hν⟩ := by
    have he : orbit ν k.val ∘ orbit ν j.val = orbit ν ((k.val + j.val) % ν) := by
      funext p
      exact (orbit_add ν j.val k.val p).trans (orbit_mod ν hν _ p).symm
    change orbit ν k.val '' (orbit ν j.val '' B) = orbit ν ((k.val + j.val) % ν) '' B
    rw [← Set.image_comp, he]
  have hOpen (j : Fin ν) : IsOpen (V j) := by
    rw [hV j]
    exact Metric.isOpen_ball
  refine ⟨ε, hε, hB, hV, hDisj, (fun j => RoundS4CyclicGeometry.sphereRotate_smooth _), hModulo,
    isOpen_iUnion hOpen, ?_, ?_, ?_⟩
  · have h0 : orbit ν 0 x = x := by simp [orbit, RoundS4CyclicGeometry.sphereRotate_zero]
    exact mem_iUnion.mpr ⟨⟨0, hν⟩, x, Metric.mem_ball_self hε, h0⟩
  · intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    obtain ⟨y, hy, rfl⟩ := hj
    intro hAx
    have hI : Isometry (orbit ν j.val) :=
      RoundS4CyclicGeometry.sphereRotate_isometry ((j.val : ℝ) * angle ν)
    have hyFix : orbit ν j.val y = y :=
      hI.injective (RoundS4CyclicGeometry.axis_fixed _ (orbit ν j.val y) hAx)
    rw [hyFix] at hAx
    exact (hB hy).2 hAx
  · intro p hp y hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    obtain ⟨k, hk, rfl⟩ := (hFiber p y).mp hq
    let kf : Fin ν := ⟨k, hk⟩
    let l : Fin ν := ⟨(kf.val + j.val) % ν, Nat.mod_lt _ hν⟩
    have hMem : orbit ν kf.val p ∈ orbit ν kf.val '' V j := mem_image_of_mem _ hj
    have hSet : orbit ν kf.val '' V j = V l := hModulo j kf
    have hMem' : orbit ν kf.val p ∈ V l :=
      Eq.mp (congrArg (fun W : Set S => orbit ν kf.val p ∈ W) hSet) hMem
    exact mem_iUnion.mpr ⟨l, hMem'⟩

run_cmd recordBoundary "ORIGINAL_DISJOINT_BALL_UNION_AND_SAME_QUOTIENT_SATURATION"


theorem the_original_off_axis_orbit_has_its_disjoint_saturated_chart_balls :
let S := S4StereographicMetric.S4;
let Axis := RoundS4CyclicGeometry.axis;
∀ (ν : ℕ) (hν : 1 < ν),
  let θ := 2 * Real.pi / (ν : ℝ);
  let R := fun (j : ℕ) => RoundS4CyclicGeometry.sphereRotate ((j : ℝ) * θ);
  ∀ q : ContinuousMap S S,
    (∀ x y : S, q x = q y ↔ ∃ j : ℕ, j < ν ∧ y = R j x) →
    ∀ (x : S) (O : Set S), x ∉ Axis → IsOpen O → x ∈ O →
      ∃ ε : ℝ, 0 < ε ∧
        let B := Metric.ball x ε;
        let V := fun j : Fin ν => R j.val '' B;
        let U := ⋃ j : Fin ν, V j;
        B ⊆ O ∩ Axisᶜ ∧
        (∀ j : Fin ν, V j = Metric.ball (R j.val x) ε) ∧
        (∀ i j : Fin ν, i ≠ j → Disjoint (V i) (V j)) ∧
        (∀ (j : Fin ν), ContMDiff (𝓡 4) (𝓡 4) ∞ (R j.val)) ∧
        (∀ (j k : Fin ν), R k.val '' V j =
          V ⟨(k.val + j.val) % ν, Nat.mod_lt _ (lt_trans Nat.zero_lt_one hν)⟩) ∧
        IsOpen U ∧ x ∈ U ∧ U ⊆ Axisᶜ ∧
        ∀ p ∈ U, ∀ y : S, q p = q y → y ∈ U := by
  intro S₀ Axis₀ ν hν θ R q hFiber x O hx hO hxO
  exact ball_orbit_package ν (lt_trans Nat.zero_lt_one hν) q hFiber x O hx hO hxO

run_cmd recordBoundary "EXACT_ORIGINAL_OFF_AXIS_ORBIT_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalOffAxisOrbitHasItsDisjointSaturatedChartBalls
