import KnotHolonomy.Topology.CircleAngleWinding
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SpherePuncture
import KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates

noncomputable section
open Set DifferentialGeometry.Topology KnotHolonomy.ProofExecution20261113 KnotHolonomy.Topology.CircleFundamentalGroup
open scoped Matrix Matrix.Norms.Elementwise unitInterval _root_.Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalClutchFrameChangesPreserveItsIntegralDegreeAndWinding

open unitInterval

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B823:{stage}:NOT_PASS {stamp}"
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_870ff8e8f800_B823_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Ball (E : Type) [SeminormedAddCommGroup E] :=
  ↥(Metric.closedBall (0 : E) 1)

private def ballOrigin (E : Type) [SeminormedAddCommGroup E] : Ball E :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private def radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : I) (x : Ball E) : Ball E := ⟨(t : ℝ) • (x : E), by
  have hx : ‖(x : E)‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  calc (t : ℝ) * ‖(x : E)‖ ≤ (t : ℝ) * 1 := mul_le_mul_of_nonneg_left hx t.2.1
    _ ≤ 1 := by simpa only [mul_one] using t.2.2⟩

private theorem continuous_radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun v : I × Ball E => radial v.1 v.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] private theorem radial_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Ball E) : radial 0 x = ballOrigin E := by
  apply Subtype.ext
  exact zero_smul ℝ (x : E)

@[simp] private theorem radial_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Ball E) : radial 1 x = x := by
  apply Subtype.ext
  exact one_smul ℝ (x : E)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev S3 := ↥(Metric.sphere (0 : E4) 1)

private def quaternion (x : E4) : QMat := !![
  (x 0 : ℂ) + (x 1 : ℂ) * Complex.I, (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
  -(x 2 : ℂ) + (x 3 : ℂ) * Complex.I, (x 0 : ℂ) - (x 1 : ℂ) * Complex.I]

private def quaternionRead (g : QMat) : E4 :=
  !₂[(g 0 0).re, (g 0 0).im, (g 0 1).re, (g 0 1).im]

private theorem quaternion_membership (x : S3) : quaternion x ∈ SU2 :=
  OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume.2.1 x
    (by simpa only [Metric.mem_sphere, dist_zero_right] using x.2)

private theorem quaternion_read_inverse (g : SU2) :
    ‖quaternionRead g‖ = 1 ∧ quaternion (quaternionRead g) = (g : QMat) :=
  OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume.2.2.1 g g.2

private def sphereToGroup : C(S3, SU2) where
  toFun x := ⟨quaternion x, quaternion_membership x⟩
  continuous_toFun := ((
    OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume.2.2.2.1
      ).continuous.comp continuous_subtype_val).subtype_mk _

private def groupToSphere : C(SU2, S3) where
  toFun g := ⟨quaternionRead g, by
    simpa only [Metric.mem_sphere, dist_zero_right] using (quaternion_read_inverse g).1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ?_
    apply continuous_pi
    intro i
    fin_cases i <;>
      first
      | exact Complex.continuous_re.comp ((continuous_apply_apply _ _).comp continuous_subtype_val)
      | exact Complex.continuous_im.comp ((continuous_apply_apply _ _).comp continuous_subtype_val)

@[simp] private theorem sphereToGroup_read (g : SU2) : sphereToGroup (groupToSphere g) = g :=
  Subtype.ext (quaternion_read_inverse g).2

private theorem continuous_su2_inv : Continuous (fun g : SU2 => g⁻¹) := by
  apply _root_.Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun g : SU2 => star ((g : QMat) j i))
  exact continuous_star.comp ((continuous_apply_apply j i).comp continuous_subtype_val)

private theorem continuous_su2_mul {X : Type} [TopologicalSpace X] {f g : X → SU2}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x * g x) :=
  _root_.Topology.IsInducing.subtypeVal.continuous_iff.mpr
    ((continuous_subtype_val.comp hf).mul (continuous_subtype_val.comp hg))

private def sphereAxis (i : Fin 4) : S3 := ⟨EuclideanSpace.single i (1 : ℝ), by
  rw [Metric.mem_sphere, dist_zero_right]
  exact (PiLp.norm_single 2 (fun _ : Fin 4 => ℝ) i (1 : ℝ)).trans norm_one⟩

private theorem sphere_path_connected : PathConnectedSpace S3 := by
  let pole := sphereAxis 0
  let overlap := sphereAxis 1
  have h₁ : overlap ≠ pole := by
    intro h
    have hc := congrArg (fun x : S3 => (x : E4) (1 : Fin 4)) h
    simp [overlap, pole, sphereAxis] at hc
  have h₂ : overlap ≠ -pole := by
    intro h
    have hc := congrArg (fun x : S3 => (x : E4) (1 : Fin 4)) h
    simp [overlap, pole, sphereAxis, coe_neg_sphere] at hc
  have hPuncture (q : S3) : IsPathConnected ({q}ᶜ : Set S3) := by
    let _ := spherePuncture_contractible q
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  apply pathConnectedSpace_iff_univ.mpr
  rw [← spherePunctures_cover pole]
  exact (hPuncture pole).union (hPuncture (-pole)) ⟨overlap, h₁, h₂⟩

private def su2Path (g h : SU2) : Path g h := by
  letI := sphere_path_connected
  exact ((PathConnectedSpace.somePath (groupToSphere g) (groupToSphere h)).map
    sphereToGroup.continuous).cast (sphereToGroup_read g).symm (sphereToGroup_read h).symm

run_cmd recordBoundary "ACTUAL_QUATERNION_CONTINUOUS_COORDINATES"

theorem the_original_clutch_degree_is_invariant_under_its_two_four_ball_frame_changes :
let E4 := EuclideanSpace ℝ (Fin 4);
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let S := ↥(Metric.sphere (0 : E4) 1);
let D := ↥(Metric.closedBall (0 : E4) 1);
let readQ := fun g : G => (!₂[
  ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re,
  ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im,
  ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re,
  ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im] : E4);
let R := S4StereographicMetric.reflection;
∀ (j r : ContinuousMap S D),
  (∀ x : S, (j x : E4) = (x : E4)) →
  (∀ x : S, (r x : E4) = R (x : E4)) →
∀ (c cNew : ContinuousMap S G) (inChange outChange : ContinuousMap D G),
  (∀ x : S, cNew x = (outChange (r x))⁻¹ * c x * inChange (j x)) →
  ∃ f fNew : ContinuousMap S S,
    (∀ x : S, (f x : E4) = readQ (c x)) ∧
    (∀ x : S, (fNew x : E4) = readQ (cNew x)) ∧
    f.Homotopic fNew ∧ integralSingularHomologyMap 3 f = integralSingularHomologyMap 3 fNew
:= by
  intro E4 G S D readQ R j r _hj _hr c cNew inChange outChange hChange
  let mid : C(S, G) := ⟨fun x => (outChange (ballOrigin E4))⁻¹ * c x * inChange (ballOrigin E4),
    continuous_su2_mul (continuous_su2_mul continuous_const c.continuous) continuous_const⟩
  let Hradial : ContinuousMap.Homotopy mid cNew := {
    toFun := fun v => (outChange (radial v.1 (r v.2)))⁻¹ * c v.2 * inChange (radial v.1 (j v.2))
    continuous_toFun := by
      have hc (k : C(S, D)) : Continuous (fun v : I × S => radial v.1 (k v.2)) :=
        continuous_radial.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))
      exact continuous_su2_mul
        (continuous_su2_mul (continuous_su2_inv.comp (outChange.continuous.comp (hc r)))
          (c.continuous.comp continuous_snd)) (inChange.continuous.comp (hc j))
    map_zero_left := fun x => by simp only [radial_zero]; rfl
    map_one_left := fun x => by simpa only [radial_one] using (hChange x).symm }
  let pOut := su2Path (1 : G) (outChange (ballOrigin E4))
  let pIn := su2Path (1 : G) (inChange (ballOrigin E4))
  let Hconst : ContinuousMap.Homotopy c mid := {
    toFun := fun v => (pOut v.1)⁻¹ * c v.2 * pIn v.1
    continuous_toFun := continuous_su2_mul
      (continuous_su2_mul (continuous_su2_inv.comp (pOut.continuous.comp continuous_fst))
        (c.continuous.comp continuous_snd)) (pIn.continuous.comp continuous_fst)
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp only [Path.target]; rfl }
  let f := groupToSphere.comp c
  let fNew := groupToSphere.comp cNew
  have h : f.Homotopic fNew :=
    (ContinuousMap.Homotopic.refl groupToSphere).comp ⟨Hconst.trans Hradial⟩
  exact ⟨f, fNew, fun _ => rfl, fun _ => rfl, h, integralSingularHomologyMap_homotopic 3 h⟩

run_cmd recordBoundary "ACTUAL_DEGREE_HOMOTOPY_AND_INTEGRAL_MAP"

private def diskPoint (x : Circle) : Ball ℂ :=
  ⟨(x : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩

private theorem continuous_diskPoint : Continuous diskPoint :=
  continuous_subtype_val.subtype_mk _

private def reflection (x : Circle) : Circle := -x⁻¹

private theorem continuous_reflection : Continuous reflection :=
  (continuous_inv : Continuous (fun x : Circle => x⁻¹)).neg

private def turn (b : Circle) (t : I) : Circle := b * Circle.exp ((2 * Real.pi) * (t : ℝ))

private theorem continuous_turn : Continuous (fun v : Circle × I => turn v.1 v.2) :=
  continuous_fst.mul (Circle.exp.continuous.comp (continuous_const.mul
    (continuous_subtype_val.comp continuous_snd)))

@[simp] private theorem turn_zero (b : Circle) : turn b 0 = b := by simp [turn]
@[simp] private theorem turn_one (b : Circle) : turn b 1 = b := by simp [turn]

private def normalizedLoop (f : C(Circle, Circle)) (b : Circle) : Path (1 : Circle) 1 where
  toFun t := f (turn b t) * (f b)⁻¹
  continuous_toFun := (f.continuous.comp
    (continuous_turn.comp (continuous_const.prodMk continuous_id))).mul continuous_const
  source' := by simp
  target' := by simp

private theorem normalized_homotopy {f g : C(Circle, Circle)} (F : f.Homotopy g)
    {b b' : Circle} (a : Path b b') :
    (normalizedLoop f b).Homotopic (normalizedLoop g b') := by
  have hturn : Continuous (fun v : I × I => turn (a v.1) v.2) :=
    continuous_turn.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)
  let H : (normalizedLoop f b).Homotopy (normalizedLoop g b') := {
    toHomotopy := {
      toFun := fun v => F (v.1, turn (a v.1) v.2) * (F (v.1, a v.1))⁻¹
      continuous_toFun := (F.continuous.comp (continuous_fst.prodMk hturn)).mul
        (F.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_fst))).inv
      map_zero_left := fun t => by
        change F (0, turn (a 0) t) * (F (0, a 0))⁻¹ = f (turn b t) * (f b)⁻¹
        rw [a.source, F.apply_zero, F.apply_zero]
      map_one_left := fun t => by
        change F (1, turn (a 1) t) * (F (1, a 1))⁻¹ = g (turn b' t) * (g b')⁻¹
        rw [a.target, F.apply_one, F.apply_one] }
    prop' := by
      intro s t ht
      have ht' : t = 0 ∨ t = 1 := ht
      rcases ht' with rfl | rfl
      · change F (s, turn (a s) 0) * (F (s, a s))⁻¹ = normalizedLoop f b 0
        simp
      · change F (s, turn (a s) 1) * (F (s, a s))⁻¹ = normalizedLoop f b 1
        simp }
  exact ⟨H⟩

private abbrev loopClass (l : Path (1 : Circle) 1) : FundamentalGroup Circle 1 :=
  FundamentalGroup.fromPath ⟦l⟧

private theorem homotopic_loop_class {l l' : Path (1 : Circle) 1} (h : l.Homotopic l') :
    loopClass l = loopClass l' :=
  congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h)

private theorem normalize_two_constants (a b x y : Circle) :
    (a⁻¹ * x * b) * (a⁻¹ * y * b)⁻¹ = x * y⁻¹ := by
  have h (z : Circle) : a⁻¹ * z * b = z * (a⁻¹ * b) := by
    rw [mul_comm a⁻¹ z, mul_assoc]
  rw [h x, h y, mul_inv_rev, mul_assoc, ← mul_assoc (a⁻¹ * b), mul_inv_cancel, one_mul]

private theorem disk_frame_change (z zNew : C(Circle, Circle))
    (inChange outChange : C(Ball ℂ, Circle)) (b : Circle)
    (h : ∀ x : Circle, zNew x = (outChange (diskPoint (reflection x)))⁻¹ *
      z x * inChange (diskPoint x)) :
    loopClass (normalizedLoop z b) = loopClass (normalizedLoop zNew b) := by
  let mid : C(Circle, Circle) := ⟨fun x =>
    (outChange (ballOrigin ℂ))⁻¹ * z x * inChange (ballOrigin ℂ),
    (continuous_const.mul z.continuous).mul continuous_const⟩
  let F : mid.Homotopy zNew := {
    toFun := fun v => (outChange (radial v.1 (diskPoint (reflection v.2))))⁻¹ *
      z v.2 * inChange (radial v.1 (diskPoint v.2))
    continuous_toFun := by
      have hc {k : Circle → Ball ℂ} (hk : Continuous k) :
          Continuous (fun v : I × Circle => radial v.1 (k v.2)) :=
        continuous_radial.comp (continuous_fst.prodMk (hk.comp continuous_snd))
      exact ((outChange.continuous.comp (hc (continuous_diskPoint.comp
        continuous_reflection))).inv.mul (z.continuous.comp continuous_snd)).mul
        (inChange.continuous.comp (hc continuous_diskPoint))
    map_zero_left := fun x => by simp only [radial_zero]; rfl
    map_one_left := fun x => by simpa only [radial_one] using (h x).symm }
  have hm : normalizedLoop mid b = normalizedLoop z b := by
    apply Path.ext
    funext t
    exact normalize_two_constants (outChange (ballOrigin ℂ)) (inChange (ballOrigin ℂ))
      (z (turn b t)) (z b)
  exact congrArg loopClass hm.symm |>.trans
    (homotopic_loop_class (normalized_homotopy F (Path.refl b)))

run_cmd recordBoundary "DISK_COMPARISON_ACTUAL_BASED_HOMOTOPY"

private theorem reflection_turn (b : Circle) (t : I) :
    reflection (turn b t) = turn (reflection b) (unitInterval.symm t) := by
  have hphase : Circle.exp ((2 * Real.pi) * (1 - (t : ℝ))) =
      (Circle.exp ((2 * Real.pi) * (t : ℝ)))⁻¹ := by
    rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]
  change -(b * Circle.exp ((2 * Real.pi) * (t : ℝ)))⁻¹ =
    (-b⁻¹) * Circle.exp ((2 * Real.pi) * (1 - (t : ℝ)))
  rw [hphase, mul_inv_rev, neg_mul, mul_comm b⁻¹]

private theorem circle_lift (l : Path (1 : Circle) 1) :
    ∃ (θ : C(I, ℝ)) (n : ℤ), θ 0 = 0 ∧ θ 1 = n • (2 * Real.pi) ∧
      ∀ t : I, Circle.exp (θ t) = l t := by
  have h₀ : l 0 = Circle.exp 0 := l.source.trans Circle.exp_zero.symm
  let θ := Circle.isCoveringMap_exp.liftPath l 0 h₀
  have hθ₀ : θ 0 = 0 := Circle.isCoveringMap_exp.liftPath_zero l 0 h₀
  have hθ (t : I) : Circle.exp (θ t) = l t :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts l 0 h₀) t
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp ((hθ 1).trans l.target)
  exact ⟨θ, n, hθ₀, by simpa only [zsmul_eq_mul] using hn, hθ⟩

private theorem reverse_reflected_class (z : C(Circle, Circle)) (b : Circle) :
    loopClass (normalizedLoop z b) =
      loopClass (normalizedLoop ⟨fun x => (z (reflection x))⁻¹,
        (z.continuous.comp continuous_reflection).inv⟩ b) := by
  let rev : C(Circle, Circle) := ⟨fun x => (z (reflection x))⁻¹,
    (z.continuous.comp continuous_reflection).inv⟩
  let b' := reflection b
  have hbase : loopClass (normalizedLoop z b) = loopClass (normalizedLoop z b') :=
    homotopic_loop_class (normalized_homotopy (ContinuousMap.Homotopy.refl z)
      (PathConnectedSpace.somePath b b'))
  obtain ⟨θ, n, hzero, hend, hθ⟩ := circle_lift (normalizedLoop z b')
  let θ' : C(I, ℝ) := ⟨fun t => θ 1 - θ (unitInterval.symm t),
    continuous_const.sub (θ.continuous.comp unitInterval.continuous_symm)⟩
  have hz' : θ' 0 = 0 := by change θ 1 - θ (unitInterval.symm 0) = 0; simp
  have he' : θ' 1 = n • (2 * Real.pi) := by
    change θ 1 - θ (unitInterval.symm 1) = _
    rw [unitInterval.symm_one, hzero, sub_zero, hend]
  have hrev (t : I) : normalizedLoop rev b t =
      (normalizedLoop z b' (unitInterval.symm t))⁻¹ := by
    change (z (reflection (turn b t)))⁻¹ * ((z (reflection b))⁻¹)⁻¹ =
      (z (turn (reflection b) (unitInterval.symm t)) * (z (reflection b))⁻¹)⁻¹
    rw [reflection_turn, mul_inv_rev, inv_inv, mul_comm]
  have hp : KnotHolonomy.Topology.CircleAngleWinding.angleLoop n θ hzero hend =
      normalizedLoop z b' :=
    Path.ext (funext hθ)
  have hp' : KnotHolonomy.Topology.CircleAngleWinding.angleLoop n θ' hz' he' =
      normalizedLoop rev b := by
    apply Path.ext
    funext t
    change Circle.exp (θ 1 - θ (unitInterval.symm t)) = _
    rw [Circle.exp_sub, hθ, hθ, (normalizedLoop z b').target, one_div, hrev]
  change loopClass (normalizedLoop z b) = loopClass (normalizedLoop rev b)
  refine hbase.trans ?_
  rw [← hp, ← hp']
  change KnotHolonomy.Topology.CircleAngleWinding.angleClass n θ hzero hend =
    KnotHolonomy.Topology.CircleAngleWinding.angleClass n θ' hz' he'
  rw [KnotHolonomy.Topology.CircleAngleWinding.angleClass_eq_positive_zpow,
    KnotHolonomy.Topology.CircleAngleWinding.angleClass_eq_positive_zpow]

run_cmd recordBoundary "ACTUAL_COVERING_LIFT_REVERSED_REFLECTION"

theorem the_original_axis_clutch_winding_is_invariant_under_its_two_disk_frame_changes :
let D := ↥(Metric.closedBall (0 : ℂ) 1);
let j := fun x : Circle => (⟨(x : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩ : D);
let b : Circle := -1;
let reflect := fun x : Circle => -x⁻¹;
let trace := fun (f : Circle → Circle) (t : unitInterval) =>
  f (b * Circle.exp ((2 * Real.pi) * (t : ℝ))) * (f b)⁻¹;
∀ (z zNew : ContinuousMap Circle Circle) (inChange outChange : ContinuousMap D Circle),
  (∀ x : Circle, zNew x = (outChange (j (reflect x)))⁻¹ * z x * inChange (j x)) →
  let zRev := fun x : Circle => (z (reflect x))⁻¹;
  ∃ (l lNew lRev : Path (1 : Circle) 1),
    (∀ t : unitInterval, l t = trace z t ∧ lNew t = trace zNew t ∧ lRev t = trace zRev t) ∧
    FundamentalGroup.fromPath ⟦l⟧ = FundamentalGroup.fromPath ⟦lNew⟧ ∧
    FundamentalGroup.fromPath ⟦l⟧ = FundamentalGroup.fromPath ⟦lRev⟧
:= by
  intro D j b reflect trace z zNew inChange outChange hChange zRev
  let rev : C(Circle, Circle) := ⟨zRev, (z.continuous.comp continuous_reflection).inv⟩
  refine ⟨normalizedLoop z b, normalizedLoop zNew b, normalizedLoop rev b, fun _ => ⟨rfl, rfl, rfl⟩,
    disk_frame_change z zNew inChange outChange b hChange, reverse_reflected_class z b⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalClutchFrameChangesPreserveItsIntegralDegreeAndWinding
