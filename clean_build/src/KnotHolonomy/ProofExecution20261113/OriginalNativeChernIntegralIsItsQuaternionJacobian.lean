import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionHasItsPhysicalClutchChernFormula
import KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates

noncomputable section
open Set Manifold Bundle MeasureTheory KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise Interval ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeChernIntegralIsItsQuaternionJacobian

universe u

open Filter
open scoped _root_.Topology

private abbrev X := S4StereographicMetric.E4
private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private abbrev M₄ := Matrix (Fin 4) (Fin 4) ℝ
private abbrev sphere := Metric.sphere (0 : X) 1
private abbrev annulus := {x : X | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}
private abbrev b := S4StereographicMetric.basis

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B824:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b8e0719394ea_B824_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev readQ (g : M₂) : X :=
  !₂[(g 0 0).re, (g 0 0).im, (g 0 1).re, (g 0 1).im]

private abbrev orient (y v w z : X) : ℝ :=
  (Matrix.of (fun i j : Fin 4 => (![y,v,w,z] j) i) : M₄).det

private abbrev derivCols (v : Fin 4 → X) : M₄ := Matrix.of fun i j => v j i

private abbrev corrected (v : Fin 4 → X) (x y : X) : M₄ :=
  Matrix.of fun i j => v j i + y i * x j

private theorem tangent_det_zero (v : Fin 4 → X) (y : X) (hy : ‖y‖ = 1)
    (horth : ∀ j : Fin 4, ∑ i : Fin 4, y i * v j i = 0) :
    (derivCols v).det = 0 := by
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hIndependent
  have hz : (∑ i : Fin 4, y i • derivCols v i) = 0 := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, derivCols, Matrix.of_apply] using horth j
  have hzero : y = 0 := by
    apply WithLp.ofLp_injective 2
    exact funext (Fintype.linearIndependent_iff.mp hIndependent (fun i => y i) hz)
  rw [hzero, norm_zero] at hy
  norm_num at hy

/-- In the exterior expansion of the rank-one update, a subset with two updated
columns has two proportional columns and hence contributes zero. -/
private theorem two_selected_columns_vanish (v : Fin 4 → X) (x y : X) (s : Finset (Fin 4))
    (hs : 1 < s.card) :
    (Matrix.detRowAlternating
      (s.piecewise (fun j i => y i * x j) (derivCols v)ᵀ) : ℝ) = 0 := by
  let c := fun j : Fin 4 => if j ∈ s then x j else 1
  let R := s.piecewise (fun _ i => y i) (derivCols v)ᵀ
  have hScale : s.piecewise (fun j i => y i * x j) (derivCols v)ᵀ = fun j => c j • R j := by
    funext j i
    by_cases hj : j ∈ s <;> simp [c, R, Finset.piecewise, hj, mul_comm]
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
  have hzero : (Matrix.detRowAlternating R : ℝ) = 0 := by
    apply Matrix.detRowAlternating.map_eq_zero_of_eq R _ hij
    simp [R, Finset.piecewise, hi, hj]
  rw [hScale, Matrix.detRowAlternating.map_smul_univ, hzero, smul_zero]

private theorem expand_rank_one_columns (v : Fin 4 → X) (x y : X)
    (hz : (derivCols v).det = 0) :
    (corrected v x y).det = ∑ j : Fin 4, x j * ((derivCols v).updateCol j y.ofLp).det := by
  classical
  let B := derivCols v
  let P : Finset (Fin 4) → ℝ := fun s =>
    Matrix.detRowAlternating (s.piecewise (fun j i => y i * x j) Bᵀ)
  have hmat : (corrected v x y)ᵀ = (Matrix.of fun j i => y i * x j) + Bᵀ := by
    ext j i
    change v j i + y i * x j = y i * x j + v j i
    exact add_comm _ _
  have hexpand : (corrected v x y).det = ∑ s : Finset (Fin 4), P s := by
    rw [← Matrix.det_transpose, hmat]
    exact Matrix.detRowAlternating.map_add_univ _ _
  have hsingle (j : Fin 4) :
      P {j} = x j * (B.updateCol j y.ofLp).det := by
    have hReplace : ({j} : Finset (Fin 4)).piecewise (fun k i => y i * x k) Bᵀ =
        (B.updateCol j (x j • y.ofLp))ᵀ := by
      ext k i
      change ({j} : Finset (Fin 4)).piecewise (fun k i => y i * x k) Bᵀ k i =
        B.updateCol j (x j • y.ofLp) i k
      by_cases hk : k = j
      · subst k
        simp [Finset.piecewise, Matrix.updateCol_self, mul_comm]
      · simp [Finset.piecewise, hk, Matrix.updateCol_ne]
    change (Matrix.detRowAlternating _ : ℝ) = _
    rw [hReplace]
    change (B.updateCol j (x j • y.ofLp))ᵀ.det = _
    rw [Matrix.det_transpose, Matrix.det_updateCol_smul]
  rw [hexpand]
  let singles := (Finset.univ : Finset (Fin 4)).image (fun j => ({j} : Finset (Fin 4)))
  calc
    (∑ s : Finset (Fin 4), P s) = ∑ s ∈ singles, P s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have hcard : s.card ≠ 1 := by
        intro hc
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
        exact hs (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.symm⟩)
      by_cases hzero : s.card = 0
      · have emp := Finset.card_eq_zero.mp hzero
        subst s
        change (Matrix.detRowAlternating Bᵀ : ℝ) = 0
        exact (Matrix.det_transpose B).trans hz
      · exact two_selected_columns_vanish v x y s (by omega)
    _ = _ := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl (fun j _ => hsingle j)
      · intro i _ j _ h
        exact Finset.singleton_injective h

private theorem move_normal_to_first (v : Fin 4 → X) (y : X) (j : Fin 4) :
    ((derivCols v).updateCol j y.ofLp).det = (-1 : ℝ) ^ (j : ℕ) *
      orient y (v (j.succAbove 0)) (v (j.succAbove 1)) (v (j.succAbove 2)) := by
  let C : M₄ := Matrix.of fun i k =>
    (![y, v (j.succAbove 0), v (j.succAbove 1), v (j.succAbove 2)] k) i
  have hminor (i : Fin 4) :
      ((derivCols v).updateCol j y.ofLp).submatrix i.succAbove j.succAbove =
        C.submatrix i.succAbove Fin.succ := by
    ext k l
    change (derivCols v).updateCol j y.ofLp (i.succAbove k) (j.succAbove l) =
      C (i.succAbove k) l.succ
    rw [Matrix.updateCol_ne (j.succAbove_ne l)]
    fin_cases l <;> rfl
  change ((derivCols v).updateCol j y.ofLp).det = _ * C.det
  rw [Matrix.det_succ_column _ j, Matrix.det_succ_column_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hminor, Matrix.updateCol_self, pow_add]
  change (-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ) * y i * _ =
    (-1) ^ (j : ℕ) * ((-1) ^ (i : ℕ) * y i * _)
  ring

private theorem rank_one_oriented_flux (v : Fin 4 → X) (x y : X) (hy : ‖y‖ = 1)
    (horth : ∀ j : Fin 4, ∑ i : Fin 4, y i * v j i = 0) :
    (corrected v x y).det =
      x 0 * orient y (v 1) (v 2) (v 3) - x 1 * orient y (v 0) (v 2) (v 3) +
      x 2 * orient y (v 0) (v 1) (v 3) - x 3 * orient y (v 0) (v 1) (v 2) := by
  have h₀ : (0 : Fin 4).succAbove = ![1,2,3] := by
    funext j
    fin_cases j <;> decide
  have h₁ : (1 : Fin 4).succAbove = ![0,2,3] := by
    funext j
    fin_cases j <;> decide
  have h₂ : (2 : Fin 4).succAbove = ![0,1,3] := by
    funext j
    fin_cases j <;> decide
  have h₃ : (3 : Fin 4).succAbove = ![0,1,2] := by
    funext j
    fin_cases j <;> decide
  rw [expand_rank_one_columns v x y (tangent_det_zero v y hy horth)]
  simp only [move_normal_to_first, Fin.sum_univ_four, h₀, h₁, h₂, h₃,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

run_cmd recordBoundary "TANGENT_DETERMINANT_AND_SIGNED_RANK_ONE_COLUMNS"

private theorem annulus_open : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem sphere_in_annulus : sphere ⊆ annulus := by
  intro x hx
  change (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2
  rw [mem_sphere_zero_iff_norm.mp hx]
  norm_num

private theorem diff_here {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} (hg : ContDiffOn ℝ ∞ g annulus) {x : X} (hx : x ∈ annulus) :
    DifferentiableAt ℝ g x :=
  ((hg x hx).contDiffAt (annulus_open.mem_nhds hx)).differentiableAt (by simp)

private theorem smooth_read (g : X → M₂) (hg : ContDiffOn ℝ ∞ g annulus) :
    ContDiffOn ℝ ∞ (fun x => readQ (g x)) annulus := by
  have hEntry (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x => g x i j) annulus :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hg i) j
  have hRe (i j : Fin 2) := Complex.reCLM.contDiff.comp_contDiffOn (hEntry i j)
  have hIm (i j : Fin 2) := Complex.imCLM.contDiff.comp_contDiffOn (hEntry i j)
  apply (contDiffOn_piLp 2).2
  intro i
  fin_cases i
  · exact hRe 0 0
  · exact hIm 0 0
  · exact hRe 0 1
  · exact hIm 0 1

private theorem norm_square_tangent {F : X → X}
    (hsmooth : ContDiffOn ℝ ∞ F annulus) (hSphere : MapsTo F annulus sphere)
    {x : X} (hx : x ∈ annulus) (v : X) :
    ∑ i : Fin 4, F x i * (fderiv ℝ F x v) i = 0 := by
  have hGerm : (fun z => ‖F z‖ ^ 2) =ᶠ[𝓝 x] (fun _ : X => (1 : ℝ)) := by
    filter_upwards [annulus_open.mem_nhds hx] with z hz
    simp [mem_sphere_zero_iff_norm.mp (hSphere hz)]
  have hD := ((hasStrictFDerivAt_norm_sq (F x)).hasFDerivAt.comp x
    (diff_here hsmooth hx).hasFDerivAt).fderiv
  change fderiv ℝ (fun z => ‖F z‖ ^ 2) x = _ at hD
  rw [hGerm.fderiv_eq] at hD
  have hZero : fderiv ℝ (fun _ : X => (1 : ℝ)) x = 0 := by simp
  rw [hZero] at hD
  have hApply := congrArg (fun L : X →L[ℝ] ℝ => L v) hD
  have hInner : inner ℝ (F x) (fderiv ℝ F x v) = 0 := by
    simp only [zero_apply, ContinuousLinearMap.comp_apply,
      two_smul, add_apply] at hApply
    change 0 = inner ℝ (F x) (fderiv ℝ F x v) + inner ℝ (F x) (fderiv ℝ F x v) at hApply
    linarith
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial, mul_comm]
    using hInner

private theorem smooth_sphere_restriction {F : X → X}
    (hF : ContDiffOn ℝ ∞ F annulus) (hMap : MapsTo F annulus sphere) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (fun u : ↥sphere => ⟨F u, hMap (sphere_in_annulus u.2)⟩ : ↥sphere → ↥sphere) := by
  let _ : Fact (Module.finrank ℝ X = 3 + 1) := ⟨by simp [X, S4StereographicMetric.E4]⟩
  have hAmbient : ContMDiff (𝓡 3) 𝓘(ℝ, X) ∞ (fun u : ↥sphere => F u) := by
    rw [← contMDiffOn_univ]
    exact hF.contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn (fun u _ => sphere_in_annulus u.2)
  exact hAmbient.codRestrict_sphere (fun u => hMap (sphere_in_annulus u.2))

private theorem sphere_total :
    (volume : Measure X).toSphere univ = ENNReal.ofReal (2 * Real.pi ^ 2) := by
  have h4 : Module.finrank ℝ X = 4 := by
    simp [X, S4StereographicMetric.E4]
  have hb : (volume : Measure X) (Metric.ball (0 : X) 1) =
      ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) h4 (0 : X) 1]
    norm_num
  rw [Measure.toSphere_apply_univ, h4, hb]
  calc
    (4 : ENNReal) * ENNReal.ofReal (Real.pi ^ 2 / 2) =
        ENNReal.ofReal (4 * (Real.pi ^ 2 / 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    _ = ENNReal.ofReal (2 * Real.pi ^ 2) := congrArg ENNReal.ofReal (by ring)

run_cmd recordBoundary "ORIGINAL_SPHERE_SMOOTHNESS_AND_HAAR_MASS"

private abbrev cubic (g h : X → M₂) (i j k : Fin 4) (x : X) : ℂ :=
  let θ := fun l : Fin 4 => h x * fderiv ℝ g x (b l)
  Matrix.trace (θ i * θ j * θ k + θ j * θ k * θ i + θ k * θ i * θ j -
    θ i * θ k * θ j - θ k * θ j * θ i - θ j * θ i * θ k)

private abbrev flux (g h : X → M₂) (u : ↥sphere) : ℂ :=
  ((u : X) 0 : ℂ) * cubic g h 1 2 3 u - ((u : X) 1 : ℂ) * cubic g h 0 2 3 u +
    ((u : X) 2 : ℂ) * cubic g h 0 1 3 u - ((u : X) 3 : ℂ) * cubic g h 0 1 2 u

private abbrev jacobian (F : X → X) (x : X) : ℝ :=
  (corrected (fun j => fderiv ℝ F x (b j)) x (F x)).det

private theorem actual_quaternion_flux (g h : X → M₂) (hg : ContDiffOn ℝ ∞ g annulus)
    (hunit : ∀ x ∈ annulus, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      h x = (g x).conjTranspose) :
    let F := fun x => readQ (g x)
    MapsTo F annulus sphere ∧ ContDiffOn ℝ ∞ F annulus ∧
    ∀ u : ↥sphere, flux g h u = (-12 : ℂ) * (jacobian F u : ℂ) := by
  intro F
  obtain ⟨_, _, hRead, hQdiff, hQder, hCube⟩ :=
    OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  let Q : X → M₂ := fun x => (!![
    (x 0 : ℂ) + (x 1 : ℂ) * Complex.I, (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
    -(x 2 : ℂ) + (x 3 : ℂ) * Complex.I, (x 0 : ℂ) - (x 1 : ℂ) * Complex.I] : M₂)
  have hQ (x : X) (hx : x ∈ annulus) : ‖F x‖ = 1 ∧ Q (F x) = g x :=
    hRead (g x) (hunit x hx).1
  have hmap : MapsTo F annulus sphere :=
    fun x hx => mem_sphere_zero_iff_norm.mpr (hQ x hx).1
  have hF : ContDiffOn ℝ ∞ F annulus := smooth_read g hg
  refine ⟨hmap, hF, ?_⟩
  intro u
  let x : X := u
  let v : Fin 4 → X := fun j => fderiv ℝ F x (b j)
  have hx : x ∈ annulus := sphere_in_annulus u.2
  have hQgerm : g =ᶠ[𝓝 x] (fun y => Q (F y)) := by
    filter_upwards [annulus_open.mem_nhds hx] with y hy
    exact (hQ y hy).2.symm
  have hQdiff' : ContDiff ℝ ∞ Q := hQdiff
  have hQD : DifferentiableAt ℝ Q (F x) := (hQdiff'.differentiable (by simp)) (F x)
  have hd := hQD.hasFDerivAt.comp x
    (diff_here hF hx).hasFDerivAt
  have hder (j : Fin 4) : fderiv ℝ g x (b j) = Q (v j) :=
    calc
      _ = fderiv ℝ (Q ∘ F) x (b j) :=
        congrArg (fun L : X →L[ℝ] M₂ => L (b j)) hQgerm.fderiv_eq
      _ = fderiv ℝ Q (F x) (v j) :=
        congrArg (fun L : X →L[ℝ] M₂ => L (b j)) hd.fderiv
      _ = _ := hQder (F x) (v j)
  have hh : h x = (Q (F x)).conjTranspose := (hunit x hx).2.trans
    (congrArg Matrix.conjTranspose (hQ x hx).2.symm)
  have hT (i j k : Fin 4) :
      cubic g h i j k x = (-12 : ℂ) * (orient (F x) (v i) (v j) (v k) : ℂ) := by
    simp only [cubic, hh, hder]
    exact hCube (F x) (v i) (v j) (v k) (hQ x hx).1
  have hj : jacobian F x =
      x 0 * orient (F x) (v 1) (v 2) (v 3) - x 1 * orient (F x) (v 0) (v 2) (v 3) +
      x 2 * orient (F x) (v 0) (v 1) (v 3) - x 3 * orient (F x) (v 0) (v 1) (v 2) :=
    rank_one_oriented_flux v x (F x) (hQ x hx).1 (fun j => norm_square_tangent hF hmap hx (b j))
  change (x 0 : ℂ) * cubic g h 1 2 3 x - (x 1 : ℂ) * cubic g h 0 2 3 x +
      (x 2 : ℂ) * cubic g h 0 1 3 x - (x 3 : ℂ) * cubic g h 0 1 2 x =
    (-12 : ℂ) * (jacobian F x : ℂ)
  rw [hT, hT, hT, hT, hj]
  push_cast
  ring

run_cmd recordBoundary "ACTUAL_B791_CUBIC_EQUALS_SIGNED_JACOBIAN"






run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_native_chern_integral_is_its_quaternion_jacobian :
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
  ∃ f : S → S,
    ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ (∀ u : S, F u = (f u : E4)) ∧
    (∀ u : S, flux u = (-12 : ℂ) * (D u : ℂ)) ∧
    Integrable (fun u : S => D u) σ ∧ σ Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2) ∧
    (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) =
      (1 / (2 * (Real.pi : ℂ)^2)) * ((∫ u : S, D u ∂σ) : ℂ)
:= by
  intro E A hA hC S4 V K wedge form density hw hd E4
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ S σ O U qIn qOut basis Frame Good hDensity
  obtain ⟨sIn, sOut, hIn, hOut, hg, hh, hunit, hFlux, hChern⟩ :=
    OriginalNativeConnectionHasItsPhysicalClutchChernFormula.the_original_native_connection_has_its_physical_clutch_chern_formula
      E A hA hC form density hw hd hDensity
  run_tac do liftM (recordBoundary "ACTUAL_B808_PHYSICAL_FRAMES_AND_CURVATURE_INTEGRAL")
  let g : X → M₂ := fun x => Matrix.of (fun i j : Fin 2 =>
    inner ℂ (sOut i (qIn x)) (sIn j (qIn x)))
  let h : X → M₂ := fun x => Matrix.of (fun i j : Fin 2 =>
    inner ℂ (sIn i (qIn x)) (sOut j (qIn x)))
  let F : X → X := fun x => readQ (g x)
  have hQ := actual_quaternion_flux g h hg hunit
  obtain ⟨hmap, hSmooth, hPoint⟩ := hQ
  have hPoint' (u : ↥sphere) : flux g h u = (-12 : ℂ) * (jacobian F u : ℂ) := hPoint u
  have hFlux' : Integrable (flux g h) σ := hFlux
  have hRe : (fun u : ↥sphere => (flux g h u).re) =
      fun u : ↥sphere => (-12 : ℝ) * jacobian F u := by
    funext u
    rw [hPoint' u]
    simp [Complex.mul_re]
  have hIntScaled : Integrable (fun u : ↥sphere => (-12 : ℝ) * jacobian F u) σ :=
    hRe ▸ hFlux'.re
  have hJac : Integrable (fun u : ↥sphere => jacobian F u) σ :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (-12 : ℝ) ≠ 0)) _).mp hIntScaled
  have hInt : (∫ u : ↥sphere, flux g h u ∂σ) =
      (-12 : ℂ) * ((∫ u : ↥sphere, jacobian F u ∂σ) : ℂ) := by
    simp_rw [hPoint']
    rw [integral_const_mul, integral_complex_ofReal]
  let f : ↥sphere → ↥sphere := fun u => ⟨F u, hmap (sphere_in_annulus u.2)⟩
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := smooth_sphere_restriction hSmooth hmap
  have hChern' : (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) =
      (-1 / (24 * (Real.pi : ℂ)^2)) * (∫ u : ↥sphere, flux g h u ∂σ) := hChern
  refine ⟨sIn, sOut, hIn, hOut, hg, hh, hunit, hFlux, hChern, annulus_open, sphere_in_annulus,
    hmap, hSmooth, f, hf, fun _ => rfl, hPoint, hJac, sphere_total, ?_⟩
  rw [hChern', hInt]
  change (-1 / (24 * (Real.pi : ℂ)^2)) * ((-12 : ℂ) *
      ((∫ u : ↥sphere, jacobian F u ∂σ) : ℂ)) =
    (1 / (2 * (Real.pi : ℂ)^2)) * ((∫ u : ↥sphere, jacobian F u ∂σ) : ℂ)
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring



run_cmd recordBoundary "ORIGINAL_NATIVE_CURVATURE_JACOBIAN_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNativeChernIntegralIsItsQuaternionJacobian
