import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalAngularQuotientHasItsUniformTangentDistortion
import KnotHolonomy.ProofExecution20261113.OriginalKillingReferenceDifferenceHasVanishingRelativeCoefficients

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialConnectionSuppliesItsRelativeCurvatureBounds

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B895:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B837_B852_B853"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → E4 → K
private abbrev b (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def base (x : E4) : E2 := !₂[x 0, x 1]
private def emb (y : E2) : E4 := !₂[y 0, y 1, 0, 0]
private def retract (x : E4) : E4 := emb (base x)
private def radial (x : E4) : E4 := !₂[0, 0, x 2, x 3]
private def angular (ν : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
private def angularMap (ν : ℕ) (x : E4) : E4 :=
  !₂[x 0, x 1, (angular ν (z4 x)).re, (angular ν (z4 x)).im]

private theorem complex_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem norm_coordinates (v : E4) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + ‖z4 v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, complex_sq]
  simp [z4, Complex.mul_re, Complex.mul_im]
  ring

private theorem smoothAtOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) : ContDiffAt ℝ ∞ f x :=
  (hf x hx).contDiffAt (ho.mem_nhds hx)

private theorem diffAtOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) : DifferentiableAt ℝ f x :=
  (smoothAtOn ho hf hx).differentiableAt (by simp)

private def matrixMul : K →L[ℝ] K →L[ℝ] K :=
  (LinearMap.mk₂ ℝ (fun A B : K => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private theorem smoothMatrixProduct {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} {f g : X → K} (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) O := by
  have hb : IsBoundedBilinearMap ℝ (fun x : K × K => x.1 * x.2) :=
    matrixMul.isBoundedBilinearMap
  exact hb.contDiff.comp_contDiffOn (hf.prodMk hg)

private theorem smoothDirectional {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    (v : X) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y v) O :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

private theorem affine_derivative (x v : E4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

private theorem eq_plane {x y : E4}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (hz : z4 x = z4 y) : x = y := by
  have h2 : x 2 = y 2 := by simpa [z4] using congrArg Complex.re hz
  have h3 : x 3 = y 3 := by simpa [z4] using congrArg Complex.im hz
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3



private theorem z4_continuous : Continuous z4 := by
  have h2 : Continuous (fun x : E4 => x 2) := (PiLp.proj (𝕜 := ℝ) 2 _ 2).continuous
  have h3 : Continuous (fun x : E4 => x 3) := (PiLp.proj (𝕜 := ℝ) 2 _ 3).continuous
  exact (Complex.continuous_ofReal.comp h2).add ((Complex.continuous_ofReal.comp h3).mul continuous_const)

private theorem z4_sub_emb (x : E4) (y : E2) : z4 (x - emb y) = z4 x := by
  simp [z4, emb, PiLp.sub_apply]

private theorem z4_retract (x : E4) : z4 (retract x) = 0 := by
  simp [z4, retract, emb]

private theorem retract_smooth : ContDiff ℝ ∞ retract := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : E4 => x 0)
    exact contDiff_piLp_apply 2
  · change ContDiff ℝ ∞ (fun x : E4 => x 1)
    exact contDiff_piLp_apply 2
  · exact contDiff_const
  · exact contDiff_const

private theorem retract_dist_le (x : E4) (y : E2) : dist (retract x) (emb y) ≤ dist x (emb y) := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_coordinates (retract x - emb y), norm_coordinates (x - emb y), z4_sub_emb, z4_sub_emb, z4_retract]
  have h0 : (retract x - emb y) 0 = (x - emb y) 0 := rfl
  have h1 : (retract x - emb y) 1 = (x - emb y) 1 := rfl
  rw [h0, h1, norm_zero]
  nlinarith [sq_nonneg ‖z4 x‖]

private theorem dist_retract (x : E4) : ‖x - retract x‖ = ‖z4 x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖x - emb (base x)‖ ^ 2 = _
  rw [norm_coordinates, z4_sub_emb]
  simp [emb, base, PiLp.sub_apply]

private theorem radius_le_dist (x : E4) (y : E2) : ‖z4 x‖ ≤ dist x (emb y) := by
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_coordinates, z4_sub_emb]
  linarith [sq_nonneg ((x - emb y) 0), sq_nonneg ((x - emb y) 1)]

private theorem ambient_quotient_data (ν ell : ℕ) (hpos : 0 < 2 * ell) (hlt : 2 * ell < ν) :
    Surjective (angularMap ν) ∧ ∀ x : E4, ‖angularMap ν x‖ = ‖x‖ := by
  obtain ⟨Q4, _, _, _, _, hSurj, _, _, hQ4, _⟩ :=
    OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts.the_original_sphere_angular_quotient_commutes_with_its_two_native_charts
      ν ell hpos hlt
  have he : (Q4 : E4 → E4) = angularMap ν := by
    funext x
    have hz : z4 (angularMap ν x) = angular ν (z4 x) := Complex.re_add_im _
    obtain ⟨h0, h1, hQz, _⟩ := hQ4 x
    exact eq_plane h0 h1 (hQz.trans hz.symm)
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact hSurj
  · intro x
    rw [← he]
    exact (hQ4 x).2.2.2

private theorem angular_radius {ν : ℕ} {x : E4} (h : ‖angularMap ν x‖ = ‖x‖) :
    ‖z4 (angularMap ν x)‖ = ‖z4 x‖ := by
  have hs := congrArg (fun t : ℝ => t ^ 2) h
  rw [norm_coordinates (angularMap ν x), norm_coordinates x] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (add_left_cancel hs)

private theorem angular_dist {ν : ℕ} {x : E4} (h : ‖z4 (angularMap ν x)‖ = ‖z4 x‖) (y : E2) :
    dist (angularMap ν x) (emb y) = dist x (emb y) := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_coordinates (angularMap ν x - emb y), norm_coordinates (x - emb y), z4_sub_emb, z4_sub_emb, h]
  rfl

private theorem angular_tangent (ν : ℕ) (hν : 0 < ν) (x : E4) (hx : z4 x ≠ 0) :
    let D := fderiv ℝ (angularMap ν) x
    (∀ v : E4, (D v) 0 = v 0 ∧ (D v) 1 = v 1) ∧
    ∃ L : E4 →L[ℝ] E4, D.comp L = ContinuousLinearMap.id ℝ E4 ∧ ‖L‖ ≤ 1 := by
  obtain ⟨hCols, _, _, _, L, _, hL, hn, _⟩ :=
    OriginalAngularQuotientHasItsUniformTangentDistortion.the_original_angular_quotient_has_its_uniform_tangent_distortion
      ν hν x hx
  exact ⟨fun v => ⟨(hCols v).1, (hCols v).2.1⟩, L, hL, hn⟩

run_cmd recordBoundary "ACTUAL_QUOTIENT_AND_AXIS_RETRACTION_GEOMETRY"

private theorem sum_basis_smul (a : Fin 4 → K) (i : Fin 4) (t : ℝ) :
    (∑ j : Fin 4, (t • b i) j • a j) = t • a i := by
  rw [Finset.sum_eq_single i]
  · have hdiag : (b i) i = (1 : ℝ) := by simp
    rw [PiLp.smul_apply, hdiag, smul_eq_mul, mul_one]
  · intro j _ hj
    have hz : (b i) j = 0 := by simp [hj]
    rw [PiLp.smul_apply, hz, smul_zero, zero_smul]
  · simp

private theorem radial_axis_ray (i : Fin 4) (hi : i = 2 ∨ i = 3) (y : E2) (t : ℝ) :
    radial (emb y + t • b i) = t • b i := by
  rcases hi with rfl | rfl <;>
    apply PiLp.ext <;>
    intro j <;> fin_cases j <;>
    simp [radial, emb, b, PiLp.add_apply, PiLp.smul_apply]

private theorem normal_coeff_zero {W : Set E4} (hW : IsOpen W) (A : OneForm)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) W)
    (hRad : ∀ x ∈ W, (∑ i : Fin 4, (radial x) i • A i x) = 0)
    (y : E2) (hy : emb y ∈ W) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    A i (emb y) = 0 := by
  let path := fun t : ℝ => emb y + t • b i
  have hp0 : path 0 = emb y := by simp [path]
  have hp : ContinuousAt path 0 := (affine_derivative (emb y) (b i) 0).continuousAt
  have ht : Tendsto path (𝓝 (0 : ℝ)) (𝓝 (emb y)) := hp0 ▸ hp.tendsto
  have hw₀ : ∀ᶠ t in 𝓝 (0 : ℝ), path t ∈ W := ht (hW.mem_nhds hy)
  have hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ W := hw₀.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have he : (fun t => A i (path t)) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (0 : K)) := by
    filter_upwards [hw, hpos] with t htW htt
    have hsum := hRad (path t) htW
    change (∑ j : Fin 4, (radial (emb y + t • b i)) j • A j (path t)) = 0 at hsum
    rw [radial_axis_ray i hi, sum_basis_smul] at hsum
    exact (smul_eq_zero.mp hsum).resolve_left (ne_of_gt htt)
  have hcont : ContinuousAt (A i) (emb y) := (smoothAtOn hW (hA i) hy).continuousAt
  have hf : ContinuousAt (fun t => A i (path t)) 0 := hcont.comp_of_eq hp hp0
  have hlim : Tendsto (fun t => A i (path t)) (𝓝[>] (0 : ℝ)) (𝓝 (A i (emb y))) := by
    rw [← hp0]
    exact hf.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds he

private theorem matrix_is_diagonal (M : K) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) :
    ∃ v : Fin 2 → ℂ, M = Matrix.diagonal v := by
  refine ⟨fun i => M i i, Matrix.ext ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact h01
  · exact h10
  · rfl

private def curvature (A : OneForm) (i j : Fin 4) (x : E4) : K :=
  fderiv ℝ (A j) x (b i) - fderiv ℝ (A i) x (b j) + (A i x * A j x - A j x * A i x)

private theorem curvature_smooth {W : Set E4} (hW : IsOpen W) {A : OneForm}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) W) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (curvature A i j) W :=
  ((smoothDirectional hW (hA j) (b i)).sub (smoothDirectional hW (hA i) (b j))).add
    ((smoothMatrixProduct (hA i) (hA j)).sub (smoothMatrixProduct (hA j) (hA i)))

private theorem finite_bound {I : Type} [Fintype I] {D : Set E4} (hD : IsCompact D)
    (f : I → E4 → ℝ) (hf : ∀ i, ContinuousOn (f i) D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, x ∈ D → f i x ≤ M := by
  classical
  have hbound (i : I) : ∃ m : ℝ, ∀ x ∈ D, f i x ≤ m := by
    obtain ⟨m, hm⟩ := hD.bddAbove_image (hf i)
    exact ⟨m, fun x hx => hm ⟨x, hx, rfl⟩⟩
  choose M hM using hbound
  let M' := ∑ i, max 0 (M i)
  refine ⟨M', Finset.sum_nonneg (fun i _ => le_max_left 0 (M i)), ?_⟩
  intro i x hx
  exact (hM i x hx).trans ((le_max_right 0 (M i)).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (M j)) (Finset.mem_univ i)))

private theorem compact_mean_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D W : Set E4} (hD : IsCompact D) (hConv : Convex ℝ D) (hW : IsOpen W)
    (hDW : D ⊆ W) (f : Fin 4 → E4 → Y) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i x y, x ∈ D → y ∈ D → ‖f i y - f i x‖ ≤ M * ‖y - x‖ := by
  obtain ⟨M, hM, hMBound⟩ := finite_bound hD (fun (i : Fin 4) (x : E4) => ‖fderiv ℝ (f i) x‖)
    (fun i => ((hf i).continuousOn_fderiv_of_isOpen hW (by simp)).norm.mono hDW)
  refine ⟨M, hM, ?_⟩
  intro i x y hx hy
  exact hConv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => diffAtOn hW (hf i) (hDW hz)) (hMBound i) hx hy

run_cmd recordBoundary "SAME_RADIAL_COEFFICIENTS_AND_COMPACT_CAPACITY"


theorem the_original_radial_connection_supplies_its_relative_curvature_bounds :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let r := fun x : E4 => ‖z4 x‖;
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
let Q := fun (ν : ℕ) (x : E4) =>
  let z := (‖z4 x‖ : ℂ) * unit (z4 x) ^ ν;
  (!₂[x 0,x 1,z.re,z.im] : E4);
let pull := fun (q : E4 → E4) (A : OneForm) (i : Fin 4) (x : E4) =>
  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • A j (q x);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let comm := fun (X Y : K) => X * Y - Y * X;
let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  d i (A j) x - d j (A i) x + comm (A i x) (A j x);
let E2 := EuclideanSpace ℝ (Fin 2);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let radial := fun x : E4 => (!₂[0,0,x 2,x 3] : E4);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let q := Q ν;
  ∀ (y₀ : E2) (ρ R : ℝ), 0 < ρ → ρ < R → ρ ≤ 1 →
    let W := Metric.ball (emb y₀) R;
    let U := Metric.ball (emb y₀) ρ ∩ {x : E4 | z4 x ≠ 0};
    let V := q '' U;
    ∀ Aup : OneForm,
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (Aup i) W) →
      (∀ x ∈ W, (∑ i : Fin 4, (radial x) i • Aup i x) = 0) →
      (∀ y : E2, emb y ∈ W → ∀ i : Fin 4, i = 0 ∨ i = 1 →
        Aup i (emb y) 0 1 = 0 ∧ Aup i (emb y) 1 0 = 0) →
      let B : OneForm := fun i x => Aup i (emb (base x));
      IsOpen U ∧ IsOpen V ∧ V = U ∧ (∀ x ∈ U, z4 x ≠ 0 ∧ r x ≤ 1) ∧
      (∀ x ∈ U, ∃ L : E4 →L[ℝ] E4,
        (fderiv ℝ q x).comp L = ContinuousLinearMap.id ℝ E4 ∧ ‖L‖ ≤ 1) ∧
      (∀ y : E2, emb y ∈ W → Aup 2 (emb y) = 0 ∧ Aup 3 (emb y) = 0) ∧
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (B i) W) ∧
      (∀ y ∈ W, ∀ i : Fin 4, ∃ v : Fin 2 → ℂ, B i y = Matrix.diagonal v) ∧
      (∀ x ∈ U, ∀ i : Fin 4, pull q B i x = B i x) ∧
      ∃ C ≥ (0 : ℝ), ∀ x ∈ U,
        (∀ i : Fin 4, ‖Aup i x - pull q B i x‖ ≤ C * r x) ∧
        (∀ i j : Fin 4, ‖F Aup i j x‖ ≤ C ∧ ‖F B i j (q x)‖ ≤ C)
:= by
  intro E4₀ K₀ OneForm₀ b₀ z4₀ r unit Q pull d comm F E2₀ base₀ emb₀ radial₀ ν ell hPos hLt q
    y₀ ρ R hρ hρR hρ1 W U V Aup hA hRad hAxisDiag B
  have hν : 0 < ν := hPos.trans hLt
  have hWOpen : IsOpen W := Metric.isOpen_ball
  have hUOpen : IsOpen U := Metric.isOpen_ball.inter (isOpen_ne_fun z4_continuous continuous_const)
  have hUcrit (x : E4) : x ∈ U ↔ dist x (emb y₀) < ρ ∧ z4 x ≠ 0 := Iff.rfl
  have hWcrit (x : E4) : x ∈ W ↔ dist x (emb y₀) < R := Iff.rfl
  have hRetrW (x : E4) (hx : x ∈ W) : retract x ∈ W :=
    (hWcrit _).mpr ((retract_dist_le x y₀).trans_lt ((hWcrit _).mp hx))
  obtain ⟨hSurj, hNorm⟩ := ambient_quotient_data ν ell hPos hLt
  have hRadq (x : E4) : ‖z4 (q x)‖ = ‖z4 x‖ := angular_radius (hNorm x)
  have hUinvar (x : E4) : q x ∈ U ↔ x ∈ U := by
    have hne : z4 (q x) ≠ 0 ↔ z4 x ≠ 0 := by
      rw [← norm_ne_zero_iff, hRadq x, norm_ne_zero_iff]
    have hd : dist (q x) (emb y₀) = dist x (emb y₀) := angular_dist (hRadq x) y₀
    rw [hUcrit, hUcrit, hd, hne]
  have hV : V = U := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact (hUinvar y).2 hy
    · intro y hy
      obtain ⟨x, e⟩ := hSurj y
      have e' : q x = y := e
      refine ⟨x, (hUinvar x).1 ?_, e'⟩
      rw [e']
      exact hy
  have hUBound (x : E4) (hx : x ∈ U) : z4 x ≠ 0 ∧ r x ≤ 1 := by
    refine ⟨((hUcrit x).mp hx).2, ?_⟩
    exact ((radius_le_dist x y₀).trans ((hUcrit x).mp hx).1.le).trans hρ1
  have hQt (x : E4) (hx : x ∈ U) :
      let D := fderiv ℝ q x
      (∀ v : E4, (D v) 0 = v 0 ∧ (D v) 1 = v 1) ∧
        ∃ L : E4 →L[ℝ] E4, D.comp L = ContinuousLinearMap.id ℝ E4 ∧ ‖L‖ ≤ 1 :=
    angular_tangent ν hν x (hUBound x hx).1
  have hAxisZero (y : E2) (hy : emb y ∈ W) :
      Aup 2 (emb y) = 0 ∧ Aup 3 (emb y) = 0 :=
    ⟨normal_coeff_zero hWOpen Aup hA hRad y hy 2 (Or.inl rfl),
      normal_coeff_zero hWOpen Aup hA hRad y hy 3 (Or.inr rfl)⟩
  have hBSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (B i) W := by
    have hM : MapsTo retract W W := fun x hx => hRetrW x hx
    exact (hA i).comp retract_smooth.contDiffOn hM
  have hBDiag (x : E4) (hx : x ∈ W) (i : Fin 4) :
      ∃ v : Fin 2 → ℂ, B i x = Matrix.diagonal v := by
    have hE : emb (base x) ∈ W := hRetrW x hx
    fin_cases i
    · have h := hAxisDiag (base x) hE 0 (Or.inl rfl)
      exact matrix_is_diagonal _ h.1 h.2
    · have h := hAxisDiag (base x) hE 1 (Or.inr rfl)
      exact matrix_is_diagonal _ h.1 h.2
    · refine ⟨fun _ => 0, ?_⟩
      change Aup 2 (emb (base x)) = Matrix.diagonal (fun _ => 0)
      rw [(hAxisZero (base x) hE).1, Matrix.diagonal_zero]
    · refine ⟨fun _ => 0, ?_⟩
      change Aup 3 (emb (base x)) = Matrix.diagonal (fun _ => 0)
      rw [(hAxisZero (base x) hE).2, Matrix.diagonal_zero]
  have hUW (x : E4) (hx : x ∈ U) : x ∈ W :=
    (hWcrit _).2 (((hUcrit _).1 hx).1.trans hρR)
  have hPull (x : E4) (hx : x ∈ U) (i : Fin 4) : pull q B i x = B i x := by
    have hBq (j : Fin 4) : B j (q x) = B j x := rfl
    have hCols := (hQt x hx).1 (b i)
    have hZero : B 2 x = 0 ∧ B 3 x = 0 := hAxisZero (base x) (hRetrW x (hUW x hx))
    have hTerm (j : Fin 4) : (fderiv ℝ q x (b i)) j • B j (q x) = (b i) j • B j x := by
      rw [hBq j]
      fin_cases j
      · exact congrArg (fun v : ℝ => v • B 0 x) hCols.1
      · exact congrArg (fun v : ℝ => v • B 1 x) hCols.2
      · change (fderiv ℝ q x (b i)) 2 • B 2 x = (b i) 2 • B 2 x
        rw [hZero.1, smul_zero, smul_zero]
      · change (fderiv ℝ q x (b i)) 3 • B 3 x = (b i) 3 • B 3 x
        rw [hZero.2, smul_zero, smul_zero]
    calc
      pull q B i x = ∑ j : Fin 4, (b i) j • B j x := Finset.sum_congr rfl (fun j _ => hTerm j)
      _ = B i x := by simpa only [one_smul] using sum_basis_smul (fun j => B j x) i 1
  refine ⟨hUOpen, hV ▸ hUOpen, hV, hUBound, fun x hx => (hQt x hx).2,
    hAxisZero, hBSmooth, hBDiag, hPull, ?_⟩
  let disk := Metric.closedBall (emb y₀) ρ
  have hDisk : IsCompact disk := isCompact_closedBall _ _
  have hDiskW : disk ⊆ W := fun _ hx => (hWcrit _).2 (lt_of_le_of_lt hx hρR)
  have hUdisk (x : E4) (hx : x ∈ U) : x ∈ disk := ((hUcrit _).mp hx).1.le
  have hRetDisk (x : E4) (hx : x ∈ disk) : retract x ∈ disk :=
    (retract_dist_le x y₀).trans hx
  obtain ⟨M, hM, hMBound⟩ := compact_mean_bound (Y := K)
    hDisk (convex_closedBall _ _) hWOpen hDiskW Aup hA
  obtain ⟨MA, _, hMA⟩ := finite_bound hDisk (fun (ij : Fin 4 × Fin 4) x => ‖curvature Aup ij.1 ij.2 x‖)
    (fun ij => ((curvature_smooth hWOpen hA ij.1 ij.2).continuousOn.norm).mono hDiskW)
  obtain ⟨MB, _, hMB⟩ := finite_bound hDisk (fun (ij : Fin 4 × Fin 4) x => ‖curvature B ij.1 ij.2 x‖)
    (fun ij => ((curvature_smooth hWOpen hBSmooth ij.1 ij.2).continuousOn.norm).mono hDiskW)
  let C := max M (max MA MB)
  have hMC : M ≤ C := le_max_left _ _
  have hMAC : MA ≤ C := (le_max_left MA MB).trans (le_max_right M _)
  have hMBC : MB ≤ C := (le_max_right MA MB).trans (le_max_right M _)
  refine ⟨C, hM.trans hMC, ?_⟩
  intro x hx
  have hxD := hUdisk x hx
  have hqxD := hUdisk (q x) ((hUinvar x).2 hx)
  constructor
  · intro i
    rw [hPull x hx i]
    have hm := hMBound i (retract x) x (hRetDisk x hxD) hxD
    rw [dist_retract] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hMC (norm_nonneg (z4 x)))
  · intro i j
    exact ⟨(hMA (i, j) x hxD).trans hMAC, (hMB (i, j) (q x) hqxD).trans hMBC⟩

run_cmd recordBoundary "EXACT_ORIGINAL_RELATIVE_CURVATURE_BOUNDS"
end KnotHolonomy.ProofExecution20261113.OriginalRadialConnectionSuppliesItsRelativeCurvatureBounds

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B895:SOURCE_EOF:NOT_PASS"
  out.flush
