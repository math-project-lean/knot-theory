import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsEquivariantNativeTubeCharts
import KnotHolonomy.ProofExecution20261113.OriginalTraceFreeTransportPreservesSU2AndConjugation

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalTransportGivesItsEquivariantRadialGauge

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B860:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B855_B859"

private abbrev E4 := S4StereographicMetric.E4
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev G := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev OneForm := Fin 4 → E4 → K
private abbrev time := Set.Icc (0 : ℝ) 1
private abbrev mid := Set.Ioo (0 : ℝ) 1

private def b (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def disk (ε : ℝ) : Set E4 := {x | ‖z4 x‖ < ε}
private def scale (s : ℝ) (x : E4) : E4 := !₂[x 0,x 1,s * x 2,s * x 3]
private def radial (x : E4) : E4 := !₂[0,0,x 2,x 3]
private def readForm (A : OneForm) (x v : E4) : K := ∑ i : Fin 4, v i • A i x
private def coefficient (A : OneForm) (s : ℝ) (x : E4) : K :=
  -readForm A (scale s x) (radial x)
private def gauge (h : E4 → K) (A : OneForm) (i : Fin 4) (x : E4) : K :=
  (h x).conjTranspose * A i x * h x + (h x).conjTranspose * fderiv ℝ h x (b i)

private theorem disk_open (ε : ℝ) : IsOpen (disk ε) := by
  have h2 : Continuous (fun x : E4 => x 2) := (PiLp.proj (𝕜 := ℝ) 2 _ 2).continuous
  have h3 : Continuous (fun x : E4 => x 3) := (PiLp.proj (𝕜 := ℝ) 2 _ 3).continuous
  have hz : Continuous z4 :=
    (Complex.continuous_ofReal.comp h2).add ((Complex.continuous_ofReal.comp h3).mul continuous_const)
  exact isOpen_lt hz.norm continuous_const

private theorem scale_one (x : E4) : scale 1 x = x := by
  ext i
  fin_cases i <;> simp [scale]

private theorem scale_mul (t s : ℝ) (x : E4) : scale t (scale s x) = scale (t * s) x := by
  ext i
  fin_cases i <;> simp [scale, mul_assoc]

private theorem radial_scale (s : ℝ) (x : E4) : radial (scale s x) = s • radial x := by
  ext i
  fin_cases i <;> simp [radial, scale, PiLp.smul_apply]

private theorem scale_affine (s : ℝ) (x : E4) : scale s x = scale 0 x + s • radial x := by
  ext i
  fin_cases i <;> simp [scale, radial, PiLp.add_apply, PiLp.smul_apply]

private theorem z4_scale (s : ℝ) (x : E4) : z4 (scale s x) = (s : ℂ) * z4 x := by
  change (((s * x 2 : ℝ) : ℂ) + ((s * x 3 : ℝ) : ℂ) * Complex.I) = _
  push_cast
  simp only [z4]
  ring

private theorem scale_mem {ε : ℝ} {x : E4} (hx : x ∈ disk ε) {s : ℝ} (hs : s ∈ time) :
    scale s x ∈ disk ε := by
  change ‖z4 x‖ < ε at hx
  change ‖z4 (scale s x)‖ < ε
  rw [z4_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hx

private theorem affine_derivative (x v : E4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

private theorem scale_derivative (x : E4) (t : ℝ) :
    HasDerivAt (fun s => scale s x) (radial x) t := by
  have he : (fun s => scale s x) = fun s => scale 0 x + s • radial x := funext fun s => scale_affine s x
  rw [he]
  exact affine_derivative (scale 0 x) (radial x) t

private theorem scale_continuous (x : E4) : Continuous (fun s => scale s x) :=
  continuous_iff_continuousAt.mpr fun t => (scale_derivative x t).continuousAt

private theorem read_smul (A : OneForm) (x v : E4) (s : ℝ) :
    readForm A x (s • v) = s • readForm A x v := by
  rw [readForm, readForm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (s * v i) • A i x = s • (v i • A i x)
  exact mul_smul s (v i) (A i x)

private theorem read_radial (A : OneForm) (x y : E4) :
    readForm A y (radial x) = x 2 • A 2 y + x 3 • A 3 y := by
  simp [readForm, radial, Fin.sum_univ_succ]

private theorem coefficient_scale (A : OneForm) (t s : ℝ) (x : E4) :
    coefficient A t (scale s x) = s • coefficient A (t * s) x := by
  simp only [coefficient, scale_mul, radial_scale, read_smul, smul_neg]

private theorem coefficient_su (A : OneForm) {x : E4} {s : ℝ} {ε : ℝ}
    (hA : ∀ y ∈ disk ε, ∀ i : Fin 4,
      (A i y).conjTranspose = -(A i y) ∧ Matrix.trace (A i y) = 0)
    (hx : x ∈ disk ε) (hs : s ∈ time) :
    (coefficient A s x).conjTranspose = -coefficient A s x ∧
      Matrix.trace (coefficient A s x) = 0 := by
  have h2 := hA (scale s x) (scale_mem hx hs) 2
  have h3 := hA (scale s x) (scale_mem hx hs) 3
  constructor
  · simp only [coefficient, read_radial, Matrix.conjTranspose_neg, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, star_trivial, h2.1, h3.1, smul_neg, ← neg_add]
  · simp only [coefficient, read_radial, Matrix.trace_neg, Matrix.trace_add, Matrix.trace_smul,
      h2.2, h3.2, smul_zero, add_zero, neg_zero]

private def matrixProduct : K →L[ℝ] K →L[ℝ] K :=
  (LinearMap.mul ℝ K).toContinuousBilinearMap

private def adjointCLM : K →L[ℝ] K :=
  (show K →ₗ[ℝ] K from
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := by intro a M; simp }).toContinuousLinearMap

private theorem matrix_mul_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set V} {f g : V → K} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) D :=
  (show ContDiff ℝ ∞ (fun pair : K × K => pair.1 * pair.2) from
    matrixProduct.isBoundedBilinearMap.contDiff).comp₂_contDiffOn hf hg

private theorem matrix_mul_continuousOn {V : Type} [TopologicalSpace V]
    {D : Set V} {f g : V → K} (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ContinuousOn (fun x => f x * g x) D :=
  matrixProduct.continuous₂.comp_continuousOn (hf.prodMk hg)

private theorem coefficient_continuousOn (A : OneForm) {ε : ℝ} {x : E4}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) (disk ε)) (hx : x ∈ disk ε) :
    ContinuousOn (fun s => coefficient A s x) time := by
  have hs : MapsTo (fun s => scale s x) time (disk ε) := fun _ ht => scale_mem hx ht
  have hA' (i : Fin 4) : ContinuousOn (fun s => A i (scale s x)) time :=
    (hA i).continuousOn.comp (scale_continuous x).continuousOn hs
  simp only [coefficient, read_radial]
  exact (((hA' 2).const_smul (x 2)).add ((hA' 3).const_smul (x 3))).neg

private theorem basis_resolution (v : E4) : ∑ i : Fin 4, v i • b i = v := by
  simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply, b] using
    (PiLp.basisFun 2 ℝ (Fin 4)).sum_repr v

private theorem read_gauge (h : E4 → K) (A : OneForm) (x v : E4) :
    readForm (gauge h A) x v =
      (h x).conjTranspose * readForm A x v * h x +
        (h x).conjTranspose * fderiv ℝ h x v := by
  have hfirst (i : Fin 4) :
      v i • ((h x).conjTranspose * A i x * h x) = (h x).conjTranspose * (v i • A i x) * h x := by
    rw [mul_smul_comm, smul_mul_assoc]
  have hsecond (i : Fin 4) :
      v i • ((h x).conjTranspose * fderiv ℝ h x (b i)) =
        (h x).conjTranspose * fderiv ℝ h x (v i • b i) := by
    rw [map_smul, mul_smul_comm]
  unfold readForm
  simp only [gauge, smul_add, hfirst, hsecond, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, basis_resolution]

private theorem gauge_smooth {ε : ℝ} {h : E4 → K} {A : OneForm}
    (hh : ContDiffOn ℝ ∞ h (disk ε))
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) (disk ε)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (gauge h A i) (disk ε) := by
  have hadj : ContDiffOn ℝ ∞ (fun x => (h x).conjTranspose) (disk ε) :=
    adjointCLM.contDiff.comp_contDiffOn hh
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ h x (b i)) (disk ε) :=
    (hh.fderiv_of_isOpen (disk_open ε) (by simp)).clm_apply contDiffOn_const
  exact (matrix_mul_smooth (matrix_mul_smooth hadj (hA i)) hh).add (matrix_mul_smooth hadj hd)

private theorem z4_zero_coords {x : E4} (hx : z4 x = 0) : x 2 = 0 ∧ x 3 = 0 := by
  exact ⟨by simpa [z4] using congrArg Complex.re hx, by simpa [z4] using congrArg Complex.im hx⟩

private theorem z4_axis_line (x : E4) (s : ℝ) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    z4 (x + s • b i) = z4 x := by
  rcases hi with rfl | rfl <;> simp [z4, b, PiLp.add_apply, PiLp.smul_apply]

private theorem axis_derivative {ε : ℝ} {h : E4 → K}
    (hh : ContDiffOn ℝ ∞ h (disk ε))
    (hone : ∀ x ∈ disk ε, z4 x = 0 → h x = 1)
    (x : E4) (hx : x ∈ disk ε) (hz : z4 x = 0) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    fderiv ℝ h x (b i) = 0 := by
  have he : (fun s : ℝ => h (x + s • b i)) = (fun _ => (1 : K)) := by
    funext s
    have hzs : z4 (x + s • b i) = 0 := (z4_axis_line x s hi).trans hz
    apply hone _ _ hzs
    simpa only [disk, Set.mem_ofPred_eq, z4_axis_line x s hi] using hx
  have hd := (hh.contDiffAt ((disk_open ε).mem_nhds hx)).differentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hline : HasDerivAt (fun s : ℝ => h (x + s • b i)) (fderiv ℝ h x (b i)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (affine_derivative x (b i) 0) (by simp)
  rw [he] at hline
  exact hline.unique (hasDerivAt_const 0 (1 : K))

run_cmd recordBoundary "LITERAL_SCALE_CHART_CONNECTION_AND_AXIS"

private abbrev rotate (θ : ℝ) := RoundS4CyclicGeometry.normalRotate θ

private def rotateCLM (θ : ℝ) : E4 →L[ℝ] E4 :=
  (show E4 →ₗ[ℝ] E4 from
    { toFun := rotate θ
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [rotate, RoundS4CyclicGeometry.normalRotate, PiLp.add_apply] <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [rotate, RoundS4CyclicGeometry.normalRotate, PiLp.smul_apply] <;> ring
    }).toContinuousLinearMap

private theorem rotate_scale (θ s : ℝ) (x : E4) :
    scale s (rotate θ x) = rotate θ (scale s x) := by
  ext i
  fin_cases i <;> simp [rotate, RoundS4CyclicGeometry.normalRotate, scale] <;> ring

private theorem rotate_radial (θ : ℝ) (x : E4) :
    radial (rotate θ x) = rotate θ (radial x) := by
  ext i
  fin_cases i <;> simp [rotate, RoundS4CyclicGeometry.normalRotate, radial]

private theorem z4_norm (x : E4) : ‖z4 x‖ = ‖radial x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp [Complex.normSq_apply, z4, radial, Fin.sum_univ_succ]
  ring

private theorem rotate_mem {ε : ℝ} {x : E4} (θ : ℝ) (hx : x ∈ disk ε) :
    rotate θ x ∈ disk ε := by
  change ‖z4 x‖ < ε at hx
  change ‖z4 (rotate θ x)‖ < ε
  rw [z4_norm, rotate_radial, RoundS4CyclicGeometry.normalRotate_norm, ← z4_norm]
  exact hx

private def conjugate (τ M : K) : K := τ * M * τ.conjTranspose

private def conjugateCLM (τ : K) : K →L[ℝ] K :=
  (matrixProduct.flip τ.conjTranspose).comp (matrixProduct τ)

private theorem adjoint_conjugate (τ M : K) :
    (conjugate τ M).conjTranspose = conjugate τ M.conjTranspose := by
  simp only [conjugate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

private theorem conjugate_mul {τ : K} (ht : τ.conjTranspose * τ = 1) (M N : K) :
    conjugate τ (M * N) = conjugate τ M * conjugate τ N := by
  symm
  calc
    conjugate τ M * conjugate τ N =
        τ * (M * (τ.conjTranspose * τ) * N) * τ.conjTranspose := by
      simp only [conjugate, mul_assoc]
    _ = conjugate τ (M * N) := by rw [ht, mul_one, conjugate]

private theorem conjugate_add (τ M N : K) :
    conjugate τ (M + N) = conjugate τ M + conjugate τ N :=
  (conjugateCLM τ).map_add M N

private theorem conjugate_neg (τ M : K) : conjugate τ (-M) = -conjugate τ M :=
  (conjugateCLM τ).map_neg M

private theorem rotate_derivative {ε : ℝ} {h : E4 → K} {x : E4}
    (hh : ContDiffOn ℝ ∞ h (disk ε)) (hx : x ∈ disk ε) (θ : ℝ) (τ : K)
    (he : ∀ y ∈ disk ε, h (rotate θ y) = conjugate τ (h y)) (v : E4) :
    fderiv ℝ h (rotate θ x) (rotate θ v) = conjugate τ (fderiv ℝ h x v) := by
  let R := rotateCLM θ
  let T := conjugateCLM τ
  have hd (y : E4) (hy : y ∈ disk ε) : DifferentiableAt ℝ h y :=
    (hh.contDiffAt ((disk_open ε).mem_nhds hy)).differentiableAt (by simp)
  have hleft : HasFDerivAt (fun y => h (R y)) ((fderiv ℝ h (R x)).comp R) x :=
    (hd (rotate θ x) (rotate_mem θ hx)).hasFDerivAt.comp x R.hasFDerivAt
  have hright : HasFDerivAt (fun y => T (h y)) (T.comp (fderiv ℝ h x)) x :=
    T.hasFDerivAt.comp x (hd x hx).hasFDerivAt
  have hev : (fun y => h (R y)) =ᶠ[𝓝 x] (fun y => T (h y)) := by
    filter_upwards [(disk_open ε).mem_nhds hx] with y hy
    exact he y hy
  exact congrArg (fun F : E4 →L[ℝ] K => F v) (hleft.unique (hright.congr_of_eventuallyEq hev))

run_cmd recordBoundary "EXACT_NATIVE_ROTATION_AND_REAL_DERIVATIVE"



theorem the_original_normal_transport_gives_its_equivariant_radial_gauge :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let scale := fun (s : ℝ) (x : E4) => (!₂[x 0,x 1,s * x 2,s * x 3] : E4);
let radial := fun (x : E4) => (!₂[0,0,x 2,x 3] : E4);
let read := fun (A : OneForm) (x v : E4) => ∑ i : Fin 4, v i • A i x;
let time := Set.Icc (0 : ℝ) 1;
let mid := Set.Ioo (0 : ℝ) 1;
∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
  let D : Set E4 := {x | ‖z4 x‖ < ε};
  ∀ A : OneForm,
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) D) →
    (∀ (x : E4), x ∈ D → ∀ i : Fin 4,
      (A i x).conjTranspose = -(A i x) ∧ Matrix.trace (A i x) = 0) →
    let C := fun (s : ℝ) (x : E4) => -(read A (scale s x) (radial x));
    ∀ U : ℝ → E4 → K,
      (∀ x ∈ D, Continuous (fun t => U t x) ∧ U 0 x = 1 ∧
        ∀ t ∈ mid, HasDerivAt (fun s => U s x) (C t x * U t x) t) →
      let h := fun x => U 1 x;
      ContDiffOn ℝ ∞ h D →
      let A_rad : OneForm := fun i x =>
        (h x).conjTranspose * A i x * h x +
          (h x).conjTranspose * fderiv ℝ h x (b i);
      (∀ x ∈ D, ∀ t ∈ time, U t x ∈ G) ∧
      (∀ x ∈ D, ∀ s ∈ time, scale s x ∈ D ∧ ∀ t ∈ time, U t (scale s x) = U (t*s) x) ∧
      (∀ x ∈ D, fderiv ℝ h x (radial x) = C 1 x * h x ∧
        x 2 • A_rad 2 x + x 3 • A_rad 3 x = 0) ∧
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (A_rad i) D) ∧
      (∀ x ∈ D, z4 x = 0 → h x = 1 ∧ A_rad 0 x = A 0 x ∧ A_rad 1 x = A 1 x) ∧
      ∀ (θ : ℝ) (τ : K), τ ∈ G →
        let rotate := RoundS4CyclicGeometry.normalRotate θ;
        (∀ x ∈ D, ∀ v : E4, read A (rotate x) (rotate v) =
          τ * read A x v * τ.conjTranspose) →
        (∀ x ∈ D, rotate x ∈ D ∧ h (rotate x) = τ * h x * τ.conjTranspose) ∧
        (∀ x ∈ D, ∀ v : E4, read A_rad (rotate x) (rotate v) =
          τ * read A_rad x v * τ.conjTranspose)
:= by
  intro _ _ _ _ _ _ _ _ _ _ _ ε _ _ _ A hA hLie _ U hU h hh A_rad
  have ht1 : (1 : ℝ) ∈ time := ⟨zero_le_one, le_rfl⟩
  have hmidt : mid ⊆ time := Ioo_subset_Icc_self
  have evolve (x : E4) (hx : x ∈ disk ε) :=
    OriginalTraceFreeTransportPreservesSU2AndConjugation.original_trace_free_transport_preserves_SU2_and_conjugation
      (fun t => coefficient A t x) (fun t => U t x) (hU x hx).1 (hU x hx).2.1
      (fun _ ht => coefficient_su A hLie hx (hmidt ht)) (hU x hx).2.2
  have hScale (x : E4) (hx : x ∈ disk ε) (s : ℝ) (hs : s ∈ time) :
      ∀ t ∈ time, U t (scale s x) = U (t * s) x := by
    have hxs := scale_mem hx hs
    let W := fun t => U (t * s) x
    have hW : Continuous W := (hU x hx).1.comp (continuous_id.mul continuous_const)
    have hW0 : W 0 = 1 := by simpa only [W, zero_mul] using (hU x hx).2.1
    have hDW (t : ℝ) (ht : t ∈ mid) :
        HasDerivAt W (coefficient A t (scale s x) * W t) t := by
      rcases eq_or_lt_of_le hs.1 with he | hpos
      · have hzero : s = 0 := he.symm
        have hWeq : W = fun _ : ℝ => (1 : K) := by
          funext a
          exact (congrArg (fun u : ℝ => U u x) (show a * s = 0 by rw [hzero, mul_zero])).trans
            (hU x hx).2.1
        rw [hWeq, coefficient_scale, hzero, zero_smul, zero_mul]
        exact hasDerivAt_const t (1 : K)
      · have hts : t * s ∈ mid :=
          ⟨mul_pos ht.1 hpos, (mul_le_of_le_one_right ht.1.le hs.2).trans_lt ht.2⟩
        have hDt := ((hU x hx).2.2 (t * s) hts).scomp t (hasDerivAt_mul_const s)
        rw [coefficient_scale, smul_mul_assoc]
        exact hDt
    intro t ht
    exact ((evolve (scale s x) hxs).2.2.1 W hW hW0 hDW ht).symm
  have hRay (x : E4) (hx : x ∈ disk ε) (s : ℝ) (hs : s ∈ time) :
      h (scale s x) = U s x := by
    simpa only [h, one_mul] using hScale x hx s hs 1 ht1
  have hDer (x : E4) (hx : x ∈ disk ε) : fderiv ℝ h x (radial x) = coefficient A 1 x * h x := by
    have hsD : MapsTo (fun s => scale s x) time (disk ε) := fun _ hs => scale_mem hx hs
    have hhD : ContinuousOn (fderiv ℝ h) (disk ε) :=
      hh.continuousOn_fderiv_of_isOpen (disk_open ε) (by simp)
    have hLeft : ContinuousOn (fun s => fderiv ℝ h (scale s x) (radial x)) time :=
      (hhD.comp (scale_continuous x).continuousOn hsD).clm_apply continuousOn_const
    have hRight : ContinuousOn (fun s => coefficient A s x * U s x) time :=
      matrix_mul_continuousOn (coefficient_continuousOn A hA hx) (hU x hx).1.continuousOn
    have hDiff : Set.EqOn (fun s => fderiv ℝ h (scale s x) (radial x))
        (fun s => coefficient A s x * U s x) mid := by
      intro s hs
      have hd := (hh.contDiffAt ((disk_open ε).mem_nhds (scale_mem hx (hmidt hs)))).differentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      have hl : HasDerivAt (fun t => h (scale t x)) (fderiv ℝ h (scale s x) (radial x)) s :=
        hd.hasFDerivAt.comp_hasDerivAt s (scale_derivative x s)
      have hEq : (fun t => h (scale t x)) =ᶠ[𝓝 s] (fun t => U t x) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        exact hRay x hx t (hmidt ht)
      exact hl.unique (((hU x hx).2.2 s hs).congr_of_eventuallyEq hEq)
    have hClosure : time ⊆ closure mid := by
      rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    have hfin := (hDiff.of_subset_closure hLeft hRight hmidt hClosure) ht1
    simpa only [scale_one] using hfin
  have hAxis (x : E4) (hx : x ∈ disk ε) (hz : z4 x = 0) : h x = 1 := by
    obtain ⟨h2,h3⟩ := z4_zero_coords hz
    have hCzero (t : ℝ) : coefficient A t x = 0 := by
      simp only [coefficient, read_radial, h2, h3, zero_smul, add_zero, neg_zero]
    have hOne (t : ℝ) (_ht : t ∈ mid) :
        HasDerivAt (fun _ : ℝ => (1 : K)) (coefficient A t x * 1) t := by
      rw [hCzero, zero_mul]
      exact hasDerivAt_const t (1 : K)
    exact ((evolve x hx).2.2.1 (fun _ => 1) continuous_const rfl hOne ht1).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx t ht => ((evolve x hx).2.1 t ht).1
  · exact fun x hx s hs => ⟨scale_mem hx hs, hScale x hx s hs⟩
  · intro x hx
    refine ⟨hDer x hx, ?_⟩
    change x 2 • gauge h A 2 x + x 3 • gauge h A 3 x = 0
    rw [← read_radial, read_gauge, hDer x hx]
    simp only [coefficient, scale_one, neg_mul, mul_neg, add_neg_cancel, mul_assoc]
  · exact gauge_smooth hh hA
  · intro x hx hz
    refine ⟨hAxis x hx hz, ?_, ?_⟩
    · change gauge h A 0 x = A 0 x
      have hd := axis_derivative hh hAxis x hx hz (i := 0) (Or.inl rfl)
      simp only [gauge, hAxis x hx hz, Matrix.conjTranspose_one, one_mul, mul_one, hd, add_zero]
    · change gauge h A 1 x = A 1 x
      have hd := axis_derivative hh hAxis x hx hz (i := 1) (Or.inr rfl)
      simp only [gauge, hAxis x hx hz, Matrix.conjTranspose_one, one_mul, hd, mul_one, add_zero]
  · intro θ τ hτ _ hPull
    have hleft : τ.conjTranspose * τ = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hτ).1
    have hRotC (x : E4) (hx : x ∈ disk ε) (t : ℝ) (ht : t ∈ time) :
        coefficient A t (rotate θ x) = conjugate τ (coefficient A t x) := by
      simp only [coefficient, rotate_scale, rotate_radial, conjugate_neg]
      exact congrArg Neg.neg (hPull (scale t x) (scale_mem hx ht) (radial x))
    have hCov (x : E4) (hx : x ∈ disk ε) : h (rotate θ x) = conjugate τ (h x) := by
      have hxR := rotate_mem θ hx
      obtain ⟨_, _, hUnique⟩ := (evolve x hx).2.2.2 τ hτ
      have hd (t : ℝ) (ht : t ∈ mid) :
          HasDerivAt (fun s => U s (rotate θ x))
            (conjugate τ (coefficient A t x) * U t (rotate θ x)) t := by
        rw [← hRotC x hx t (hmidt ht)]
        exact (hU _ hxR).2.2 t ht
      exact hUnique (fun s => U s (rotate θ x)) (hU _ hxR).1 (hU _ hxR).2.1 hd ht1
    refine ⟨fun x hx => ⟨rotate_mem θ hx, hCov x hx⟩, ?_⟩
    intro x hx v
    change readForm (gauge h A) (rotate θ x) (rotate θ v) = conjugate τ (readForm (gauge h A) x v)
    rw [read_gauge, read_gauge, hCov x hx, rotate_derivative hh hx θ τ hCov v]
    change (conjugate τ (h x)).conjTranspose * readForm A (rotate θ x) (rotate θ v) *
      conjugate τ (h x) + (conjugate τ (h x)).conjTranspose *
        conjugate τ (fderiv ℝ h x v) = _
    have hP : readForm A (rotate θ x) (rotate θ v) = conjugate τ (readForm A x v) := hPull x hx v
    rw [hP, adjoint_conjugate, ← conjugate_mul hleft, ← conjugate_mul hleft,
      ← conjugate_mul hleft, ← conjugate_add]

run_cmd recordBoundary "EXACT_SAME_RADIAL_GAUGE_AND_DECK_COVARIANCE"
end KnotHolonomy.ProofExecution20261113.OriginalNormalTransportGivesItsEquivariantRadialGauge

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B860:SOURCE_EOF:NOT_PASS"
  out.flush
