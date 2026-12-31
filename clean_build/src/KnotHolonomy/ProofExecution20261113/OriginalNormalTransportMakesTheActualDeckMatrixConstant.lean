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

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalTransportMakesTheActualDeckMatrixConstant

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B866:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B855_B859"

private abbrev E4 := S4StereographicMetric.E4
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev G := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev OneForm := Fin 4 → E4 → K
private abbrev time := Set.Icc (0 : ℝ) 1
private abbrev mid := Set.Ioo (0 : ℝ) 1

private def b (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private def scale (s : ℝ) (x : E4) : E4 := !₂[x 0,x 1,s * x 2,s * x 3]
private def radial (x : E4) : E4 := !₂[0,0,x 2,x 3]
private def readForm (A : OneForm) (x v : E4) : K := ∑ i : Fin 4, v i • A i x
private def coefficient (A : OneForm) (s : ℝ) (x : E4) : K :=
  -readForm A (scale s x) (radial x)
private def gauge (h : E4 → K) (A : OneForm) (i : Fin 4) (x : E4) : K :=
  (h x).conjTranspose * A i x * h x + (h x).conjTranspose * fderiv ℝ h x (b i)

private theorem scale_one (x : E4) : scale 1 x = x := by
  ext i
  fin_cases i <;> simp [scale]

private theorem scale_affine (s : ℝ) (x : E4) : scale s x = scale 0 x + s • radial x := by
  ext i
  fin_cases i <;> simp [scale, radial, PiLp.add_apply, PiLp.smul_apply]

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

private theorem read_radial (A : OneForm) (x y : E4) :
    readForm A y (radial x) = x 2 • A 2 y + x 3 • A 3 y := by
  simp [readForm, radial, Fin.sum_univ_succ]

private theorem coefficient_su (A : OneForm) {x : E4} {s : ℝ} {O : Set E4}
    (hA : ∀ y ∈ O, ∀ i : Fin 4,
      (A i y).conjTranspose = -(A i y) ∧ Matrix.trace (A i y) = 0)
    (hs : scale s x ∈ O) :
    (coefficient A s x).conjTranspose = -coefficient A s x ∧
      Matrix.trace (coefficient A s x) = 0 := by
  have h2 := hA (scale s x) hs 2
  have h3 := hA (scale s x) hs 3
  constructor
  · simp only [coefficient, read_radial, Matrix.conjTranspose_neg, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, star_trivial, h2.1, h3.1, smul_neg, ← neg_add]
  · simp only [coefficient, read_radial, Matrix.trace_neg, Matrix.trace_add, Matrix.trace_smul,
      h2.2, h3.2, smul_zero, add_zero, neg_zero]

private def matrixProduct : K →L[ℝ] K →L[ℝ] K :=
  (LinearMap.mul ℝ K).toContinuousBilinearMap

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


private theorem product_derivative {U W : ℝ → K} {dU dW : K} {t : ℝ}
    (hU : HasDerivAt U dU t) (hW : HasDerivAt W dW t) :
    HasDerivAt (fun s => U s * W s) (U t * dW + dU * W t) t :=
  matrixProduct.hasDerivAt_of_bilinear (fun _ => hU) (fun _ => hW)

private theorem product_continuous {U W : ℝ → K} (hU : Continuous U) (hW : Continuous W) :
    Continuous (fun s => U s * W s) :=
  matrixProduct.continuous₂.comp (hU.prodMk hW)

private theorem right_product_derivative {U : ℝ → K} {dU : K} {t : ℝ}
    (hU : HasDerivAt U dU t) (B : K) :
    HasDerivAt (fun s => U s * B) (dU * B) t :=
  (matrixProduct.flip B).hasFDerivAt.comp_hasDerivAt t hU

private theorem left_unitary {M : K} (hm : M ∈ G) : M.conjTranspose * M = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hm).1

private theorem right_unitary {M : K} (hm : M ∈ G) : M * M.conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hm).1

private def clip (s : ℝ) : ℝ := max 0 (min s 1)

private theorem clip_mem (s : ℝ) : clip s ∈ time :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem clip_eq {s : ℝ} (hs : s ∈ time) : clip s = s := by
  rw [clip, min_eq_left hs.2, max_eq_right hs.1]

private theorem clip_continuous : Continuous clip :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem delta_ray_derivative {O : Set E4} (hO : IsOpen O)
    (θ : ℝ) (A : OneForm) (δ : E4 → K)
    (hδ : ContDiffOn ℝ ∞ δ O)
    (hLaw : ∀ x ∈ O, ∀ v : E4,
      readForm A (rotate θ x) (rotate θ v) * δ x + fderiv ℝ δ x v = δ x * readForm A x v)
    {x : E4} {t : ℝ} (hx : scale t x ∈ O) :
    HasDerivAt (fun s => δ (scale s x))
      (coefficient A t (rotate θ x) * δ (scale t x) - δ (scale t x) * coefficient A t x) t := by
  have hd := (hδ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hvalue :
      fderiv ℝ δ (scale t x) (radial x) =
        coefficient A t (rotate θ x) * δ (scale t x) - δ (scale t x) * coefficient A t x := by
    have he : fderiv ℝ δ (scale t x) (radial x) =
        δ (scale t x) * readForm A (scale t x) (radial x) -
          readForm A (rotate θ (scale t x)) (rotate θ (radial x)) * δ (scale t x) := by
      apply eq_sub_of_add_eq
      simpa only [add_comm] using hLaw (scale t x) hx (radial x)
    rw [he]
    simp only [coefficient, rotate_scale, rotate_radial, neg_mul, mul_neg]
    abel
  rw [← hvalue]
  exact hd.hasFDerivAt.comp_hasDerivAt t (scale_derivative x t)

private theorem delta_product_derivative {d U : ℝ → K} {C CR : K} {t : ℝ}
    (hd : HasDerivAt d (CR * d t - d t * C) t) (hU : HasDerivAt U (C * U t) t) :
    HasDerivAt (fun s => d s * U s) (CR * (d t * U t)) t := by
  have he : d t * (C * U t) + (CR * d t - d t * C) * U t = CR * (d t * U t) := by
    simp only [sub_mul, mul_assoc]
    abel
  exact he ▸ product_derivative hd hU

run_cmd recordBoundary "ACTUAL_NORMAL_ROTATION_AND_DECK_PRODUCT_DERIVATIVE"

private theorem differentiate_transport
    {O : Set E4} (hO : IsOpen O) (θ : ℝ) (hRot : MapsTo (rotate θ) O O)
    {h δ : E4 → K} (hh : ContDiffOn ℝ ∞ h O) (hδ : ContDiffOn ℝ ∞ δ O)
    (τ : K) (he : ∀ x ∈ O, h (rotate θ x) * τ = δ x * h x)
    (x : E4) (hx : x ∈ O) (v : E4) :
    fderiv ℝ h (rotate θ x) (rotate θ v) * τ =
      δ x * fderiv ℝ h x v + fderiv ℝ δ x v * h x := by
  let R := rotateCLM θ
  have hH (y : E4) (hy : y ∈ O) : DifferentiableAt ℝ h y :=
    (hh.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ δ x := (hδ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hR : HasFDerivAt (fun y => h (R y)) ((fderiv ℝ h (R x)).comp R) x :=
    (hH (rotate θ x) (hRot hx)).hasFDerivAt.comp x R.hasFDerivAt
  have hLeft : HasFDerivAt (fun y => h (R y) * τ)
      ((matrixProduct.flip τ).comp ((fderiv ℝ h (R x)).comp R)) x :=
    (matrixProduct.flip τ).hasFDerivAt.comp x hR
  have hRight := matrixProduct.hasFDerivAt_of_bilinear hD.hasFDerivAt (hH x hx).hasFDerivAt
  have he' : (fun y => h (R y) * τ) =ᶠ[𝓝 x] (fun y => δ y * h y) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact he y hy
  exact congrArg (fun F : E4 →L[ℝ] K => F v) (hLeft.unique (hRight.congr_of_eventuallyEq he'))

private theorem gauge_transport_algebra (H Hr Δ τ B Br D Dr dΔ : K)
    (hH : H * H.conjTranspose = 1) (hτ : τ * τ.conjTranspose = 1)
    (hconst : Hr.conjTranspose * Δ * H = τ) (he : Hr * τ = Δ * H)
    (hD : Dr * τ = Δ * D + dΔ * H) (hLaw : Br * Δ + dΔ = Δ * B) :
    Hr.conjTranspose * Br * Hr + Hr.conjTranspose * Dr =
      τ * (H.conjTranspose * B * H + H.conjTranspose * D) * τ.conjTranspose := by
  have hAdj : Hr.conjTranspose * Δ = τ * H.conjTranspose := by
    have hc := congrArg (fun M : K => M * H.conjTranspose) hconst
    simpa only [mul_assoc, hH, mul_one] using hc
  have hprod : (Br * Hr + Dr) * τ = Δ * (B * H + D) := by
    calc
      (Br * Hr + Dr) * τ = (Br * Δ + dΔ) * H + Δ * D := by
        rw [add_mul, mul_assoc Br Hr τ, he, hD]
        simp only [add_mul, mul_assoc]
        abel
      _ = Δ * (B * H + D) := by rw [hLaw, mul_add, mul_assoc]
  calc
    Hr.conjTranspose * Br * Hr + Hr.conjTranspose * Dr =
        (Hr.conjTranspose * ((Br * Hr + Dr) * τ)) * τ.conjTranspose := by
      simp only [mul_assoc, hτ, mul_one, mul_add]
    _ = ((Hr.conjTranspose * Δ) * (B * H + D)) * τ.conjTranspose := by
      rw [hprod]
      simp only [mul_assoc]
    _ = τ * (H.conjTranspose * B * H + H.conjTranspose * D) * τ.conjTranspose := by
      rw [hAdj]
      simp only [mul_assoc, mul_add]

run_cmd recordBoundary "EXACT_OPEN_DOMAIN_DERIVATIVE_AND_CONNECTION_ALGEBRA"

theorem the_original_normal_transport_makes_the_actual_deck_matrix_constant :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let scale := fun (s : ℝ) (x : E4) => (!₂[x 0,x 1,s * x 2,s * x 3] : E4);
let radial := fun (x : E4) => (!₂[0,0,x 2,x 3] : E4);
let read := fun (A : OneForm) (x v : E4) => ∑ i : Fin 4, v i • A i x;
let time := Set.Icc (0 : ℝ) 1;
let mid := Set.Ioo (0 : ℝ) 1;
∀ (O : Set E4), IsOpen O →
  (∀ x ∈ O, ∀ t ∈ time, scale t x ∈ O) →
  ∀ θ : ℝ,
    let rotate := RoundS4CyclicGeometry.normalRotate θ;
    MapsTo rotate O O →
    ∀ (A : OneForm) (δ : E4 → K),
      (∀ (x : E4), x ∈ O → ∀ i : Fin 4,
        (A i x).conjTranspose = -(A i x) ∧ Matrix.trace (A i x) = 0) →
      ContDiffOn ℝ ∞ δ O →
      (∀ x ∈ O, δ x ∈ G) →
      (∀ x ∈ O, ∀ v : E4,
        read A (rotate x) (rotate v) * δ x + fderiv ℝ δ x v =
          δ x * read A x v) →
      let C := fun (t : ℝ) (x : E4) => -(read A (scale t x) (radial x));
      ∀ U : ℝ → E4 → K,
        (∀ x ∈ O, Continuous (fun t => U t x) ∧ U 0 x = 1 ∧
          ∀ t ∈ mid, HasDerivAt (fun s => U s x) (C t x * U t x) t) →
        let h := fun x => U 1 x;
        ContDiffOn ℝ ∞ h O →
        let A_rad : OneForm := fun i x =>
          (h x).conjTranspose * A i x * h x +
            (h x).conjTranspose * fderiv ℝ h x (b i);
        (∀ x ∈ O, ∀ t ∈ time, U t x ∈ G ∧
          δ (scale t x) * U t x = U t (rotate x) * δ (scale 0 x)) ∧
        (∀ x ∈ O, (h (rotate x)).conjTranspose * δ x * h x = δ (scale 0 x)) ∧
        ∀ τ : K, τ ∈ G →
          (∀ x ∈ O, δ (scale 0 x) = τ) →
          ∀ x ∈ O, ∀ v : E4, read A_rad (rotate x) (rotate v) =
            τ * read A_rad x v * τ.conjTranspose
:= by
  intro _ _ _ _ _ _ _ _ _ _ O hO hScale θ _ hRot A δ hLie hδ hδSU hConn _ U hU h hh A_rad
  have ht0 : (0 : ℝ) ∈ time := ⟨le_rfl, zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ time := ⟨zero_le_one, le_rfl⟩
  have hmidt : mid ⊆ time := Ioo_subset_Icc_self
  have hLaw (x : E4) (hx : x ∈ O) (v : E4) :
      readForm A (rotate θ x) (rotate θ v) * δ x + fderiv ℝ δ x v =
        δ x * readForm A x v := hConn x hx v
  have evolve (x : E4) (hx : x ∈ O) :=
    OriginalTraceFreeTransportPreservesSU2AndConjugation.original_trace_free_transport_preserves_SU2_and_conjugation
      (fun t => coefficient A t x) (fun t => U t x) (hU x hx).1 (hU x hx).2.1
      (fun t ht => coefficient_su A hLie (hScale x hx t (hmidt ht))) (hU x hx).2.2
  have hu (x : E4) (hx : x ∈ O) (t : ℝ) (ht : t ∈ time) : U t x ∈ G := ((evolve x hx).2.1 t ht).1
  have hPT (x : E4) (hx : x ∈ O) (t : ℝ) (ht : t ∈ time) :
      δ (scale t x) * U t x = U t (rotate θ x) * δ (scale 0 x) := by
    let δ₀ := δ (scale 0 x)
    let W₀ := fun s => δ (scale s x) * U s x * δ₀.conjTranspose
    let W := fun s => W₀ (clip s)
    have hδ₀ : δ₀ ∈ G := hδSU _ (hScale x hx 0 ht0)
    have hScont : Continuous (fun s => scale (clip s) x) := (scale_continuous x).comp clip_continuous
    have hDcont : Continuous (fun s => δ (scale (clip s) x)) :=
      hδ.continuousOn.comp_continuous hScont (fun s => hScale x hx (clip s) (clip_mem s))
    have hW : Continuous W := product_continuous
      (product_continuous hDcont ((hU x hx).1.comp clip_continuous)) continuous_const
    have hW0 : W 0 = 1 := by
      change W₀ (clip 0) = 1
      rw [clip_eq ht0]
      change δ₀ * U 0 x * δ₀.conjTranspose = 1
      rw [(hU x hx).2.1, mul_one, right_unitary hδ₀]
    have hDW (s : ℝ) (hs : s ∈ mid) :
        HasDerivAt W (coefficient A s (rotate θ x) * W s) s := by
      have hD := delta_product_derivative
        (delta_ray_derivative hO θ A δ hδ hLaw (hScale x hx s (hmidt hs))) ((hU x hx).2.2 s hs)
      have hD' : HasDerivAt W₀ (coefficient A s (rotate θ x) * W₀ s) s := by
        simpa only [W₀, mul_assoc] using right_product_derivative hD δ₀.conjTranspose
      have hEq : W =ᶠ[𝓝 s] W₀ := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with a ha
        exact congrArg W₀ (clip_eq (hmidt ha))
      have hs' : W s = W₀ s := congrArg W₀ (clip_eq (hmidt hs))
      rw [hs']
      exact hD'.congr_of_eventuallyEq hEq
    have hw := (evolve (rotate θ x) (hRot hx)).2.2.1 W hW hW0 hDW ht
    have hval := congrArg (fun M : K => M * δ₀) hw
    change W₀ (clip t) * δ₀ = U t (rotate θ x) * δ₀ at hval
    rw [clip_eq ht] at hval
    simpa only [W₀, mul_assoc, left_unitary hδ₀, mul_one] using hval
  have hEnd (x : E4) (hx : x ∈ O) : δ x * h x = h (rotate θ x) * δ (scale 0 x) := by
    simpa only [scale_one] using hPT x hx 1 ht1
  have hConst (x : E4) (hx : x ∈ O) :
      (h (rotate θ x)).conjTranspose * δ x * h x = δ (scale 0 x) := by
    rw [mul_assoc, hEnd x hx, ← mul_assoc, left_unitary (hu _ (hRot hx) 1 ht1), one_mul]
  refine ⟨fun x hx t ht => ⟨hu x hx t ht, hPT x hx t ht⟩, hConst, ?_⟩
  intro τ hτ hAxisTau x hx v
  have he (y : E4) (hy : y ∈ O) : h (rotate θ y) * τ = δ y * h y :=
    ((hEnd y hy).trans (congrArg (fun M : K => h (rotate θ y) * M) (hAxisTau y hy))).symm
  have hDiff := differentiate_transport hO θ hRot hh hδ τ he x hx v
  have hC : (h (rotate θ x)).conjTranspose * δ x * h x = τ := (hConst x hx).trans (hAxisTau x hx)
  change readForm (gauge h A) (rotate θ x) (rotate θ v) =
      τ * readForm (gauge h A) x v * τ.conjTranspose
  rw [read_gauge, read_gauge]
  exact gauge_transport_algebra (h x) (h (rotate θ x)) (δ x) τ (readForm A x v)
    (readForm A (rotate θ x) (rotate θ v)) (fderiv ℝ h x v)
    (fderiv ℝ h (rotate θ x) (rotate θ v)) (fderiv ℝ δ x v)
    (right_unitary (hu x hx 1 ht1)) (right_unitary hτ) hC (he x hx) hDiff (hLaw x hx v)

run_cmd recordBoundary "SAME_TRANSPORT_ACTUAL_DECK_AXIS_VALUE_AND_ROTATION"
end KnotHolonomy.ProofExecution20261113.OriginalNormalTransportMakesTheActualDeckMatrixConstant

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B866:SOURCE_EOF:NOT_PASS"
  out.flush
