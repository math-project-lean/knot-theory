import KnotHolonomy.ProofExecution20261113.OriginalNormalConnectionHasItsActualEquivariantRadialGauge

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalAxisConnectionHasSameVolterraRadialGauge

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B867:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dc82dda8e7ae_B867_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B867" then
    IO.FS.withFile "B867_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Domain := S4StereographicMetric.E4
private abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ

private def normalZ (x : Domain) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def normalScale (s : ℝ) (x : Domain) : Domain := !₂[x 0,x 1,s * x 2,s * x 3]

private theorem axisCoordinates {p : Domain} (hp : normalZ p = 0) : p 2 = 0 ∧ p 3 = 0 := by
  constructor
  · simpa [normalZ, Complex.add_re, Complex.mul_re] using congrArg Complex.re hp
  · simpa [normalZ, Complex.add_im, Complex.mul_im] using congrArg Complex.im hp

private theorem distanceSq (x p : Domain) :
    dist x p ^ 2 = (x 0 - p 0)^2 + (x 1 - p 1)^2 + (x 2 - p 2)^2 + (x 3 - p 3)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,PiLp.sub_apply]
  change (x 0-p 0)^2 + ((x 1-p 1)^2 + ((x 2-p 2)^2 + ((x 3-p 3)^2 + 0))) = _
  ring

private theorem normalNormSq (x : Domain) : ‖normalZ x‖ ^ 2 = (x 2)^2 + (x 3)^2 := by
  rw [Complex.sq_norm]
  simp [normalZ, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.add_im, Complex.mul_im, pow_two]

private theorem normalNorm_le_distance {p : Domain} (hp : normalZ p = 0) (x : Domain) :
    ‖normalZ x‖ ≤ dist x p := by
  obtain ⟨hp2,hp3⟩ := axisCoordinates hp
  apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
  rw [normalNormSq,distanceSq,hp2,hp3,sub_zero,sub_zero]
  linarith [sq_nonneg (x 0-p 0),sq_nonneg (x 1-p 1)]

private theorem scaledDistance_le {p : Domain} (hp : normalZ p = 0) (x : Domain)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    dist (normalScale s x) p ≤ dist x p := by
  obtain ⟨hp2,hp3⟩ := axisCoordinates hp
  have hsSq : s ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hs.1 zero_le_one).mpr hs.2
  have h2 : (s * x 2)^2 ≤ (x 2)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hsSq
  have h3 : (s * x 3)^2 ≤ (x 3)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hsSq
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp [distanceSq,normalScale,hp2,hp3]
  linarith

private theorem rotatedDistance_eq {p : Domain} (hp : normalZ p = 0) (x : Domain) (θ : ℝ) :
    dist (RoundS4CyclicGeometry.normalRotate θ x) p = dist x p := by
  obtain ⟨hp2,hp3⟩ := axisCoordinates hp
  have hSub : RoundS4CyclicGeometry.normalRotate θ x - p =
      RoundS4CyclicGeometry.normalRotate θ (x - p) := by
    ext i
    fin_cases i <;> simp [RoundS4CyclicGeometry.normalRotate, PiLp.sub_apply, hp2, hp3]
  rw [dist_eq_norm,hSub,RoundS4CyclicGeometry.normalRotate_norm,←dist_eq_norm]

run_cmd recordBoundary "ORIGINAL_AXIS_BALL_GEOMETRY"

private theorem smoothMasked {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set Domain} (hO : IsOpen O) {χ : Domain → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχO : tsupport χ ⊆ O) {f : Domain → F} (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ O
  · exact (hχ.contDiffOn.smul hf).contDiffAt (hO.mem_nhds hx)
  · have hx' : x ∈ (tsupport χ)ᶜ := fun h => hx (hχO h)
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    have hClosed : IsClosed (tsupport χ) := isClosed_closure
    filter_upwards [hClosed.isOpen_compl.mem_nhds hx'] with y hy
    have hzero : χ y = 0 :=
      notMem_support.mp (fun hs => (show y ∉ tsupport χ from hy) (subset_closure hs))
    rw [hzero,zero_smul]

run_cmd recordBoundary "SMOOTH_EXTENSION_BY_EXACT_CUTOFF"

set_option linter.style.haveILetI false in
theorem the_original_local_axis_connection_has_same_volterra_radial_gauge :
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
letI : CompactSpace (↥time) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact time);
let point := Set.projIcc (0 : ℝ) 1 zero_le_one;
let Path := BoundedContinuousFunction (↥time) K;
let End := Path →L[ℝ] Path;
let start := BoundedContinuousFunction.const (↥time) (1 : K);
∀ (O : Set E4), IsOpen O →
  ∀ (A : OneForm),
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O) →
    (∀ (x : E4), x ∈ O → ∀ i : Fin 4,
      (A i x).conjTranspose = -(A i x) ∧ Matrix.trace (A i x) = 0) →
    ∀ (p : E4), p ∈ O → z4 p = 0 →
      ∃ r : ℝ, 0 < r ∧ r < Real.pi / 2 ∧
        let W := Metric.ball p r;
        W ⊆ O ∧ (∀ x ∈ W, ‖z4 x‖ < r) ∧
        (∀ x ∈ W, ∀ t ∈ time, scale t x ∈ W) ∧
        (∀ θ : ℝ, MapsTo (RoundS4CyclicGeometry.normalRotate θ) W W) ∧
        let C := fun (s : ℝ) (x : E4) => -(read A (scale s x) (radial x));
        ∃ (V : Path →L[ℝ] End) (c : E4 → Path) (U : ℝ → E4 → K),
          (∀ (a f : Path) (t : ↥time),
            V a f t = ∫ s in 0..(t : ℝ), a (point s) * f (point s)) ∧
          ContDiffOn ℝ ∞ c W ∧
          (∀ x ∈ W, ∀ t : ↥time, c x t = C t.val x) ∧
          (∀ x ∈ W, IsUnit (1 - V (c x))) ∧
          (∀ (t : ℝ) (x : E4), U t x = Ring.inverse (1 - V (c x)) start (point t)) ∧
          (∀ x ∈ W, Continuous (fun t => U t x) ∧ U 0 x = 1 ∧
            ∀ t ∈ mid, HasDerivAt (fun s => U s x) (C t x * U t x) t) ∧
          let h := fun x => U 1 x;
          let A_rad : OneForm := fun i x =>
            (h x).conjTranspose * A i x * h x +
              (h x).conjTranspose * fderiv ℝ h x (b i);
          ContDiffOn ℝ ∞ h W ∧
          (∀ x ∈ W, ∀ t ∈ time, U t x ∈ G) ∧
          (∀ x ∈ W, ∀ s ∈ time, ∀ t ∈ time, U t (scale s x) = U (t*s) x) ∧
          (∀ x ∈ W, fderiv ℝ h x (radial x) = C 1 x * h x ∧
            x 2 • A_rad 2 x + x 3 • A_rad 3 x = 0) ∧
          (∀ i : Fin 4, ContDiffOn ℝ ∞ (A_rad i) W) ∧
          ∀ x ∈ W, z4 x = 0 → h x = 1 ∧ A_rad 0 x = A 0 x ∧ A_rad 1 x = A 1 x := by
  intro E4 K G OneForm b z4 scale radial read time mid
  let _ : CompactSpace (↥time) := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact time)
  intro point Path End start O hO A hA hLie p hp hpz
  obtain ⟨R,hR,hRO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hp)
  let r : ℝ := min (R / 3) (Real.pi / 4)
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  have hrlt : r < Real.pi / 2 := by
    have h : r ≤ Real.pi / 4 := min_le_right _ _
    linarith [Real.pi_pos]
  have hrr : r < 2 * r := by linarith
  have h2r : 2 * r < R := by
    have h : r ≤ R / 3 := min_le_left _ _
    linarith
  have hClosed : Metric.closedBall p (2*r) ⊆ O :=
    (Metric.closedBall_subset_ball h2r).trans hRO
  let W : Set E4 := Metric.ball p r
  have hWO : W ⊆ O :=
    (Metric.ball_subset_ball hrr.le).trans (Metric.ball_subset_closedBall.trans hClosed)
  have hWNorm : ∀ x ∈ W, ‖z4 x‖ < r := fun x hx =>
    (normalNorm_le_distance hpz x).trans_lt (Metric.mem_ball.mp hx)
  have hScale : ∀ x ∈ W, ∀ t ∈ time, scale t x ∈ W := by
    intro x hx t ht
    exact Metric.mem_ball.mpr ((scaledDistance_le hpz x ht).trans_lt (Metric.mem_ball.mp hx))
  have hRotate (θ : ℝ) : MapsTo (RoundS4CyclicGeometry.normalRotate θ) W W := by
    intro x hx
    apply Metric.mem_ball.mpr
    rw [rotatedDistance_eq hpz]
    exact Metric.mem_ball.mp hx
  obtain ⟨χ,hχ,_,hχsupp,hχone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_ball : IsOpen (Metric.ball p (2*r))) Metric.isClosed_closedBall
    (Metric.closedBall_subset_ball hrr)
  have hχO : tsupport χ ⊆ O := by
    change closure (Function.support χ) ⊆ O
    rw [hχsupp]
    exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans hClosed
  let A₀ (i : Fin 4) (x : E4) : K := χ x • A i x
  have hSmooth (i : Fin 4) : ContDiff ℝ ∞ (A₀ i) := smoothMasked hO hχ hχO (hA i)
  have hLie₀ (x : E4) (_hx : ‖z4 x‖ < r) (i : Fin 4) :
      (A₀ i x).conjTranspose = -(A₀ i x) ∧ Matrix.trace (A₀ i x) = 0 := by
    by_cases hxo : x ∈ O
    · obtain ⟨hSkew,hTrace⟩ := hLie x hxo i
      have hAdjoint := Matrix.conjTranspose_smul (χ x) (A i x : Matrix2)
      have hTr := Matrix.trace_smul (χ x) (A i x : Matrix2)
      constructor
      · exact hAdjoint.trans (by rw [star_trivial,hSkew,smul_neg])
      · exact hTr.trans (by rw [hTrace,smul_zero])
    · have hzero : χ x = 0 := notMem_support.mp (fun hs => hxo (hχO (subset_closure hs)))
      simp [A₀,hzero]
  have hAgree (i : Fin 4) (x : E4) (hx : x ∈ W) : A₀ i x = A i x := by
    have hχx : χ x = 1 := (hχone x).mp (Metric.ball_subset_closedBall hx)
    simp [A₀,hχx]
  obtain ⟨V,c,U,hV,hcSmooth,hcRead,hUnit,hInverse,hODE,hEnd,hSU,hTransport,hRadial,
      hGaugeSmooth,hAxis,_⟩ :=
    OriginalNormalConnectionHasItsActualEquivariantRadialGauge.the_original_normal_connection_has_its_actual_equivariant_radial_gauge
      r hr hrlt A₀ (fun i => (hSmooth i).contDiffOn) hLie₀
  let C₀ (t : ℝ) (x : E4) : K := -(read A₀ (scale t x) (radial x))
  let C (t : ℝ) (x : E4) : K := -(read A (scale t x) (radial x))
  have hCoefficient (x : E4) (hx : x ∈ W) (t : ℝ) (ht : t ∈ time) : C₀ t x = C t x := by
    change -(∑ i : Fin 4, radial x i • A₀ i (scale t x)) =
      -(∑ i : Fin 4, radial x i • A i (scale t x))
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hAgree i (scale t x) (hScale x hx t ht)]
  let h (x : E4) : K := U 1 x
  let gauge (B : OneForm) (i : Fin 4) (x : E4) : K :=
    (h x).conjTranspose * B i x * h x + (h x).conjTranspose * fderiv ℝ h x (b i)
  have hGauge (i : Fin 4) (x : E4) (hx : x ∈ W) : gauge A₀ i x = gauge A i x := by
    simp only [gauge,hAgree i x hx]
  have hOne : (1 : ℝ) ∈ time := ⟨zero_le_one,le_rfl⟩
  refine ⟨r,hr,hrlt,hWO,hWNorm,hScale,hRotate,V,c,U,hV,hcSmooth.mono hWNorm,?_,
    fun x hx => hUnit x (hWNorm x hx),hInverse,?_,hEnd.mono hWNorm,
    fun x hx => hSU x (hWNorm x hx),?_,?_,?_,?_⟩
  · intro x hx t
    exact (hcRead x (hWNorm x hx) t).trans (hCoefficient x hx t.val t.property)
  · intro x hx
    obtain ⟨hCont,hZero,hDeriv⟩ := hODE x (hWNorm x hx)
    refine ⟨hCont,hZero,?_⟩
    intro t ht
    have htm : t ∈ time := ⟨ht.1.le,ht.2.le⟩
    have hk : HasDerivAt (fun s => U s x) (C₀ t x * U t x) t := hDeriv t ht
    rw [hCoefficient x hx t htm] at hk
    exact hk
  · intro x hx s hs t ht
    exact (hTransport x (hWNorm x hx) s hs).2 t ht
  · intro x hx
    obtain ⟨hDeriv,hCancel⟩ := hRadial x (hWNorm x hx)
    change fderiv ℝ h x (radial x) = C₀ 1 x * h x at hDeriv
    change x 2 • gauge A₀ 2 x + x 3 • gauge A₀ 3 x = 0 at hCancel
    rw [hCoefficient x hx 1 hOne] at hDeriv
    rw [hGauge 2 x hx,hGauge 3 x hx] at hCancel
    exact ⟨hDeriv,hCancel⟩
  · intro i
    have hi : ContDiffOn ℝ ∞ (gauge A₀ i) {x | ‖z4 x‖ < r} := hGaugeSmooth i
    exact hi.congr_mono (fun x hx => (hGauge i x hx).symm) hWNorm
  · intro x hx hz
    obtain ⟨hAxisId,h0,h1⟩ := hAxis x (hWNorm x hx) hz
    change gauge A₀ 0 x = A₀ 0 x at h0
    change gauge A₀ 1 x = A₀ 1 x at h1
    rw [hGauge 0 x hx,hAgree 0 x hx] at h0
    rw [hGauge 1 x hx,hAgree 1 x hx] at h1
    exact ⟨hAxisId,h0,h1⟩

run_cmd recordBoundary "SAME_VOLTERRA_GAUGE_RESTRICTS_TO_ACTUAL_AXIS_BALL"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalLocalAxisConnectionHasSameVolterraRadialGauge
