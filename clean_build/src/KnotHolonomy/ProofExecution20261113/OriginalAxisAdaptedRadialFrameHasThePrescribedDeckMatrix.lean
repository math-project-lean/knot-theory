import KnotHolonomy.ProofExecution20261113.OriginalNormalTransportMakesTheActualDeckMatrixConstant
import KnotHolonomy.ProofExecution20261113.OriginalLocalAxisConnectionHasSameVolterraRadialGauge
import KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisProjectionGivesItsAdaptedLocalFrame
import KnotHolonomy.ProofExecution20261113.OriginalAxisFrameChangePreservesTheDeckConnectionLaw

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisAdaptedRadialFrameHasThePrescribedDeckMatrix

private abbrev X := S4StereographicMetric.E4
private abbrev Axis := EuclideanSpace ℝ (Fin 2)
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev OneForm := Fin 4 → X → KMat

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B876:{label}:NOT_PASS {← IO.monoMsNow}"
  let e ← IO.getStderr
  e.putStrLn message
  e.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bdb70ff6df0c_B876_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev baseCoordinates (x : X) : Axis := !₂[x 0,x 1]
private abbrev axisEmbed (y : Axis) : X := !₂[y 0,y 1,0,0]
private abbrev scaleNormal (t : ℝ) (x : X) : X := !₂[x 0,x 1,t * x 2,t * x 3]
private abbrev radialVector (x : X) : X := !₂[0,0,x 2,x 3]
private abbrev normalCoord (x : X) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I

private theorem base_embed (y : Axis) : baseCoordinates (axisEmbed y) = y := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private theorem base_rotate (θ : ℝ) (x : X) :
    baseCoordinates (RoundS4CyclicGeometry.normalRotate θ x) = baseCoordinates x := rfl

private theorem zero_scale (x : X) : scaleNormal 0 x = axisEmbed (baseCoordinates x) := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp

private theorem rotate_embed (θ : ℝ) (y : Axis) :
    RoundS4CyclicGeometry.normalRotate θ (axisEmbed y) = axisEmbed y := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [RoundS4CyclicGeometry.normalRotate]

private theorem embed_normal_zero (y : Axis) : normalCoord (axisEmbed y) = 0 := by
  simp [normalCoord]

private abbrev readForm (a : OneForm) (x v : X) : KMat :=
  ∑ i : Fin 4, v i • a i x

private theorem radial_read (a : OneForm) (x : X) :
    readForm a x (radialVector x) = x 2 • a 2 x + x 3 • a 3 x := by
  unfold readForm
  rw [Fin.sum_univ_four]
  change (0 : ℝ) • a 0 x + (0 : ℝ) • a 1 x + x 2 • a 2 x + x 3 • a 3 x = _
  simp only [zero_smul, zero_add]

private def matrixProduct : KMat →L[ℝ] KMat →L[ℝ] KMat :=
  (LinearMap.mul ℝ KMat).toContinuousBilinearMap

private theorem matrix_smooth {D : Set X} {f g : X → KMat} (hf : ContDiffOn ℝ ∞ f D)
    (hg : ContDiffOn ℝ ∞ g D) : ContDiffOn ℝ ∞ (fun x => f x * g x) D :=
  (show ContDiff ℝ ∞ (fun p : KMat × KMat => p.1 * p.2) from
    matrixProduct.isBoundedBilinearMap.contDiff).comp₂_contDiffOn hf hg

private theorem matrix_direction {f g : X → KMat} {x v : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + fderiv ℝ f x v * g x :=
  congrArg (fun L : X →L[ℝ] KMat => L v)
    (matrixProduct.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv

private theorem differentiable_at_open {D : Set X} (hD : IsOpen D) {f : X → KMat}
    (hf : ContDiffOn ℝ ∞ f D) {x : X} (hx : x ∈ D) :
    DifferentiableAt ℝ f x := ((hf x hx).contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)

private theorem left_unitary {M : KMat} (hM : M ∈ SU) : M.conjTranspose * M = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hM).1

private theorem read_product (S h α dS dh : KMat) (hs : S.conjTranspose * S = 1) :
    h.conjTranspose * ((S.conjTranspose * (α * S + dS)) * h + dh) =
      (S * h).conjTranspose * (α * (S * h) + (S * dh + dS * h)) := by
  rw [Matrix.conjTranspose_mul]
  simp only [mul_add, add_mul, mul_assoc]
  have hcancel : S.conjTranspose * (S * dh) = dh := by rw [← mul_assoc, hs, one_mul]
  rw [hcancel]
  abel

private theorem conjugate_product_deck (S h Srot hrot δ : KMat) :
    (Srot * hrot).conjTranspose * δ * (S * h) =
      hrot.conjTranspose * (Srot.conjTranspose * δ * S) * h := by
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]

run_cmd recordBoundary "LITERAL_AXIS_COORDINATES_AND_COMPOSITE_FRAME_CALCULUS"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_original_axis_adapted_radial_frame_has_the_prescribed_deck_matrix :
let E4 := S4StereographicMetric.E4;
let E2 := EuclideanSpace ℝ (Fin 2);
let F := Fin 2 → ℂ;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let scale := fun (t : ℝ) (x : E4) => (!₂[x 0,x 1,t * x 2,t * x 3] : E4);
let radial := fun x : E4 => (!₂[0,0,x 2,x 3] : E4);
let read := fun (a : OneForm) (x v : E4) => ∑ i : Fin 4, v i • a i x;
let time := Set.Icc (0 : ℝ) 1;
let mid := Set.Ioo (0 : ℝ) 1;
let gauge := fun (S : E4 → K) (a : OneForm) (i : Fin 4) (x : E4) =>
  (S x).conjTranspose * a i x * S x + (S x).conjTranspose * fderiv ℝ S x (b i);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let lambda : Fin 2 → ℂ := ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  let τ : K := Matrix.diagonal lambda;
  let θ := 2 * Real.pi / (ν : ℝ);
  let rotate := RoundS4CyclicGeometry.normalRotate θ;
  ∀ (O : Set E4), IsOpen O → MapsTo rotate O O →
    ∀ (a : OneForm) (δ : E4 → K),
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (a i) O) →
      (∀ x ∈ O, ∀ i : Fin 4, (a i x).conjTranspose = -(a i x) ∧ Matrix.trace (a i x) = 0) →
      ContDiffOn ℝ ∞ δ O → (∀ x ∈ O, δ x ∈ G) →
      (∀ x ∈ O, ∀ v : E4,
        read a (rotate x) (rotate v) * δ x + fderiv ℝ δ x v = δ x * read a x v) →
      (∀ y : E2, emb y ∈ O → ∃ e : Module.Basis (Fin 2) ℂ F,
        ∀ i : Fin 2, (δ (emb y)).mulVec (e i) = (lambda i) • e i) →
      ∀ y₀ : E2, emb y₀ ∈ O →
        ∃ (r : ℝ) (H : E2 → K) (U : ℝ → E4 → K),
          0 < r ∧ r < Real.pi / 2 ∧
          let W := Metric.ball (emb y₀) r;
          let Hup := fun x : E4 => H (base x);
          let h := fun x : E4 => U 1 x;
          let T := fun x : E4 => Hup x * h x;
          let AH := gauge Hup a;
          let AR := gauge h AH;
          W ⊆ O ∧ (∀ x ∈ W, ∀ t ∈ time, scale t x ∈ W) ∧ MapsTo rotate W W ∧
          ContDiffOn ℝ ∞ Hup W ∧ (∀ x ∈ W, Hup x ∈ G ∧ fderiv ℝ Hup x (radial x) = 0) ∧
          (∀ x ∈ W, (Hup x).conjTranspose * δ (scale 0 x) * Hup x = τ) ∧
          (∀ x ∈ W, Continuous (fun t => U t x) ∧ U 0 x = 1 ∧
            (∀ t ∈ time, U t x ∈ G) ∧
            ∀ t ∈ mid, HasDerivAt (fun s => U s x)
              (-(read AH (scale t x) (radial x)) * U t x) t) ∧
          ContDiffOn ℝ ∞ T W ∧ (∀ x ∈ W, T x ∈ G) ∧
          (∀ i : Fin 4, ContDiffOn ℝ ∞ (AR i) W) ∧
          (∀ x ∈ W, read AR x (radial x) = 0) ∧
          (∀ x ∈ W, (T (rotate x)).conjTranspose * δ x * T x = τ) ∧
          (∀ x ∈ W, ∀ v : E4,
            read AR x v = (T x).conjTranspose * (read a x v * T x + fderiv ℝ T x v)) ∧
          ∀ x ∈ W, ∀ v : E4, read AR (rotate x) (rotate v) = τ * read AR x v * τ.conjTranspose
:= by
  intro E4 E2 F K G OneForm basis base emb scale radial read time mid gauge
    ν ell hEll hLt ζ lambda τ θ rotate O hO hRot a δ ha hLie hδ hδSU hConn hEig y₀ hy₀
  obtain ⟨_, J, H, _, _, _, hyJ, _, _, hAxis, hOpenD, hHS, hHPoint, hHScale⟩ :=
    OriginalOrderedAxisProjectionGivesItsAdaptedLocalFrame.the_original_ordered_axis_projection_gives_its_adapted_local_frame
      ν ell hEll hLt O hO δ hδ hδSU hEig y₀ hy₀
  let D : Set X := O ∩ base ⁻¹' J
  let Hup : X → KMat := fun x => H (base x)
  let δH : X → KMat := fun x => (Hup (rotate x)).conjTranspose * δ x * Hup x
  let AH : OneForm := gauge Hup a
  have hDsub : D ⊆ O := inter_subset_left
  have hRotD : MapsTo rotate D D := by
    intro x hx
    refine ⟨hRot hx.1, ?_⟩
    change base (rotate x) ∈ J
    have he : base (rotate x) = base x := base_rotate θ x
    rw [he]
    exact hx.2
  have hCenterD : emb y₀ ∈ D := by
    refine ⟨hy₀, ?_⟩
    change base (emb y₀) ∈ J
    have he : base (emb y₀) = y₀ := base_embed y₀
    rwa [he]
  have hAdapt :=
    OriginalAxisFrameChangePreservesTheDeckConnectionLaw.the_original_axis_frame_change_preserves_the_deck_connection_law
      D hOpenD θ hRotD a δ Hup (fun i => (ha i).mono hDsub)
      (fun x hx => hLie x hx.1) (hδ.mono hDsub) hHS
      (fun x hx => ⟨hδSU x hx.1, (hHPoint x hx).1⟩) (fun x hx => hConn x hx.1)
  have hAHS : ∀ i : Fin 4, ContDiffOn ℝ ∞ (AH i) D := hAdapt.2.1
  have hAHLie (x : X) (hx : x ∈ D) (i : Fin 4) :
      (AH i x).conjTranspose = -(AH i x) ∧ Matrix.trace (AH i x) = 0 := hAdapt.2.2.1 x hx i
  have hδHS : ContDiffOn ℝ ∞ δH D := hAdapt.2.2.2.1
  have hδHSU (x : X) (hx : x ∈ D) : δH x ∈ G := hAdapt.2.2.2.2.1 x hx
  have hFixLaw (x : X) (hx : x ∈ D) (he : rotate x = x) :
      δH x = (Hup x).conjTranspose * δ x * Hup x := hAdapt.2.2.2.2.2.1 x hx he
  have hAHConn (x : X) (hx : x ∈ D) (v : X) :
      read AH (rotate x) (rotate v) * δH x + fderiv ℝ δH x v =
        δH x * read AH x v := hAdapt.2.2.2.2.2.2 x hx v
  have hReadH (x : X) (hx : x ∈ D) (v : X) :
      read AH x v = (Hup x).conjTranspose * (read a x v * Hup x + fderiv ℝ Hup x v) :=
    (hAdapt.1 x hx v).2.2
  run_tac do liftM (recordBoundary "B868_ACTUAL_AXIS_FRAME_IN_B869_CONNECTION_LAW")
  obtain ⟨r, hr, hrLt, hWD, _, hScaleW, hRotAll, _, _, U, _, _, _, _, _, hODE, hhS,
    hUSU, _, hRadial, hARS, _⟩ :=
    OriginalLocalAxisConnectionHasSameVolterraRadialGauge.the_original_local_axis_connection_has_same_volterra_radial_gauge
      D hOpenD AH hAHS hAHLie (emb y₀) hCenterD (embed_normal_zero y₀)
  let W : Set X := Metric.ball (emb y₀) r
  let h : X → KMat := fun x => U 1 x
  let T : X → KMat := fun x => Hup x * h x
  let AR : OneForm := gauge h AH
  have hWO : W ⊆ O := hWD.trans hDsub
  have hWOpen : IsOpen W := Metric.isOpen_ball
  have hRotW : MapsTo rotate W W := hRotAll θ
  have hHU : ContDiffOn ℝ ∞ Hup W := hHS.mono hWD
  have hAxisValue (x : X) (hx : x ∈ W) :
      (Hup x).conjTranspose * δ (scale 0 x) * Hup x = τ := by
    have he : scale 0 x = emb (base x) := zero_scale x
    rw [he]
    exact (hAxis (base x) (hWD hx).2).2.2.2
  have ht0 : (0 : ℝ) ∈ time := ⟨le_rfl, zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ time := ⟨zero_le_one, le_rfl⟩
  have hδZero (x : X) (hx : x ∈ W) : δH (scale 0 x) = τ := by
    have he : scale 0 x = emb (base x) := zero_scale x
    have hFix : rotate (scale 0 x) = scale 0 x := by
      rw [he]
      exact rotate_embed θ (base x)
    calc
      _ = (Hup (scale 0 x)).conjTranspose * δ (scale 0 x) * Hup (scale 0 x) :=
        hFixLaw _ (hWD (hScaleW x hx 0 ht0)) hFix
      _ = _ := by
        have hScale : Hup (scale 0 x) = Hup x := hHScale 0 x
        rw [hScale]
        exact hAxisValue x hx
  have hτ : τ ∈ G := by
    have hcW : emb y₀ ∈ W := Metric.mem_ball_self hr
    rw [← hδZero (emb y₀) hcW]
    exact hδHSU _ (hWD (hScaleW _ hcW 0 ht0))
  have hhSU (x : X) (hx : x ∈ W) : h x ∈ G := hUSU x hx 1 ht1
  run_tac do liftM (recordBoundary "B867_SAME_VOLTERRA_SOLUTION_ON_THE_ACTUAL_BALL")
  have hTransport :=
    OriginalNormalTransportMakesTheActualDeckMatrixConstant.the_original_normal_transport_makes_the_actual_deck_matrix_constant
      W hWOpen hScaleW θ hRotW AH δH (fun x hx => hAHLie x (hWD hx))
      (hδHS.mono hWD) (fun x hx => hδHSU x (hWD hx)) (fun x hx => hAHConn x (hWD hx))
      U hODE hhS
  have hDeck (x : X) (hx : x ∈ W) : (T (rotate x)).conjTranspose * δ x * T x = τ := by
    calc
      _ = (h (rotate x)).conjTranspose * δH x * h x := conjugate_product_deck _ _ _ _ _
      _ = δH (scale 0 x) := hTransport.2.1 x hx
      _ = _ := hδZero x hx
  have hRadFrame :=
    OriginalAxisFrameChangePreservesTheDeckConnectionLaw.the_original_axis_frame_change_preserves_the_deck_connection_law
      W hWOpen θ hRotW AH δH h (fun i => (hAHS i).mono hWD)
      (fun x hx => hAHLie x (hWD hx)) (hδHS.mono hWD) hhS
      (fun x hx => ⟨hδHSU x (hWD hx), hhSU x hx⟩) (fun x hx => hAHConn x (hWD hx))
  have hExactRead (x : X) (hx : x ∈ W) (v : X) :
      read AR x v = (T x).conjTranspose * (read a x v * T x + fderiv ℝ T x v) := by
    have hR : read AR x v = (h x).conjTranspose * (read AH x v * h x + fderiv ℝ h x v) :=
      (hRadFrame.1 x hx v).2.2
    have hTDer : fderiv ℝ T x v = Hup x * fderiv ℝ h x v + fderiv ℝ Hup x v * h x :=
      matrix_direction (differentiable_at_open hWOpen hHU hx) (differentiable_at_open hWOpen hhS hx)
    rw [hR, hReadH x (hWD hx) v, hTDer]
    exact read_product (Hup x) (h x) (read a x v) (fderiv ℝ Hup x v) (fderiv ℝ h x v)
      (left_unitary (hHPoint x (hWD hx)).1)
  run_tac do liftM (recordBoundary "B866_SAME_DECK_AND_TWO_B869_READ_LAWS_COMPOSE")
  refine ⟨r, H, U, hr, hrLt, hWO, hScaleW, hRotW, hHU,
    fun x hx => hHPoint x (hWD hx), hAxisValue, ?_, matrix_smooth hHU hhS,
    fun x hx => G.mul_mem (hHPoint x (hWD hx)).1 (hhSU x hx), hARS, ?_, hDeck, hExactRead, ?_⟩
  · intro x hx
    exact ⟨(hODE x hx).1, (hODE x hx).2.1, hUSU x hx, (hODE x hx).2.2⟩
  · intro x hx
    exact (radial_read AR x).trans (hRadial x hx).2
  · exact hTransport.2.2 τ hτ hδZero

run_cmd recordBoundary "ACTUAL_ADAPTED_RADIAL_FRAME_DECK_AND_CONNECTION_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAxisAdaptedRadialFrameHasThePrescribedDeckMatrix
