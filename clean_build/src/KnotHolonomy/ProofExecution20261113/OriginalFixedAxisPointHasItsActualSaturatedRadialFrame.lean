import KnotHolonomy.ProofExecution20261113.OriginalPhysicalTubeCoefficientsSatisfyTheirVariableDeckLaw
import KnotHolonomy.ProofExecution20261113.OriginalAxisDeckEigenbasisReadsInTheSamePhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalAxisAdaptedRadialFrameHasThePrescribedDeckMatrix
import KnotHolonomy.ProofExecution20261113.OriginalFundamentalUnitaryColumnsGiveItsDeterminantOneFrame
import KnotHolonomy.ProofExecution20261113.OriginalAxisBallOverlapsAreRadiallyStableAndQuotientSaturated
import KnotHolonomy.ProofExecution20261113.OriginalAxisGaugeCreatesItsActualNativeFrame

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedAxisPointHasItsActualSaturatedRadialFrame

universe u

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Coord := S4StereographicMetric.E4

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B885:{label}:NOT_PASS {← IO.monoMsNow}"
  let out ← IO.getStderr
  out.putStrLn message
  out.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5d1e33370a72_B885_BOUNDARIES.log" .append fun log => do
      log.putStrLn message
      log.flush

run_cmd recordBoundary "BEGIN"

private theorem rotation_preserves_axis_ball (θ : ℝ) (c : Coord) (r : ℝ)
    (h₂ : c 2 = 0) (h₃ : c 3 = 0) :
    MapsTo (RoundS4CyclicGeometry.normalRotate θ) (Metric.ball c r) (Metric.ball c r) := by
  intro x hx
  have hSub : RoundS4CyclicGeometry.normalRotate θ x - c =
      RoundS4CyclicGeometry.normalRotate θ (x - c) := by
    ext i
    fin_cases i <;> simp [RoundS4CyclicGeometry.normalRotate, PiLp.sub_apply, h₂, h₃]
  change dist (RoundS4CyclicGeometry.normalRotate θ x) c < r
  rw [dist_eq_norm, hSub, RoundS4CyclicGeometry.normalRotate_norm, ← dist_eq_norm]
  exact hx

private theorem image_of_small_neighborhood_open (N : Coord → Sphere) (P : Sphere → Coord)
    {D W : Set Coord} (hImage : IsOpen (N '' D)) (hP : ContinuousOn P (N '' D))
    (hLeft : ∀ x ∈ D, P (N x) = x) (hRight : ∀ p ∈ N '' D, N (P p) = p)
    (hW : IsOpen W) (hSub : W ⊆ D) : IsOpen (N '' W) := by
  have hEq : N '' W = (N '' D) ∩ P ⁻¹' W := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hSub hx, rfl⟩, ?_⟩
      change P (N x) ∈ W
      rwa [hLeft x (hSub hx)]
    · rintro ⟨hp, hpW⟩
      exact ⟨P p, hpW, hRight p hp⟩
  rw [hEq]
  exact hP.isOpen_inter_preimage hImage hW

private theorem rotation_multiples_preserve {U : Set Sphere} (θ : ℝ)
    (hRot : MapsTo (RoundS4CyclicGeometry.sphereRotate θ) U U) (k : ℕ) :
    MapsTo (RoundS4CyclicGeometry.sphereRotate ((k : ℝ) * θ)) U U := by
  induction k with
  | zero =>
      intro p hp
      simpa only [Nat.cast_zero, zero_mul, RoundS4CyclicGeometry.sphereRotate_zero] using hp
  | succ k ih =>
      intro p hp
      rw [Nat.cast_succ, add_mul, one_mul, ← RoundS4CyclicGeometry.sphereRotate_add]
      exact ih (hRot hp)

run_cmd recordBoundary "ORIGINAL_AXIS_BALL_OPENNESS_AND_ROTATION_ITERATES"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_original_fixed_axis_point_has_its_actual_saturated_radial_frame :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (_hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Sect := (p : S) → E.Fiber p;
let Smooth := fun (s : Sect) =>
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s p));
(∀ (f : S → ℂ) (s : Sect), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f → Smooth s →
    ∀ (p : S) (v : Vec p),
      A (fun q => f q • s q) p v = f p • A s p v + (mvfderiv (𝓡 4) f p v) • s p) →
(∀ s t : Sect, Smooth s → Smooth t → ∀ (p : S) (v : Vec p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
      inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)) →
(∀ s t : Sect, Smooth s → Smooth t → ∀ (p : S) (v : Vec p),
    mvfderiv (𝓡 4) (fun q => E.determinant q ![s q, t q]) p v =
      E.determinant p ![A s p v, t p] + E.determinant p ![s p, A t p v]) →
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
let θ := 2 * Real.pi / (ν : ℝ);
let R := RoundS4CyclicGeometry.sphereRotate θ;
let rotate := RoundS4CyclicGeometry.normalRotate θ;
∀ (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
(∀ (p : S) (v w : E.Fiber p), E.determinant (R p) ![lift p v, lift p w] =
    E.determinant p ![v, w]) →
(∀ σ : Sect, Smooth σ → ∃ τ : Sect, Smooth τ ∧
    (∀ p : S, τ (R p) = lift p (σ p)) ∧
    ∀ (p : S) (v : Vec p),
      A τ (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = lift p (A σ p v)) →
let Γ := fun (s : Fin 2 → Sect) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let push := fun (N : E4 → S) (x v : E4) =>
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
let E2 := EuclideanSpace ℝ (Fin 2);
let Axis := ↥RoundS4CyclicGeometry.axis;
let τ : K := Matrix.diagonal ![(Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))) ^ (-(ell : ℤ)),
  (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))) ^ ell];
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let radial := fun x : E4 => (!₂[0,0,x 2,x 3] : E4);
let scale := fun (t : ℝ) (x : E4) => (!₂[x 0,x 1,t * x 2,t * x 3] : E4);
let d : (p : Axis) → E.Fiber (p : S) ≃ₗᵢ[ℂ] E.Fiber (p : S) := fun p =>
  Eq.mp (congrArg (fun q : S => E.Fiber (p : S) ≃ₗᵢ[ℂ] E.Fiber q)
    (RoundS4CyclicGeometry.axis_fixed θ (p : S) p.property)) (lift (p : S));
(∀ p : Axis, ∃ e : Module.Basis (Fin 2) ℂ (E.Fiber (p : S)),
  d p (e 0) = Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) • e 0 ∧
  d p (e 1) = Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) • e 1) →
∀ (q : ContinuousMap S S),
  (∀ x y : S, q x = q y ↔ ∃ k : ℕ, k < ν ∧
    y = RoundS4CyclicGeometry.sphereRotate ((k : ℝ) * θ) x) →
  ∀ (N : E4 → S) (P : S → E4) (D : Set E4),
    ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ N → IsOpen D → IsOpen (N '' D) →
    ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ P (N '' D) →
    (∀ x ∈ D, P (N x) = x) → (∀ p ∈ N '' D, P p ∈ D ∧ N (P p) = p) →
    EqOn (R ∘ N) (N ∘ rotate) D →
    (∀ y : E2, emb y ∈ D → N (emb y) ∈ RoundS4CyclicGeometry.axis) →
    ∀ y₀ : E2, emb y₀ ∈ D →
      ∃ (r : ℝ) (s : Fin 2 → Sect), 0 < r ∧ r < Real.pi / 2 ∧
        let W := Metric.ball (emb y₀) r;
        let U := N '' W;
        W ⊆ D ∧ IsOpen U ∧ N (emb y₀) ∈ U ∧
        (∀ x ∈ W, ∀ t ∈ Set.Icc (0 : ℝ) 1, scale t x ∈ W) ∧ MapsTo rotate W W ∧
        (∀ p ∈ U, ∀ p' : S, q p = q p' → p' ∈ U) ∧
        (∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
          (fun p => Bundle.TotalSpace.mk' F p (s i p)) U) ∧
        (∀ p ∈ U, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
          E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
          ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) ∧
        (∀ p ∈ U, Matrix.of (fun i j : Fin 2 => inner ℂ (s i (R p)) (lift p (s j p))) = τ) ∧
        ∀ x ∈ W, Γ s (N x) (push N x (radial x)) = 0
:= by
  intro E A hA S F E4 K Vec Sect Smooth hComplex hHermitian hDetConnection
    ν ell hEll hLt θ R rotate lift hDetLift hTransport Γ push E2 Axis τ emb radial scale d hEigen
    q hFibres N P D hN hD hImageD hP hLeft hRight hEquiv hAxis y₀ hy₀
  let p₀ : S := N (emb y₀)
  let U₀ := (S4LocalTwistedCharts.fundamentalChart E p₀).baseSet
  let sUnit := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E p₀
  let detUnit (p : S) := E.determinant p ![sUnit 0 p, sUnit 1 p]
  let s₀ : Fin 2 → Sect := fun i p => if i = 0 then sUnit i p else (detUnit p)⁻¹ • sUnit i p
  obtain ⟨hU₀, hp₀, _, hs₀, hB880Point⟩ :=
    OriginalFundamentalUnitaryColumnsGiveItsDeterminantOneFrame.the_original_fundamental_unitary_columns_give_its_determinant_one_frame
      E p₀
  have hFrame₀ (p : S) (hp : p ∈ U₀) := (hB880Point p hp).2
  have hOpenSource : IsOpen (D ∩ N ⁻¹' U₀) := hD.inter (hU₀.preimage hN.continuous)
  obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp hOpenSource (emb y₀) ⟨hy₀, hp₀⟩
  let O := Metric.ball (emb y₀) ρ
  have hO : IsOpen O := Metric.isOpen_ball
  have hyO : emb y₀ ∈ O := Metric.mem_ball_self hρ
  have hOD : O ⊆ D := fun _ hx => (hBall hx).1
  have hNO : MapsTo N O U₀ := fun _ hx => (hBall hx).2
  have hRotO : MapsTo rotate O O := rotation_preserves_axis_ball θ (emb y₀) ρ rfl rfl
  have hEquivO : EqOn (R ∘ N) (N ∘ rotate) O := hEquiv.mono hOD
  run_tac liftM (recordBoundary "B880_ACTUAL_DETERMINANT_ONE_FRAME_ON_INVARIANT_SMALL_BALL")
  let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4)
  let a : Fin 4 → E4 → K := fun i x => Γ s₀ (N x) (push N x (b i))
  let δ : E4 → K := fun x => Matrix.of
    (fun i j : Fin 2 => inner ℂ (s₀ i (R (N x))) (lift (N x) (s₀ j (N x))))
  let read (g : Fin 4 → E4 → K) (x v : E4) := ∑ i : Fin 4, v i • g i x
  obtain ⟨ha, hLie, hδ, hδSU, hReadA, hDeckA⟩ :=
    OriginalPhysicalTubeCoefficientsSatisfyTheirVariableDeckLaw.the_original_physical_tube_coefficients_satisfy_their_variable_deck_law
      E A hA hComplex hHermitian hDetConnection θ lift hDetLift hTransport
      U₀ s₀ hU₀ hs₀ hFrame₀ N O hN hO hNO hRotO hEquivO
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))
  let phase : Fin 2 → ℂ := ![ζ ^ (-(ell : ℤ)), ζ ^ ell]
  have hSpectrum :=
    OriginalAxisDeckEigenbasisReadsInTheSamePhysicalFrame.the_original_axis_deck_eigenbasis_reads_in_the_same_physical_frame
      E ν ell hEll hLt lift hEigen U₀ s₀
      (fun p hp => ⟨(hFrame₀ p hp).1, (hFrame₀ p hp).2.2⟩)
  have hAtAxis (y : E2) (hy : emb y ∈ O) :
      ∃ e : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
        ∀ i : Fin 2, (δ (emb y)).mulVec (e i) = phase i • e i := by
    let p : Axis := ⟨N (emb y), hAxis y (hOD hy)⟩
    exact (hSpectrum.2.2 p (hNO hy)).2.1
  run_tac liftM (recordBoundary "B874_ACTUAL_DECK_COEFFICIENTS_AND_B875_ORDERED_EIGENPHASES")
  obtain ⟨r, H, V, hr, hπ, hWO, hScaleW, hRotW, _, _, _, _, hTSmooth, hTSU, _, hRad, hDeckT, hReadRad, _⟩ :=
    OriginalAxisAdaptedRadialFrameHasThePrescribedDeckMatrix.the_original_axis_adapted_radial_frame_has_the_prescribed_deck_matrix
      ν ell hEll hLt O hO hRotO a δ ha hLie hδ hδSU hDeckA hAtAxis y₀ hyO
  let W := Metric.ball (emb y₀) r
  let U := N '' W
  let T : E4 → K := fun x => H !₂[x 0, x 1] * V 1 x
  have hWD : W ⊆ D := hWO.trans hOD
  have hUW : U ⊆ N '' D := Set.image_mono hWD
  have hOpenW : IsOpen W := Metric.isOpen_ball
  have hOpenU : IsOpen U :=
    image_of_small_neighborhood_open N P hImageD hP.continuousOn hLeft
      (fun p hp => (hRight p hp).2) hOpenW hWD
  let s : Fin 2 → Sect := fun j p => ∑ i : Fin 2, T (P p) i j • s₀ i p
  obtain ⟨hs, hFrame, hRotU, _, hDeck, hΓ⟩ :=
    OriginalAxisGaugeCreatesItsActualNativeFrame.the_original_axis_gauge_creates_its_actual_native_frame
      E A hA hComplex θ τ lift U₀ s₀ hU₀ hs₀ hFrame₀
      N P W hOpenW (hNO.mono_left hWO) hN hOpenU (hP.mono hUW)
      (fun x hx => hLeft x (hWD hx)) hRotW (hEquiv.mono hWD) T hTSmooth hTSU hDeckT
  run_tac liftM (recordBoundary "B876_GAUGE_REALIZED_IN_THE_SAME_B884_NATIVE_FRAME")
  have hSat (p : S) (hp : p ∈ U) (p' : S) (hq : q p = q p') : p' ∈ U := by
    obtain ⟨k, _, hk⟩ := (hFibres p p').mp hq
    rw [hk]
    exact rotation_multiples_preserve θ hRotU k hp
  have hCenter : N (emb y₀) ∈ U := ⟨emb y₀, Metric.mem_ball_self hr, rfl⟩
  refine ⟨r, s, hr, hπ, hWD, hOpenU, hCenter, hScaleW, hRotW, hSat, hs, hFrame, hDeck, ?_⟩
  intro x hx
  have hZero := hReadRad x hx (radial x)
  rw [hRad x hx, hReadA x (radial x), mul_add, ← mul_assoc] at hZero
  exact (hΓ x hx (radial x)).trans hZero.symm


run_cmd recordBoundary "ACTUAL_SATURATED_RADIAL_FRAME_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFixedAxisPointHasItsActualSaturatedRadialFrame
