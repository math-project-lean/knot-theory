import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity
import KnotHolonomy.ProofExecution20261113.S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature
import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisCurvatureInItsOrientedDisks
import KnotHolonomy.ProofExecution20261113.ConstantNativeDeckFramesReadTheActualAxisConnection

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function Module
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalConstantDeckAtlasSuppliesItsAdaptedAxisFrames

universe u

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Coord2 := EuclideanSpace ℝ (Fin 2)
private abbrev Coord4 := S4StereographicMetric.E4
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B919:{label}:NOT_PASS {← IO.monoMsNow}"
  let out ← IO.getStderr
  out.putStrLn message
  out.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e0f0245439b9_B919_BOUNDARIES.log" .append fun log => do
      log.putStrLn message
      log.flush

run_cmd recordBoundary "BEGIN"

private abbrev axisEmbed (y : Coord2) : Coord4 := !₂[y 0, y 1, 0, 0]

private def axisEmbedCLM : Coord2 →L[ℝ] Coord4 :=
  (EuclideanSpace.proj 0 : Coord2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1 : Coord4) +
  (EuclideanSpace.proj 1 : Coord2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1 : Coord4)

private theorem axisEmbedCLM_apply (y : Coord2) : axisEmbedCLM y = axisEmbed y := by
  ext j
  fin_cases j <;> simp [axisEmbedCLM]

private theorem sphere_map_equivariance (c : Bool) (θ : ℝ) (x : Coord4) :
    RoundS4CyclicGeometry.sphereRotate θ (S4StereographicMetric.sphereMap c x) =
      S4StereographicMetric.sphereMap c (RoundS4CyclicGeometry.normalRotate θ x) := by
  have h := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← h.1]
    exact RoundS4CyclicGeometry.chartZero_equivariant θ x
  · rw [← h.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_equivariant θ x

private theorem native_axis_tangent (c : Bool) (y w : Coord2) :
    mfderiv 𝓘(ℝ,Coord2) (𝓡 4) (S4StereographicMetric.sphereMap c ∘ axisEmbed) y w =
      mfderiv 𝓘(ℝ,Coord4) (𝓡 4) (S4StereographicMetric.sphereMap c) (axisEmbed y)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (axisEmbed y)).symm (axisEmbed w)) := by
  have hEmb : (axisEmbedCLM : Coord2 → Coord4) = axisEmbed := funext axisEmbedCLM_apply
  have hD : fderiv ℝ axisEmbed y = axisEmbedCLM := by
    rw [← hEmb]
    exact axisEmbedCLM.fderiv
  have hEmbSmooth : ContMDiff 𝓘(ℝ,Coord2) 𝓘(ℝ,Coord4) ∞ axisEmbed :=
    hEmb ▸ axisEmbedCLM.contDiff.contMDiff
  have hSphere := (S4StereographicMetric.sphereMap_smooth c ∞).mdifferentiableAt
    (x := axisEmbed y) (by simp)
  have hAxis := hEmbSmooth.mdifferentiableAt (x := y) (by simp)
  have hVector : mfderiv 𝓘(ℝ,Coord2) 𝓘(ℝ,Coord4) axisEmbed y w =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (axisEmbed y)).symm (axisEmbed w) := by
    rw [mfderiv_eq_fderiv, hD]
    exact axisEmbedCLM_apply w
  exact (mfderiv_comp_apply y hSphere hAxis w).trans
    (congrArg (fun z => mfderiv 𝓘(ℝ,Coord4) (𝓡 4) (S4StereographicMetric.sphereMap c) (axisEmbed y) z) hVector)

run_cmd recordBoundary "ACTUAL_STEREOGRAPHIC_ROTATION_AND_AXIS_TANGENT_CHAIN"

private theorem fixed_deck_entry
    (E : ASDSectors.NativeSU2Bundle.{u} Sphere) (s : Fin 2 → (p : Sphere) → E.Fiber p)
    {p q : Sphere} (L : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q)
    (h : q = p) (i j : Fin 2) :
    inner ℂ (s i q) (L (s j p)) =
      inner ℂ (s i p)
        ((Eq.mp (congrArg (fun r => E.Fiber p ≃ₗᵢ[ℂ] E.Fiber r) h) L) (s j p)) := by
  cases h
  rfl

private theorem phases_distinct {ν ell : ℕ} {z : ℂ} (hpos : 0 < 2 * ell)
    (hlt : 2 * ell < ν) (hz : IsPrimitiveRoot z ν) : z ^ (-(ell : ℤ)) ≠ z ^ ell := by
  intro he
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp ((hz.norm'_eq_one (by omega)).trans_ne one_ne_zero)
  have he' : (z ^ ell)⁻¹ = z ^ ell := by
    simpa [zpow_neg, zpow_natCast] using he
  have hp : z ^ (2 * ell) = 1 := calc
    _ = z ^ ell * z ^ ell := by rw [two_mul, pow_add]
    _ = (z ^ ell)⁻¹ * z ^ ell := congrArg (fun a : ℂ => a * z ^ ell) he'.symm
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero ell hz₀)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos ((hz.pow_eq_one_iff_dvd _).mp hp))

private theorem diagonal_deck_action {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (s : Fin 2 → V) (D : V → V) (phase : Fin 2 → ℂ)
    (hspan : ∀ z : V, (∑ i, inner ℂ (s i) z • s i) = z)
    (hdiag : (Matrix.of (fun i j : Fin 2 => inner ℂ (s i) (D (s j))) : Mat) = Matrix.diagonal phase)
    (j : Fin 2) : D (s j) = phase j • s j := by
  have hEntry (i : Fin 2) : inner ℂ (s i) (D (s j)) = Matrix.diagonal phase i j :=
    congrArg (fun M : Mat => M i j) hdiag
  calc
    _ = ∑ i : Fin 2, inner ℂ (s i) (D (s j)) • s i := (hspan (D (s j))).symm
    _ = ∑ i : Fin 2, (Matrix.diagonal phase) i j • s i :=
      Finset.sum_congr rfl (fun i _ => congrArg (fun c : ℂ => c • s i) (hEntry i))
    _ = _ := by
      rw [Finset.sum_eq_single j]
      · rw [Matrix.diagonal_apply_eq]
      · intro i _ hne
        rw [Matrix.diagonal_apply_ne _ hne, zero_smul]
      · simp

run_cmd recordBoundary "ORDERED_PHASES_AND_SAME_FIXED_FIBER_DECK_ACTION"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_original_constant_deck_atlas_supplies_its_adapted_axis_frames :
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
let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
let lambda : Fin 2 → ℂ := ![ζ ^ (-(ell : ℤ)),ζ ^ ell];
let τ : K := Matrix.diagonal lambda;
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
let Axis := ↥RoundS4CyclicGeometry.axis;
let d := fun p : Axis => Eq.mp (congrArg (fun y : S => E.Fiber (p : S) ≃ₗᵢ[ℂ] E.Fiber y)
  (RoundS4CyclicGeometry.axis_fixed θ (p : S) p.property)) (lift (p : S));
let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
let proj : (p : Axis) → E.Fiber (p : S) →ₗ[ℂ] E.Fiber (p : S) :=
  fun p => (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
    ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S) →ₗ[ℂ] E.Fiber (p : S));
let E2 := EuclideanSpace ℝ (Fin 2);
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let axis := fun (c : Bool) (x : E2) => S4StereographicMetric.sphereMap c (emb x);
let b₂ := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2);
∀ (c : Bool) (ax : E2 → Axis) (U : Set S) (s : Fin 2 → Sect),
  (∀ y : E2, (ax y : S) = axis c y) →
  IsOpen U → MapsTo R U U →
  (∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) U) →
  (∀ p ∈ U, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) →
  (∀ p ∈ U, Matrix.of (fun i j : Fin 2 =>
    inner ℂ (s i (R p)) (lift p (s j p))) = τ) →
  let W := (axis c) ⁻¹' U;
  IsOpen W ∧ MapsTo (axis c) W U ∧
  (∀ y ∈ W, proj (ax y) (s 0 (ax y : S)) = s 0 (ax y : S) ∧
    proj (ax y) (s 1 (ax y : S)) = 0) ∧
  ∀ y ∈ W, ∀ j : Fin 2,
    let v := mfderiv 𝓘(ℝ,E2) (𝓡 4) (axis c) y (b₂ j);
    Γ s (axis c y) v 0 1 = 0 ∧ Γ s (axis c y) v 1 0 = 0
:= by
  intro E A hA S F E4 K Vec Sect Smooth hLeib hHerm hDet ν ell hPos hLt θ ζ lambda τ R rotate
    lift hDetLift hTransport Γ Axis d eigFirst eigOther proj E2 emb axis b₂ c ax U s
    hAx hU hRU hs hFrame hDeck W
  let N : E4 → S := S4StereographicMetric.sphereMap c
  let O : Set E4 := N ⁻¹' U
  have hN : ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ N := S4StereographicMetric.sphereMap_smooth c ∞
  have hO : IsOpen O := hU.preimage hN.continuous
  have hNMap : MapsTo N O U := fun _ hx => hx
  have hEq : EqOn (R ∘ N) (N ∘ rotate) O := fun x _ => sphere_map_equivariance c θ x
  have hRotate : MapsTo rotate O O := by
    intro x hx
    have hBase : R (N x) = N (rotate x) := hEq hx
    change N (rotate x) ∈ U
    rw [← hBase]
    exact hRU (hNMap hx)
  have hB891 :=
    ConstantNativeDeckFramesReadTheActualAxisConnection.constant_native_deck_frames_read_the_actual_axis_connection
      E A hA hLeib hHerm hDet ν ell hPos hLt lift hDetLift hTransport U s hU hs hFrame
      N O hN hO hNMap hRotate hEq (fun x hx => hDeck (N x) (hNMap hx))
  run_tac liftM (recordBoundary "B891_ON_THE_ENTIRE_PREIMAGE_IN_THE_ACTUAL_CHART")
  have hζ : ζ = Complex.exp (Complex.I * (θ : ℂ)) := by
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ))
    congr 1
    dsimp only [θ]
    push_cast
    ring
  have hPhase₀ : lambda 0 = eigFirst := by
    change ζ ^ (-(ell : ℤ)) = Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ))
    rw [hζ, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hPhase₁ : lambda 1 = eigOther := by
    change ζ ^ ell = Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hPhaseNe : lambda 0 ≠ lambda 1 :=
    phases_distinct hPos hLt (Complex.isPrimitiveRoot_exp ν (hPos.trans hLt).ne')
  have hEigNe : eigFirst ≠ eigOther := by rwa [hPhase₀, hPhase₁] at hPhaseNe
  have hDiagonal (p : Axis) (hp : (p : S) ∈ U) :
      Matrix.of (fun i j : Fin 2 => inner ℂ (s i (p : S)) (d p (s j (p : S)))) = Matrix.diagonal lambda := by
    calc
      _ = Matrix.of (fun i j : Fin 2 => inner ℂ (s i (R (p : S))) (lift (p : S) (s j (p : S)))) := by
        ext i j
        exact (fixed_deck_entry E s (lift (p : S))
          (RoundS4CyclicGeometry.axis_fixed θ (p : S) p.property) i j).symm
      _ = _ := hDeck (p : S) hp
  have hEig (p : Axis) (hp : (p : S) ∈ U) (j : Fin 2) :
      d p (s j (p : S)) = lambda j • s j (p : S) :=
    diagonal_deck_action (fun i => s i (p : S)) (d p) lambda (hFrame (p : S) hp).2.2 (hDiagonal p hp) j
  have hProject (y : E2) (hy : y ∈ W) :
      proj (ax y) (s 0 (ax y : S)) = s 0 (ax y : S) ∧
      proj (ax y) (s 1 (ax y : S)) = 0 := by
    have hp : (ax y : S) ∈ U := by rw [hAx y]; exact hy
    have h₀ : d (ax y) (s 0 (ax y : S)) = eigFirst • s 0 (ax y : S) := by
      rw [← hPhase₀]
      exact hEig (ax y) hp 0
    have h₁ : d (ax y) (s 1 (ax y : S)) = eigOther • s 1 (ax y : S) := by
      rw [← hPhase₁]
      exact hEig (ax y) hp 1
    constructor
    · change (eigFirst - eigOther)⁻¹ • d (ax y) (s 0 (ax y : S)) -
        ((eigFirst - eigOther)⁻¹ * eigOther) • s 0 (ax y : S) = s 0 (ax y : S)
      rw [h₀, smul_smul, ← sub_smul, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.mpr hEigNe), one_smul]
    · change (eigFirst - eigOther)⁻¹ • d (ax y) (s 1 (ax y : S)) -
        ((eigFirst - eigOther)⁻¹ * eigOther) • s 1 (ax y : S) = 0
      rw [h₁, smul_smul, sub_self]
  run_tac liftM (recordBoundary "THE_ACTUAL_PROJECTOR_FIXES_AND_KILLS_ITS_ORDERED_COLUMNS")
  refine ⟨hB891.1, fun _ hy => hy, hProject, ?_⟩
  intro y hy j v
  have hRay := hB891.2.2.1 y hy (b₂ j)
  obtain ⟨hRead, h01, h10, _, _⟩ := hRay
  have hv : v = mfderiv 𝓘(ℝ,E4) (𝓡 4) N (emb y)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (emb y)).symm (emb (b₂ j))) :=
    native_axis_tangent c y (b₂ j)
  rw [hv]
  exact ⟨(congrArg (fun M : K => M 0 1) hRead).symm.trans h01,
    (congrArg (fun M : K => M 1 0) hRead).symm.trans h10⟩


run_cmd recordBoundary "ORIGINAL_PROJECTOR_AND_AXIS_CONNECTION_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalConstantDeckAtlasSuppliesItsAdaptedAxisFrames
