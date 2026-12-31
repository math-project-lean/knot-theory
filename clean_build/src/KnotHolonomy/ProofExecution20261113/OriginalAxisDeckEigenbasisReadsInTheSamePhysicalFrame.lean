import KnotHolonomy.ProofExecution20261113.S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisProjectionGivesItsAdaptedLocalFrame

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisDeckEigenbasisReadsInTheSamePhysicalFrame

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B875:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B774_B868"

private theorem fixed_entry
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (s : Fin 2 → (p : S4StereographicMetric.S4) → E.Fiber p)
    {p q : S4StereographicMetric.S4} (L : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q)
    (h : q = p) (i j : Fin 2) :
    inner ℂ (s i q) (L (s j p)) =
      inner ℂ (s i p)
        ((Eq.mp (congrArg (fun r => E.Fiber p ≃ₗᵢ[ℂ] E.Fiber r) h) L) (s j p)) := by
  cases h
  rfl

private def frameCoordinates {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : Fin 2 → V) (horth : Orthonormal ℂ f) (hspan : ∀ z : V, ∑ i, inner ℂ (f i) z • f i = z) :
    V ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun z i := inner ℂ (f i) z
  invFun c := ∑ i, c i • f i
  left_inv := hspan
  right_inv c := funext (horth.inner_right_fintype c)
  map_add' z w := funext fun i => inner_add_right (f i) z w
  map_smul' c z := funext fun i => inner_smul_right_eq_smul (f i) z c

private theorem frame_mulVec {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : Fin 2 → V) (hspan : ∀ z : V, ∑ i, inner ℂ (f i) z • f i = z)
    (D : V →ₗ[ℂ] V) (z : V) :
    (Matrix.of (fun i j : Fin 2 => inner ℂ (f i) (D (f j)))).mulVec (fun i => inner ℂ (f i) z) =
      (fun i => inner ℂ (f i) (D z)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  calc
    (∑ j : Fin 2, inner ℂ (f i) (D (f j)) * inner ℂ (f j) z) =
        ∑ j : Fin 2, inner ℂ (f i) (D (inner ℂ (f j) z • f j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, inner_smul_right, mul_comm]
    _ = inner ℂ (f i) (D z) := by rw [← inner_sum, ← map_sum, hspan]

run_cmd recordBoundary "EXACT_DEPENDENT_FIXED_POINT_AND_FRAME_COORDINATES"

theorem the_original_axis_deck_eigenbasis_reads_in_the_same_physical_frame :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
let S := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let F := Fin 2 → ℂ;
let K := Matrix (Fin 2) (Fin 2) ℂ;
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let lambda : Fin 2 → ℂ := ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
    let d : (p : Axis) → E.Fiber (p : S) ≃ₗᵢ[ℂ] E.Fiber (p : S) := fun p =>
      Eq.mp (congrArg (fun q : S => E.Fiber (p : S) ≃ₗᵢ[ℂ] E.Fiber q)
        (RoundS4CyclicGeometry.axis_fixed θ (p : S) p.property)) (lift (p : S));
    (∀ p : Axis, ∃ e : Module.Basis (Fin 2) ℂ (E.Fiber (p : S)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    ∀ (O : Set S) (s : Fin 2 → (p : S) → E.Fiber p),
      (∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
        ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) →
      let read := fun (p : Axis) (z : E.Fiber (p : S)) (i : Fin 2) => inner ℂ (s i (p : S)) z;
      let δ := fun p : S => Matrix.of (fun i j : Fin 2 => inner ℂ (s i (R p)) (lift p (s j p)));
      let α := (eigFirst - eigOther)⁻¹;
      let proj := fun (p : Axis) => α • (d p).toLinearEquiv.toLinearMap -
        ((α * eigOther) • (LinearMap.id : E.Fiber (p : S) →ₗ[ℂ] E.Fiber (p : S)));
      let P := fun p : Axis => (lambda 0 - lambda 1)⁻¹ • (δ (p : S) - (lambda 1) • (1 : K));
      lambda 0 = eigFirst ∧ lambda 1 = eigOther ∧
      ∀ p : Axis, (p : S) ∈ O →
        (∀ z : E.Fiber (p : S), (δ (p : S)).mulVec (read p z) = read p (d p z)) ∧
        (∃ e : Module.Basis (Fin 2) ℂ F,
          ∀ i : Fin 2, (δ (p : S)).mulVec (e i) = (lambda i) • e i) ∧
        ∀ z : E.Fiber (p : S), (P p).mulVec (read p z) = read p (proj p z)
:= by
  intro E _ _ _ _ ν ell _ _ θ R ζ lambda eigFirst eigOther lift d hEig O s hs read δ α proj P
  have hζ : ζ = Complex.exp (Complex.I * (θ : ℂ)) := by
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ))
    congr 1
    dsimp only [θ]
    push_cast
    ring
  have h0 : lambda 0 = eigFirst := by
    change ζ ^ (-(ell : ℤ)) = Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ))
    rw [hζ, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have h1 : lambda 1 = eigOther := by
    change ζ ^ ell = Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  refine ⟨h0, h1, ?_⟩
  intro p hp
  obtain ⟨horth, hspan⟩ := hs (p : S4StereographicMetric.S4) hp
  have hm : δ (p : S4StereographicMetric.S4) =
      Matrix.of (fun i j : Fin 2 => inner ℂ (s i (p : S4StereographicMetric.S4))
        (d p (s j (p : S4StereographicMetric.S4)))) := by
    apply Matrix.ext
    intro i j
    exact fixed_entry E s (lift (p : S4StereographicMetric.S4))
      (RoundS4CyclicGeometry.axis_fixed θ (p : S4StereographicMetric.S4) p.property) i j
  have hInter (z : E.Fiber (p : S4StereographicMetric.S4)) :
      (δ (p : S4StereographicMetric.S4)).mulVec (read p z) = read p (d p z) := by
    rw [hm]
    exact frame_mulVec (fun i => s i (p : S4StereographicMetric.S4)) hspan
      (d p).toLinearEquiv.toLinearMap z
  let Q := frameCoordinates (fun i => s i (p : S4StereographicMetric.S4)) horth hspan
  have hInterQ (z : E.Fiber (p : S4StereographicMetric.S4)) :
      (δ (p : S4StereographicMetric.S4)).mulVec (Q z) = Q (d p z) := hInter z
  refine ⟨hInter, ?_, ?_⟩
  · obtain ⟨e, he0, he1⟩ := hEig p
    have he (i : Fin 2) : d p (e i) = lambda i • e i := by
      fin_cases i
      · change d p (e 0) = lambda 0 • e 0
        rw [h0]
        exact he0
      · change d p (e 1) = lambda 1 • e 1
        rw [h1]
        exact he1
    refine ⟨e.map Q, ?_⟩
    intro i
    rw [Module.Basis.map_apply, hInterQ, he i, map_smul]
  · intro z
    change ((lambda 0 - lambda 1)⁻¹ •
      (δ (p : S4StereographicMetric.S4) - lambda 1 • (1 : Matrix (Fin 2) (Fin 2) ℂ))).mulVec (Q z) =
        Q (α • d p z - (α * eigOther) • z)
    rw [h0, h1, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hInterQ]
    change α • (Q (d p z) - eigOther • Q z) = Q (α • d p z - (α * eigOther) • z)
    rw [smul_sub, map_sub, map_smul, map_smul, smul_smul]

run_cmd recordBoundary "SAME_ORDERED_EIGENBASIS_AND_INTRINSIC_PROJECTOR"
end KnotHolonomy.ProofExecution20261113.OriginalAxisDeckEigenbasisReadsInTheSamePhysicalFrame

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B875:SOURCE_EOF:NOT_PASS"
  out.flush
