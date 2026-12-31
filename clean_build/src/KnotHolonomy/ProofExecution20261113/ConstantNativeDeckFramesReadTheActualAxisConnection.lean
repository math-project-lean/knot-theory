import KnotHolonomy.ProofExecution20261113.OriginalPhysicalTubeCoefficientsSatisfyTheirVariableDeckLaw

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.ConstantNativeDeckFramesReadTheActualAxisConnection

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B891:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B874"

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := S4StereographicMetric.E4
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ

private def axisEmb (y : E2) : E4 := !₂[y 0, y 1, 0, 0]

private theorem axisEmb_smooth : ContDiff ℝ ∞ axisEmb := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun y : E2 => y 0)
    exact contDiff_piLp_apply 2
  · change ContDiff ℝ ∞ (fun y : E2 => y 1)
    exact contDiff_piLp_apply 2
  · exact contDiff_const
  · exact contDiff_const

private theorem axisEmb_fixed (θ : ℝ) (y : E2) :
    RoundS4CyclicGeometry.normalRotate θ (axisEmb y) = axisEmb y := by
  ext i
  fin_cases i <;> simp [RoundS4CyclicGeometry.normalRotate, axisEmb]

private def phases (ell : ℕ) (z : ℂ) : Fin 2 → ℂ := ![z ^ (-(ell : ℤ)), z ^ ell]

private theorem phases_distinct {ν ell : ℕ} {z : ℂ} (hpos : 0 < 2 * ell)
    (hlt : 2 * ell < ν) (hz : IsPrimitiveRoot z ν) :
    phases ell z 0 ≠ phases ell z 1 := by
  intro he
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp ((hz.norm'_eq_one (by omega)).trans_ne one_ne_zero)
  have he' : (z ^ ell)⁻¹ = z ^ ell := by
    simpa [phases, zpow_neg, zpow_natCast] using he
  have hp : z ^ (2 * ell) = 1 := calc
    _ = z ^ ell * z ^ ell := by rw [two_mul, pow_add]
    _ = (z ^ ell)⁻¹ * z ^ ell := congrArg (fun a : ℂ => a * z ^ ell) he'.symm
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero ell hz₀)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos ((hz.pow_eq_one_iff_dvd _).mp hp))

private theorem zero_off_diagonal {M : K} {lambda : Fin 2 → ℂ}
    (hc : M * Matrix.diagonal lambda = Matrix.diagonal lambda * M)
    {i j : Fin 2} (hne : lambda i ≠ lambda j) : M i j = 0 := by
  have he := congrArg (fun B : K => B i j) hc
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have hz : (lambda j - lambda i) * M i j = 0 := calc
    _ = M i j * lambda j - lambda i * M i j := by ring
    _ = 0 := sub_eq_zero.mpr he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne.symm)

private def readForm (a : Fin 4 → E4 → K) (x v : E4) : K := ∑ i, v i • a i x

private theorem read_su {a : Fin 4 → E4 → K} (x v : E4)
    (hsu : ∀ i : Fin 4, (a i x).conjTranspose = -(a i x) ∧ Matrix.trace (a i x) = 0) :
    (readForm a x v).conjTranspose = -(readForm a x v) ∧ Matrix.trace (readForm a x v) = 0 := by
  have hA (i : Fin 4) : (a i x).conjTranspose = -(a i x) := (hsu i).1
  have hT (i : Fin 4) : Matrix.trace (a i x) = 0 := (hsu i).2
  constructor
  · simp only [readForm, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial,
      hA, smul_neg, Finset.sum_neg_distrib]
  · simp only [readForm, Matrix.trace_sum, Matrix.trace_smul, hT, smul_zero, Finset.sum_const_zero]

run_cmd recordBoundary "ACTUAL_AXIS_EMBEDDING_DISTINCT_PHASES_AND_MATRIX_SUM"

theorem constant_native_deck_frames_read_the_actual_axis_connection :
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
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let push := fun (N : E4 → S) (x v : E4) =>
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
let read := fun (a : Fin 4 → E4 → K) (x v : E4) => ∑ i : Fin 4, v i • a i x;
∀ (U : Set S) (s : Fin 2 → Sect), IsOpen U →
  (∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) U) →
  (∀ p ∈ U, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
      E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
      ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) →
  ∀ (N : E4 → S) (O : Set E4), ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N →
    IsOpen O → MapsTo N O U → MapsTo rotate O O → EqOn (R ∘ N) (N ∘ rotate) O →
    let a := fun (i : Fin 4) (x : E4) => Γ s (N x) (push N x (b i));
    let δ := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
      inner ℂ (s i (R (N x))) (lift (N x) (s j (N x))));
    (∀ x ∈ O, δ x = τ) →
    let E2 := EuclideanSpace ℝ (Fin 2);
    let base := fun x : E4 => (!₂[x 0,x 1] : E2);
    let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
    let Oaxis := emb ⁻¹' O;
    let C := fun (y w : E2) => read a (emb y) (emb w);
    let Cpull := fun (x v : E4) => C (base x) (base v);
    IsOpen Oaxis ∧
    (∀ w : E2, ContDiffOn ℝ ∞ (fun y => C y w) Oaxis) ∧
    (∀ y ∈ Oaxis, ∀ w : E2,
      C y w = Γ s (N (emb y)) (push N (emb y) (emb w)) ∧
      C y w 0 1 = 0 ∧ C y w 1 0 = 0 ∧
      (C y w).conjTranspose = -(C y w) ∧ Matrix.trace (C y w) = 0) ∧
    ∀ x : E4, base x ∈ Oaxis → ∀ v : E4,
      Cpull x v = Γ s (N (emb (base x))) (push N (emb (base x)) (emb (base v))) ∧
      Cpull x v 0 1 = 0 ∧ Cpull x v 1 0 = 0 ∧
      (Cpull x v).conjTranspose = -(Cpull x v) ∧ Matrix.trace (Cpull x v) = 0
:= by
  intro E A hA S F E4₀ K₀ Vec Sect Smooth hLeib hHerm hDet ν ell hPos hLt θ ζ lambda τ R rotate
    lift hDetLift hTransport Γ b push read U s hU hs hFrame N O hN hO hMap hRot hEq a δ hConst
    E2₀ base emb Oaxis C Cpull
  obtain ⟨ha, haSU, _, _, hRead, hDeck⟩ :=
    OriginalPhysicalTubeCoefficientsSatisfyTheirVariableDeckLaw.the_original_physical_tube_coefficients_satisfy_their_variable_deck_law
      E A hA hLeib hHerm hDet θ lift hDetLift hTransport U s hU hs hFrame N O hN hO hMap hRot hEq
  have hν : 0 < ν := hPos.trans hLt
  have hne : lambda 0 ≠ lambda 1 := phases_distinct hPos hLt (Complex.isPrimitiveRoot_exp ν hν.ne')
  have hDeriv (x : E4) (hx : x ∈ O) : fderiv ℝ δ x = 0 := by
    have he : δ =ᶠ[𝓝 x] (fun _ : E4 => τ) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact hConst y hy
    exact he.fderiv_eq.trans (fderiv_const_apply τ)
  have hAxis (y : E2) (hy : y ∈ Oaxis) (w : E2) :
      C y w = Γ s (N (emb y)) (push N (emb y) (emb w)) ∧
      C y w 0 1 = 0 ∧ C y w 1 0 = 0 ∧
      (C y w).conjTranspose = -(C y w) ∧ Matrix.trace (C y w) = 0 := by
    have hy' : axisEmb y ∈ O := hy
    have he :
        readForm a (RoundS4CyclicGeometry.normalRotate θ (axisEmb y))
            (RoundS4CyclicGeometry.normalRotate θ (axisEmb w)) * δ (axisEmb y) +
          fderiv ℝ δ (axisEmb y) (axisEmb w) = δ (axisEmb y) * readForm a (axisEmb y) (axisEmb w) :=
      hDeck (axisEmb y) hy' (axisEmb w)
    rw [axisEmb_fixed, axisEmb_fixed, hConst _ hy', hDeriv _ hy', zero_apply,
      add_zero] at he
    have hComm : C y w * Matrix.diagonal lambda = Matrix.diagonal lambda * C y w := he
    have hsC := read_su (a := a) (axisEmb y) (axisEmb w) (haSU (axisEmb y) hy')
    exact ⟨hRead (axisEmb y) (axisEmb w), zero_off_diagonal hComm hne,
      zero_off_diagonal hComm hne.symm, hsC.1, hsC.2⟩
  have hOpenAxis : IsOpen Oaxis := hO.preimage axisEmb_smooth.continuous
  have hSmoothAxis (w : E2) : ContDiffOn ℝ ∞ (fun y => C y w) Oaxis := by
    change ContDiffOn ℝ ∞ (fun y : E2 => ∑ i : Fin 4, (axisEmb w) i • a i (axisEmb y)) (axisEmb ⁻¹' O)
    apply ContDiffOn.sum
    intro i _
    exact ((ha i).comp axisEmb_smooth.contDiffOn (fun _ hy => hy)).const_smul _
  exact ⟨hOpenAxis, hSmoothAxis, hAxis, fun x hx v => hAxis (base x) hx (base v)⟩

run_cmd recordBoundary "ACTUAL_B874_CONNECTION_AXIS_RESTRICTION_AND_PULLBACK"
end KnotHolonomy.ProofExecution20261113.ConstantNativeDeckFramesReadTheActualAxisConnection

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B891:SOURCE_EOF:NOT_PASS"
  out.flush
