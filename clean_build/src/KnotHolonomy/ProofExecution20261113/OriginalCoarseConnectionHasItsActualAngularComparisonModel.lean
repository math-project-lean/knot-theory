import KnotHolonomy.ProofExecution20261113.OriginalCoarseBundleHasItsActualSmoothAxisReference
import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasTheControlledAngularReferenceCutoff
import KnotHolonomy.ProofExecution20261113.OriginalAngularResidueGluesInTheSameCoarseAtlas

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoarseConnectionHasItsActualAngularComparisonModel

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B902:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5702ae276f2d_B902_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B902" then
    IO.FS.withFile "B902_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Ambient := S4StereographicMetric.E5
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Axis := RoundS4CyclicGeometry.axis
private abbrev Vec (p : Sphere) := TangentSpace (𝓡 4) p
private abbrev TS := TangentBundle (𝓡 4) Sphere

private def readNormal (x : Ambient) : ℝ × ℝ := (x 3,x 4)
private def normal (z : ℝ × ℝ) : Ambient :=
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : Ambient) + z.2 • EuclideanSpace.single 4 (1 : ℝ)
private def realRadius (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1^2 + z.2^2)
private def normalComplex (p : Sphere) : ℂ := ((p : Ambient) 3 : ℂ) + ((p : Ambient) 4 : ℂ) * Complex.I
private def rad (p : Sphere) : ℝ := ‖normalComplex p‖
private def regular : Set Sphere := {p | normalComplex p ≠ 0}

private theorem normal_continuous : Continuous normalComplex := by
  have h (i : Fin 5) : Continuous (fun p : Sphere => (p : Ambient) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i).comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp (h 3)).add
    ((Complex.continuous_ofReal.comp (h 4)).mul continuous_const)

private theorem rad_continuous : Continuous rad := normal_continuous.norm

private theorem rad_on_axis (p : Sphere) (hp : p ∈ Axis) : rad p = 0 := by
  change (p : Ambient) 3 = 0 ∧ (p : Ambient) 4 = 0 at hp
  simp [rad,normalComplex,hp.1,hp.2]

private theorem regular_open : IsOpen regular := isOpen_ne_fun normal_continuous continuous_const

private theorem read_normal (z : ℝ × ℝ) : readNormal (normal z) = z := by
  apply Prod.ext <;> norm_num [readNormal,normal,PiLp.single_apply]

private theorem read_add (p q : Ambient) : readNormal (p + q) = readNormal p + readNormal q := rfl
private theorem read_smul (a : ℝ) (p : Ambient) : readNormal (a • p) = a • readNormal p := rfl

private theorem actual_tube_radius {p : Sphere} (y : ↥Axis) {ε : ℝ}
    (hε : 0 < ε) (hHalf : ε < Real.pi / 2)
    (hp : (p : Ambient) = Real.cos (realRadius (ε,0)) • ((y : Sphere) : Ambient) +
      Real.sinc (realRadius (ε,0)) • normal (ε,0)) :
    rad p = Real.sin ε := by
  have hρ : realRadius (ε,0) = ε := by
    change Real.sqrt (ε ^ 2 + (0 : ℝ)^2) = ε
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
    exact Real.sqrt_sq hε.le
  have hy : readNormal ((y : Sphere) : Ambient) = 0 := Prod.ext y.property.1 y.property.2
  have hRead := congrArg readNormal hp
  rw [read_add,read_smul,read_smul,hy,read_normal,hρ,smul_zero,zero_add] at hRead
  have h₃ : (p : Ambient) 3 = Real.sinc ε * ε := congrArg Prod.fst hRead
  have h₄ : (p : Ambient) 4 = 0 := by
    have h := congrArg Prod.snd hRead
    change (p : Ambient) 4 = Real.sinc ε * 0 at h
    simpa only [mul_zero] using h
  have hSinc : Real.sinc ε * ε = Real.sin ε := by
    rw [Real.sinc_of_ne_zero hε.ne',div_mul_cancel₀ _ hε.ne']
  unfold rad normalComplex
  rw [h₃,h₄,hSinc]
  rw [Complex.ofReal_zero,zero_mul,add_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos]))]

run_cmd recordBoundary "ORIGINAL_TUBE_HAS_ITS_ACTUAL_SINE_RADIUS"

private theorem model_lie (X Y : Mat) (w : ℝ)
    (hX : X.conjTranspose = -X ∧ Matrix.trace X = 0)
    (hY : Y.conjTranspose = -Y ∧ Matrix.trace Y = 0) :
    (X - w • Y).conjTranspose = -(X - w • Y) ∧ Matrix.trace (X - w • Y) = 0 := by
  constructor
  · simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_trivial,hX.1,hY.1,smul_neg]
    abel
  · rw [Matrix.trace_sub,Matrix.trace_smul,hX.2,hY.2,smul_zero,sub_zero]

private theorem model_derivative (g r X Y D E : Mat) (w : ℝ)
    (hInv : r * g = 1) (hResidue : E = g * D * r) :
    g * X - Y * g = g * (X - w • D) - (Y - w • E) * g := by
  have h : E * g = g * D := by rw [hResidue,mul_assoc (g * D),hInv,mul_one]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,h]
  abel

private theorem relative_transition (g r B₁ B₂ M₁ M₂ : Mat)
    (hInv : g * r = 1) (hSame : g * B₁ - B₂ * g = g * M₁ - M₂ * g) :
    B₂ - M₂ = g * (B₁ - M₁) * r := by
  have h0 : g * (B₁ - M₁) - (B₂ - M₂) * g = 0 := by
    calc
      _ = (g * B₁ - B₂ * g) - (g * M₁ - M₂ * g) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hSame
  calc
    B₂ - M₂ = ((B₂ - M₂) * g) * r := by rw [mul_assoc,hInv,mul_one]
    _ = _ := congrArg (fun x : Mat => x * r) (sub_eq_zero.mp h0).symm

private theorem smooth_scalar_smul {W : Set TS} {f : TS → ℂ} (w : ℝ)
    (h : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞ f W) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞ (fun t => w • f t) W := by
  let L : ℂ →L[ℝ] ℂ := w • ContinuousLinearMap.id ℝ ℂ
  exact L.contDiff.contMDiff.comp_contMDiffOn h

run_cmd recordBoundary "EXACT_MODEL_LIE_LAW_AND_RELATIVE_OVERLAP_ALGEBRA"


set_option linter.unusedTactic false in
theorem the_original_coarse_connection_has_its_actual_angular_comparison_model :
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
∀ (ν ell : ℕ) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν),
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
let E5 := S4StereographicMetric.E5;
let normalRead := fun p : S => ((p : E5) 3,(p : E5) 4);
let radius := fun z : ℝ × ℝ => Real.sqrt (z.1^2 + z.2^2);
let normal := fun (z : ℝ × ℝ) =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) + z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let basePart := fun (p : S) => (p : E5) - normal (normalRead p);
let T : Set S := {p | basePart p ≠ 0};
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let power := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n;
let Q := fun x : E4 => (!₂[x 0,x 1,(power ν (z4 x)).re,(power ν (z4 x)).im] : E4);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let Sector := fun (j : Fin ν) => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ);
let one : Fin ν := ⟨1, by omega⟩;
let next := fun (j : Fin ν) => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν);
∀ (L : (j : Fin ν) → (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Sector j p)),
  (∀ j p (v w : E.Fiber p), E.determinant (Sector j p) ![L j p v, L j p w] = E.determinant p ![v,w]) →
  (∀ j (σ : Sect), Smooth σ → ∃ σj : Sect, Smooth σj ∧ ∀ p, σj (Sector j p) = L j p (σ p)) →
  (∀ p (v : E.Fiber p), HEq (L one p v) (lift p v)) →
  (∀ j p (v : E.Fiber p), HEq (L one (Sector j p) (L j p v)) (L (next j) p v)) →
  ∃ (q : ContinuousMap S S) (hT : IsOpen T),
    let Tube : TopologicalSpace.Opens S := ⟨T,hT⟩;
    ∃ (axisProj : Tube → S) (tube : Axis × (ℝ × ℝ) → S) (axisChart : Bool → E2 → Axis)
      (P : Bool → S → E4) (ε : ℝ) (U : S → Set S) (s : S → Fin 2 → Sect),
      let N := fun (c : Bool) (x : E4) => tube (axisChart c (base x),(x 2,x 3));
      let D : Set E4 := {x | radius (x 2,x 3) < ε};
      let g := fun (i j p : S) => Matrix.of (fun a b : Fin 2 => inner ℂ (s j a p) (s i b p));
      0 < ε ∧ ε < Real.pi / 2 ∧ IsOpen D ∧
      IsOpenMap q ∧ Surjective q ∧
      (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
        (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = power ν (z5 (p : E5))) ∧
      (∀ p : S, p ∈ RoundS4CyclicGeometry.axis → q p = p) ∧
      (∀ x y : S, q x = q y ↔ ∃ j : ℕ, j < ν ∧
        y = RoundS4CyclicGeometry.sphereRotate ((j : ℝ) * θ) x) ∧
      ContMDiff (𝓡 4) (𝓡 4) ∞ axisProj ∧
      (∀ p : Tube, axisProj p ∈ RoundS4CyclicGeometry.axis ∧
        (axisProj p : E5) = ‖basePart p.val‖⁻¹ • basePart p.val) ∧
      (∀ (p : S) (hp : p ∈ T), ∃ hq : q p ∈ T, axisProj ⟨q p,hq⟩ = axisProj ⟨p,hp⟩) ∧
      (∀ (y : Axis) (z : ℝ × ℝ), (tube (y,z) : E5) = Real.cos (radius z) • ((y : S) : E5) +
        Real.sinc (radius z) • normal z) ∧
      (∀ c y, (axisChart c y : S) = S4StereographicMetric.sphereMap c (emb y)) ∧
      (∀ c : Bool, ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ (N c) ∧ IsOpen (N c '' D) ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ (P c) (N c '' D) ∧
        (∀ x ∈ D, P c (N c x) = x ∧ Q x ∈ D ∧ q (N c x) = N c (Q x) ∧
          R (N c x) = N c (rotate x) ∧ ∃ hx : N c x ∈ T,
            axisProj ⟨N c x,hx⟩ = N c (emb (base x))) ∧
        (∀ p ∈ N c '' D, P c p ∈ D ∧ N c (P c p) = p)) ∧
      (∀ i : S, IsOpen (U i) ∧ i ∈ U i ∧
        (∀ x ∈ U i, ∀ y : S, q x = q y → y ∈ U i) ∧
        (∀ a : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
          (fun p => Bundle.TotalSpace.mk' F p (s i a p)) (U i)) ∧
        (∀ p ∈ U i, Orthonormal ℂ (fun a : Fin 2 => s i a p) ∧
          E.determinant p (fun a : Fin 2 => s i a p) = 1 ∧
          ∀ z : E.Fiber p, (∑ a : Fin 2, inner ℂ (s i a p) z • s i a p) = z) ∧
        (∀ p ∈ U i, Matrix.of (fun a b : Fin 2 => inner ℂ (s i a (R p)) (lift p (s i b p))) = τ)) ∧
      (∀ i ∈ RoundS4CyclicGeometry.axis, ∃ (c : Bool) (y₀ : E2) (r : ℝ),
        N c (emb y₀) = i ∧ 0 < r ∧ r < Real.pi / 2 ∧
        let W := Metric.ball (emb y₀) r;
        U i = N c '' W ∧ W ⊆ D ∧ MapsTo rotate W W ∧
        (∀ x ∈ W, ∀ t ∈ Set.Icc (0 : ℝ) 1, scale t x ∈ W) ∧
        ∀ x ∈ W, Γ (s i) (N c x) (push (N c) x (radial x)) = 0) ∧
      (∀ i ∉ RoundS4CyclicGeometry.axis, U i ⊆ RoundS4CyclicGeometry.axisᶜ) ∧
      (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j)) ∧
      (∀ i j p, p ∈ U i ∩ U j → g i j p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ i p, p ∈ U i → g i i p = 1) ∧
      (∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → g j k p * g i j p = g i k p) ∧
      (∀ i j p, p ∈ U i ∩ U j → ∀ j₀ : ℕ, j₀ < ν →
        g i j (RoundS4CyclicGeometry.sphereRotate ((j₀ : ℝ) * θ) p) =
          τ ^ j₀ * g i j p * (τ ^ j₀).conjTranspose) ∧
      (∀ i j (y : S), y ∈ (q '' U i) ∩ (q '' U j) → y ∈ RoundS4CyclicGeometry.axis →
        ∃ (W Z : Set S) (hW : W ⊆ T) (φ : Fin 2 → S → ℂ),
          IsOpen W ∧ y ∈ W ∧ IsOpen Z ∧
          (∀ (p : S) (hp : p ∈ W), axisProj ⟨p,hW hp⟩ ∈ Z) ∧
          (∀ a : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (φ a) Z) ∧
          ∀ x ∈ U i ∩ U j, q x ∈ W → ∃ hx : x ∈ T,
            g i j x = Matrix.diagonal (fun a => φ a (axisProj ⟨x,hx⟩))) ∧
      (∀ i j, i ∈ RoundS4CyclicGeometry.axis → j ∈ RoundS4CyclicGeometry.axis →
        ∀ x ∈ U i ∩ U j, ∃ hx : x ∈ T,
          let y := axisProj ⟨x,hx⟩;
          y ∈ U i ∩ U j ∧ g i j x = g i j y ∧ g i j y 0 1 = 0 ∧ g i j y 1 0 = 0) ∧
      let V := fun i : S => q '' U i;
      let Kill := fun z : ℂ =>
        if z = 0 then (1 : K) else Matrix.diagonal ![(z / (‖z‖ : ℂ)) ^ (-(ell : ℤ)),
          (z / (‖z‖ : ℂ)) ^ ell];
      ∃ (g0 : S → S → S → K) (E₀ : ASDSectors.NativeSU2Bundle.{0} S)
        (e : S → Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E₀.Fiber → S)),
        (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g0 i j p a b) (V i ∩ V j)) ∧
        (∀ i j x, x ∈ U i ∩ U j →
          g0 i j (q x) = (Kill (z5 (x : E5))).conjTranspose * g i j x * Kill (z5 (x : E5))) ∧
        (∀ i j x, x ∈ U i ∩ U j → x ∈ RoundS4CyclicGeometry.axis → g0 i j x = g i j x) ∧
        (∀ i, (e i).baseSet = V i ∧ MemTrivializationAtlas (e i) ∧ (e i).IsLinear ℂ) ∧
        (∀ i p, p ∈ V i → ∀ v w : F,
          inner ℂ ((e i).symm p v) ((e i).symm p w) = inner ℂ v w ∧
          E₀.determinant p ![(e i).symm p v, (e i).symm p w] = v 0 * w 1 - v 1 * w 0) ∧
        (∀ i j (p : S), p ∈ V i ∩ V j → ∀ v : F,
          ((e j) (⟨p, (e i).symm p v⟩ : Bundle.TotalSpace F E₀.Fiber)).2 =
            Matrix.toEuclideanLin (g0 i j p) v) ∧
        (∀ i y, y ∈ V i → g0 i i y = 1) ∧
        (∀ i j k y, y ∈ V i → y ∈ V j → y ∈ V k → g0 j k y * g0 i j y = g0 i k y) ∧
        (∀ i j y, y ∈ V i ∩ V j → g0 i j y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        (∀ i, i ∈ RoundS4CyclicGeometry.axis → V i = U i) ∧
        (∀ i j, i ∈ RoundS4CyclicGeometry.axis → j ∈ RoundS4CyclicGeometry.axis →
          ∀ y ∈ V i ∩ V j, ∃ hy : y ∈ T,
            let a := axisProj ⟨y,hy⟩;
            a ∈ U i ∩ U j ∧ g0 i j y = g i j a ∧ g0 i j y 0 1 = 0 ∧ g0 i j y 1 0 = 0) ∧
        let O : Set S := {p | z5 (p : E5) ≠ 0};
        let k := fun p : S => Kill (z5 (p : E5));
        let dk := fun (p : S) (v : Vec p) => Matrix.of (fun a b : Fin 2 =>
          (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => k x a b) p v));
        ∃ B : S → (p : S) → Vec p →L[ℝ] K,
          (∀ i a b, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
            (fun t : TangentBundle (𝓡 4) S => B i t.proj t.snd a b)
            ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' (V i ∩ O))) ∧
          (∀ i p, p ∈ V i ∩ O → ∀ v : Vec p,
            (B i p v).conjTranspose = -(B i p v) ∧ Matrix.trace (B i p v) = 0) ∧
          (∀ i p, p ∈ U i ∩ O → ∀ v : Vec p,
            B i (q p) (mfderiv (𝓡 4) (𝓡 4) q p v) =
              (k p).conjTranspose * (Γ (s i) p v * k p + dk p v)) ∧
          (∀ i p, p ∈ U i ∩ O → ∀ v : Vec p,
            Γ (s i) p v =
              k p * B i (q p) (mfderiv (𝓡 4) (𝓡 4) q p v) * (k p).conjTranspose -
                dk p v * (k p).conjTranspose) ∧
          (∀ i j p, p ∈ (V i ∩ V j) ∩ O → ∀ v : Vec p,
            Matrix.of (fun a b : Fin 2 =>
              (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g0 i j x a b) p v)) =
              g0 i j p * B i p v - B j p v * g0 i j p) ∧
          let projectAxis := fun p : S => @dite S (p ∈ T) (Classical.propDecidable _)
            (fun hp => axisProj ⟨p,hp⟩) (fun _ => p);
          let Sect₀ := (p : S) → E₀.Fiber p;
          let Smooth₀ := fun (s₀ : Sect₀) => ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
            (fun p => Bundle.TotalSpace.mk' F p (s₀ p));
          let coord := fun (i : S) (s₀ : Sect₀) (p : S) =>
            ((e i) (⟨p,s₀ p⟩ : Bundle.TotalSpace F E₀.Fiber)).2;
          ∃ (W : Set S) (B₀ : CovariantDerivative (𝓡 4) F E₀.Fiber)
            (a₀ : S → Fin 2 → Fin 2 → (p : S) → Vec p →L[ℝ] ℂ),
            let β := fun (i : S) (p : S) (v : Vec p) => Matrix.of (fun j k : Fin 2 => a₀ i j k p v);
            IsOpen W ∧ RoundS4CyclicGeometry.axis ⊆ W ∧
            CovariantDerivative.ContMDiffCovariantDerivative B₀ ∞ ∧
            (∀ i (s₀ : Sect₀) p, p ∈ V i →
              MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
                (fun q => Bundle.TotalSpace.mk' F q (s₀ q)) p →
              ∀ v : Vec p,
                ((e i) (⟨p,B₀ s₀ p v⟩ : Bundle.TotalSpace F E₀.Fiber)).2 =
                  (show F from mfderiv (𝓡 4) 𝓘(ℝ,F) (coord i s₀) p v) +
                  Matrix.toEuclideanLin (β i p v) (coord i s₀ p)) ∧
            (∀ (f : S → ℂ) (s₀ : Sect₀), ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → Smooth₀ s₀ →
              ∀ p (v : Vec p), B₀ (fun q => f q • s₀ q) p v =
                f p • B₀ s₀ p v + mvfderiv (𝓡 4) f p v • s₀ p) ∧
            (∀ s₀ t₀ : Sect₀, Smooth₀ s₀ → Smooth₀ t₀ → ∀ p (v : Vec p),
              (mvfderiv (𝓡 4) (fun q => inner ℂ (s₀ q) (t₀ q)) p v =
                inner ℂ (B₀ s₀ p v) (t₀ p) + inner ℂ (s₀ p) (B₀ t₀ p v)) ∧
              (mvfderiv (𝓡 4) (fun q => E₀.determinant q ![s₀ q,t₀ q]) p v =
                E₀.determinant p ![B₀ s₀ p v,t₀ p] + E₀.determinant p ![s₀ p,B₀ t₀ p v])) ∧
            (∀ i j k, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
              (fun t : TangentBundle (𝓡 4) S => β i t.proj t.snd j k)
              ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' V i)) ∧
            (∀ i p, p ∈ V i → ∀ v : Vec p,
              (β i p v).conjTranspose = -(β i p v) ∧ Matrix.trace (β i p v) = 0) ∧
            (∀ i j p, p ∈ V i ∩ V j → ∀ v : Vec p,
              Matrix.of (fun a b : Fin 2 =>
                (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g0 i j x a b) p v)) =
                g0 i j p * β i p v - β j p v * g0 i j p) ∧
            (∀ i, i ∈ RoundS4CyclicGeometry.axis → ∀ p ∈ W ∩ V i, ∀ v : Vec p,
              β i p v = Γ (s i) (projectAxis p) (mfderiv (𝓡 4) (𝓡 4) projectAxis p v)) ∧
            (∀ i, i ∈ RoundS4CyclicGeometry.axis → ∃ (c : Bool) (y₀ : E2) (R₀ ρ : ℝ),
              i = N c (emb y₀) ∧ 0 < ρ ∧ ρ < R₀ ∧ R₀ < Real.pi / 2 ∧ ρ ≤ 1 ∧
              U i = N c '' Metric.ball (emb y₀) R₀ ∧ Metric.ball (emb y₀) R₀ ⊆ D ∧
              ∀ x ∈ Metric.ball (emb y₀) ρ, N c x ∈ W ∩ V i ∧ ∀ v : E4,
                let z := N c (emb (base x));
                let Bval := β i (N c x) (push (N c) x v);
                Bval = Γ (s i) z (push (N c) (emb (base x)) (emb (base v))) ∧
                  Bval 0 1 = 0 ∧ Bval 1 0 = 0) ∧
            let z := fun p : S => z5 (p : E5);
            let rad := fun p : S => ‖z p‖;
            let dz := fun (p : S) (v : Vec p) => (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) z p v);
            let angularWeight := (ell : ℝ) / (ν : ℝ);
            let H : K := Matrix.diagonal ![Complex.I,-Complex.I];
            ∃ (I : Finset S) (ε₀ : ℝ) (χ : ℝ → ℝ)
              (η : (p : S) → Vec p →L[ℝ] ℝ) (D₀ : S → (p : S) → Vec p →L[ℝ] K),
              let βlin : S → (p : S) → Vec p →L[ℝ] K := fun i p =>
                ContinuousLinearMap.pi (fun j : Fin 2 =>
                  ContinuousLinearMap.pi (fun k : Fin 2 => a₀ i j k p));
              let M := fun (i p : S) => βlin i p - angularWeight • D₀ i p;
              let a := fun (i p : S) (v : Vec p) => B i p v - M i p v;
              (∀ i ∈ I, i ∈ RoundS4CyclicGeometry.axis) ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ε₀ ≤ Real.sin ε ∧
              {p : S | rad p < ε₀} ⊆ W ∩ (⋃ i ∈ I, V i) ∧
              ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
              (∀ t : ℝ, |t| ≤ ε₀ / 4 → χ t = 1) ∧ tsupport χ ⊆ Set.Icc (-ε₀ / 2) (ε₀ / 2) ∧
              (∀ p ∈ O, ∀ v : Vec p, η p v = χ (rad p) * ((star (z p) * dz p v).im / (rad p)^2)) ∧
              (∀ p : S, ε₀ / 2 < rad p → η p = 0) ∧
              (∀ i, i ∈ RoundS4CyclicGeometry.axis → ∀ p ∈ V i, ∀ v : Vec p,
                D₀ i p v = (η p v) • H ∧
                M i p v = β i p v - (angularWeight * η p v) • H) ∧
              (∀ i p, ε₀ / 2 < rad p → ∀ v : Vec p, M i p v = β i p v) ∧
              (∀ i j k, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
                (fun t : TangentBundle (𝓡 4) S => M i t.proj t.snd j k)
                ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' (V i ∩ O))) ∧
              (∀ i p, p ∈ V i ∩ O → ∀ v : Vec p,
                (M i p v).conjTranspose = -(M i p v) ∧ Matrix.trace (M i p v) = 0) ∧
              ∀ i j p, p ∈ (V i ∩ V j) ∩ O → ∀ v : Vec p,
                Matrix.of (fun l m : Fin 2 =>
                  (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g0 i j x l m) p v)) =
                    g0 i j p * M i p v - M j p v * g0 i j p ∧
                a j p v = g0 i j p * a i p v * g0 j i p := by
  intro E A hA S₀ F₀ E4₀ K₀ Vec₀ Sect₀ Smooth₀ hC hHerm hDet ν ell hPos hLt θ R rotate
    lift hLiftDet hTransport Γ push E2 Axis₀ τ emb radial scale d hSpec E5₀ normalRead radius
    normal₀ basePart T z5₀ z4₀ power Q base Sector one next L hLDet hLSmooth hLOne hLStep
  obtain ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,
    B,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap,
    W,B₀,a₀,hWOpen,hWAxis,hB₀Smooth,hB₀Read,hB₀Leibniz,hB₀Metric,
    hBetaSmooth,hBetaLie,hBetaOverlap,hBetaAxis,hLocalAxis⟩ :=
    OriginalCoarseBundleHasItsActualSmoothAxisReference.the_original_coarse_bundle_has_its_actual_smooth_axis_reference
      E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec L hLDet hLSmooth hLOne hLStep
  run_tac liftM (recordBoundary "EXACT_SAME_B899_BUNDLE_AND_BOTH_CONNECTIONS")
  let V : Sphere → Set Sphere := fun i => q '' U i
  let Wsmall : Set Sphere := W ∩ {p | rad p < Real.sin ε}
  have hWsmall : IsOpen Wsmall := hWOpen.inter (isOpen_lt rad_continuous continuous_const)
  have hSin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have hAxisSmall : Axis ⊆ Wsmall := fun p hp => ⟨hWAxis hp, by
    change rad p < Real.sin ε
    rw [rad_on_axis p hp]
    exact hSin⟩
  have hVOpen (i : Sphere) : IsOpen (V i) := hOpenQ (U i) (hU i).1
  have hVAll (p : Sphere) : ∃ i : Sphere, p ∈ V i := by
    obtain ⟨x,hx⟩ := hSurj p
    exact ⟨x,x,(hU x).2.1,hx⟩
  have hVCover (p : Sphere) (hp : p ∈ Axis) : ∃ i ∈ Axis, p ∈ V i :=
    ⟨p,hp,p,(hU p).2.1,hQFix p hp⟩
  obtain ⟨I,ε₀,χ,η,hI,hε₀,hε₀₁,hSmall,_hRadAxis,hχ,hχBound,hχOne,hχSupport,hη,hηZero,hηSmooth⟩ :=
    OriginalFixedAxisHasTheControlledAngularReferenceCutoff.the_original_fixed_axis_has_the_controlled_angular_reference_cutoff
      Sphere Axis V Wsmall hWsmall hAxisSmall (fun i _ => hVOpen i) hVCover
  run_tac liftM (recordBoundary "ACTUAL_B900_CUTOFF_ON_THE_FIXED_SINE_TUBE")
  have hRadε : ∃ p : Sphere, rad p = Real.sin ε := by
    let y := axisChart false 0
    exact ⟨tube (y,(ε,0)),actual_tube_radius y hε hεHalf (hTubeVals y (ε,0))⟩
  have hεLe : ε₀ ≤ Real.sin ε := by
    by_contra! h
    obtain ⟨p,hp⟩ := hRadε
    have hMem : rad p < ε₀ := hp.symm ▸ h
    have hContra : rad p < Real.sin ε := (hSmall hMem).1.2
    exact (ne_of_lt hContra) hp
  have hCoverSmall : {p : Sphere | rad p < ε₀} ⊆ W ∩ (⋃ i ∈ I, V i) := by
    intro p hp
    obtain ⟨hpW,hpV⟩ := hSmall hp
    exact ⟨hpW.1,hpV⟩
  have hSupp : closure {p : Sphere | η p ≠ 0} ⊆ ⋃ i ∈ Axis, V i := by
    have hClosed : IsClosed {p : Sphere | rad p ≤ ε₀ / 2} := isClosed_le rad_continuous continuous_const
    have hHalf : closure {p : Sphere | η p ≠ 0} ⊆ {p : Sphere | rad p ≤ ε₀ / 2} :=
      closure_minimal (fun p hp => le_of_not_gt (fun h => hp (hηZero p h))) hClosed
    intro p hp
    have hBound : rad p ≤ ε₀ / 2 := hHalf hp
    have hLt : rad p < ε₀ := hBound.trans_lt (by linarith)
    have hin := (hCoverSmall hLt).2
    simp only [Set.mem_iUnion] at hin ⊢
    obtain ⟨i,hi,hpi⟩ := hin
    exact ⟨i,hI i hi,hpi⟩
  have hDiag (i : Sphere) (hi : i ∈ Axis) (j : Sphere) (hj : j ∈ Axis) (p : Sphere)
      (hp : p ∈ V i ∩ V j) : g0 i j p 0 1 = 0 ∧ g0 i j p 1 0 = 0 := by
    obtain ⟨hTp,_hRe,_hCorrect,h01,h10⟩ := hAxisDown i j hi hj p hp
    exact ⟨h01,h10⟩
  obtain ⟨D₀,hDSmooth,hDZero,hDPreferred,hDOverlap,hDLie⟩ :=
    OriginalAngularResidueGluesInTheSameCoarseAtlas.the_original_angular_residue_glues_in_the_same_coarse_atlas
      Sphere V g0 hVOpen hVAll hG0Smooth hG0SU hG0Id hG0Mul Axis regular η
      regular_open hSupp hDiag hηSmooth
  run_tac liftM (recordBoundary "SAME_B899_ATLAS_B900_CUTOFF_AND_B901_ANGULAR_RESIDUE")
  let angleWeight : ℝ := (ell : ℝ) / (ν : ℝ)
  let H : Mat := Matrix.diagonal ![Complex.I,-Complex.I]
  let β : Sphere → (p : Sphere) → Vec p → Mat :=
    fun i p v => Matrix.of (fun j k : Fin 2 => a₀ i j k p v)
  let βlin : Sphere → (p : Sphere) → Vec p →L[ℝ] Mat := fun i p =>
    ContinuousLinearMap.pi (fun j : Fin 2 => ContinuousLinearMap.pi (fun k : Fin 2 => a₀ i j k p))
  let M (i p : Sphere) : Vec p →L[ℝ] Mat := βlin i p - angleWeight • D₀ i p
  let a (i p : Sphere) (v : Vec p) : Mat := B i p v - M i p v
  have hβlin (i p : Sphere) (v : Vec p) : βlin i p v = β i p v := by
    apply Matrix.ext
    intro j k
    rfl
  have hMVal (i p : Sphere) (v : Vec p) : M i p v = β i p v - angleWeight • D₀ i p v := by
    change (βlin i p - angleWeight • D₀ i p) v = _
    rw [sub_apply,smul_apply,hβlin]
  have hPreferred (i : Sphere) (hi : i ∈ Axis) (p : Sphere) (hp : p ∈ V i) (v : Vec p) :
      D₀ i p v = (η p v) • H ∧ M i p v = β i p v - (angleWeight * η p v) • H := by
    have hValue : D₀ i p v = (η p v) • H := hDPreferred i hi p hp v
    exact ⟨hValue, by rw [hMVal,hValue,smul_smul]⟩
  have hFar (i p : Sphere) (hp : ε₀ / 2 < rad p) (v : Vec p) : M i p v = β i p v := by
    have h0 : D₀ i p = 0 := hDZero i p (hηZero p hp)
    rw [hMVal,h0,_root_.zero_apply,smul_zero,sub_zero]
  have hEvalSmooth (i : Sphere) (j k : Fin 2) :
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞ (fun t : TS => M i t.proj t.snd j k)
        ((fun t : TS => t.proj) ⁻¹' (V i ∩ regular)) := by
    have h1 : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞ (fun t : TS => β i t.proj t.snd j k)
        ((fun t : TS => t.proj) ⁻¹' (V i ∩ regular)) :=
      (hBetaSmooth i j k).mono (preimage_mono inter_subset_left)
    have h2 : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞ (fun t : TS => D₀ i t.proj t.snd j k)
        ((fun t : TS => t.proj) ⁻¹' (V i ∩ regular)) := by
      have hEqual : V i ∩ regular = regular ∩ V i := Set.inter_comm _ _
      rw [hEqual]
      exact hDSmooth i j k
    apply (h1.sub (smooth_scalar_smul angleWeight h2)).congr
    intro t _
    rw [hMVal,Matrix.sub_apply,Matrix.smul_apply]
  have hMAlgebra (i p : Sphere) (hp : p ∈ V i ∩ regular) (v : Vec p) :
      (M i p v).conjTranspose = -(M i p v) ∧ Matrix.trace (M i p v) = 0 := by
    rw [hMVal]
    exact model_lie _ _ _ (hBetaLie i p hp.1 v) (hDLie i p hp.1 v)
  have hOverlap (i j p : Sphere) (hp : p ∈ (V i ∩ V j) ∩ regular) (v : Vec p) :
      Matrix.of (fun l m : Fin 2 =>
          (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g0 i j x l m) p v)) =
        g0 i j p * M i p v - M j p v * g0 i j p ∧
      a j p v = g0 i j p * a i p v * g0 j i p := by
    have hji : g0 j i p * g0 i j p = 1 := (hG0Mul i j i p hp.1.1 hp.1.2 hp.1.1).trans (hG0Id i p hp.1.1)
    have hij : g0 i j p * g0 j i p = 1 := (hG0Mul j i j p hp.1.2 hp.1.1 hp.1.2).trans (hG0Id j p hp.1.2)
    have hM : Matrix.of (fun l m : Fin 2 =>
        (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g0 i j x l m) p v)) =
        g0 i j p * M i p v - M j p v * g0 i j p := by
      rw [hMVal,hMVal]
      exact (hBetaOverlap i j p hp.1 v).trans
        (model_derivative _ _ _ _ _ _ angleWeight hji (hDOverlap i j p hp.1 v))
    exact ⟨hM,relative_transition _ _ _ _ _ _ hij ((hBOverlap i j p hp v).symm.trans hM)⟩
  run_tac liftM (recordBoundary "ACTUAL_MODEL_CLM_LIE_DERIVATIVE_AND_SIGNED_RELATIVE_CHANGES")
  exact ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,
    B,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap,
    W,B₀,a₀,hWOpen,hWAxis,hB₀Smooth,hB₀Read,hB₀Leibniz,hB₀Metric,
    hBetaSmooth,hBetaLie,hBetaOverlap,hBetaAxis,hLocalAxis,
    I,ε₀,χ,η,D₀,hI,hε₀,hε₀₁,hεLe,hCoverSmall,hχ,hχBound,hχOne,hχSupport,hη,hηZero,
    hPreferred,hFar,hEvalSmooth,hMAlgebra,hOverlap⟩

run_cmd recordBoundary "EXACT_ORIGINAL_ANGULAR_COMPARISON_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalCoarseConnectionHasItsActualAngularComparisonModel
