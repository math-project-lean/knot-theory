import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch
import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalKillingCocycleBuildsItsSmoothCoarseBundle
import KnotHolonomy.ProofExecution20261113.OriginalLiftSuppliesTheWholePhysicalKillingAtlas

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalKillingAtlasBuildsItsActualCoarseBundle

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B890:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6c066b908d1b_B890_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B890" then
    IO.FS.withFile "B890_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev S := S4StereographicMetric.S4
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def emb (y : E2) : E4 := !₂[y 0,y 1,0,0]
private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def z5 (x : E5) : ℂ := (x 3 : ℂ) + (x 4 : ℂ) * Complex.I
private def power (ν : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
private def angular (ν : ℕ) (x : E4) : E4 :=
  !₂[x 0,x 1,(power ν (z4 x)).re,(power ν (z4 x)).im]

private theorem z4_re (x : E4) : (z4 x).re = x 2 := by
  simp [z4,Complex.add_re,Complex.mul_re]

private theorem z4_im (x : E4) : (z4 x).im = x 3 := by
  simp [z4,Complex.add_im,Complex.mul_im]

private theorem z5_re (x : E5) : (z5 x).re = x 3 := by
  simp [z5,Complex.add_re,Complex.mul_re]

private theorem z5_im (x : E5) : (z5 x).im = x 4 := by
  simp [z5,Complex.add_im,Complex.mul_im]

private theorem axis_of_normal_zero (x : S) (h : z5 (x : E5) = 0) :
    x ∈ RoundS4CyclicGeometry.axis := by
  change (x : E5) 3 = 0 ∧ (x : E5) 4 = 0
  exact ⟨by simpa only [z5_re, Complex.zero_re] using congrArg Complex.re h,
    by simpa only [z5_im, Complex.zero_im] using congrArg Complex.im h⟩

private theorem sphere_eq_from_coordinates (x y : S)
    (h₀ : (x : E5) 0 = (y : E5) 0) (h₁ : (x : E5) 1 = (y : E5) 1)
    (h₂ : (x : E5) 2 = (y : E5) 2) (hz : z5 (x : E5) = z5 (y : E5)) : x = y := by
  refine Subtype.ext ?_
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · change (x : E5) 3 = (y : E5) 3
    simpa only [z5_re] using congrArg Complex.re hz
  · change (x : E5) 4 = (y : E5) 4
    simpa only [z5_im] using congrArg Complex.im hz

private theorem coord_eq (x y : E4) (h₀ : x 0 = y 0) (h₁ : x 1 = y 1)
    (hz : z4 x = z4 y) : x = y := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · change x 2 = y 2
    simpa only [z4_re] using congrArg Complex.re hz
  · change x 3 = y 3
    simpa only [z4_im] using congrArg Complex.im hz

private theorem z4_sub_emb (x : E4) (y : E2) : z4 (x - emb y) = z4 x := by
  apply Complex.ext
  · simp [z4_re, PiLp.sub_apply, emb]
  · simp [z4_im, PiLp.sub_apply, emb]

private theorem angular_ball (ν : ℕ) (Q4 : E4 → E4) (hSurj : Surjective Q4)
    (hValues : ∀ x : E4, Q4 x 0 = x 0 ∧ Q4 x 1 = x 1 ∧
      z4 (Q4 x) = power ν (z4 x) ∧ ‖Q4 x‖ = ‖x‖)
    (y : E2) (r : ℝ) :
    angular ν '' Metric.ball (emb y) r = Metric.ball (emb y) r := by
  have hQ (x : E4) : Q4 x = angular ν x := by
    obtain ⟨h₀,h₁,hz,_⟩ := hValues x
    refine coord_eq _ _ h₀ h₁ (hz.trans ?_)
    symm
    apply Complex.ext
    · simp only [z4_re]
      rfl
    · simp only [z4_im]
      rfl
  have hSub (x : E4) : Q4 (x - emb y) = Q4 x - emb y := by
    apply coord_eq
    · rw [(hValues _).1,PiLp.sub_apply,PiLp.sub_apply,(hValues _).1]
    · rw [(hValues _).2.1,PiLp.sub_apply,PiLp.sub_apply,(hValues _).2.1]
    · simp only [z4_sub_emb,(hValues _).2.2.1]
  have hDist (x : E4) : dist (Q4 x) (emb y) = dist x (emb y) := by
    simp only [dist_eq_norm, ← hSub x, (hValues _).2.2.2]
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    change dist v (emb y) < r at hv
    change dist (angular ν v) (emb y) < r
    simpa only [hQ v] using (hDist v).trans_lt hv
  · intro hx
    obtain ⟨v,hv⟩ := hSurj x
    exact ⟨v,by
      change dist v (emb y) < r
      rw [← hDist v,hv]
      exact hx, (hQ v).symm.trans hv⟩

run_cmd recordBoundary "ACTUAL_AMBIENT_COORDINATES_AND_EXACT_CENTERED_BALL"

private def killing (ell : ℕ) (z : ℂ) : K :=
  if z = 0 then 1 else Matrix.diagonal ![(z / (‖z‖ : ℂ)) ^ (-(ell : ℤ)),
    (z / (‖z‖ : ℂ)) ^ ell]

private def conjugate (k a : K) : K := k.conjTranspose * a * k

private theorem star_mul (k : K) (hk : k ∈ SU2) : k.conjTranspose * k = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hk).1

private theorem mul_star (k : K) (hk : k ∈ SU2) : k * k.conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hk).1

private theorem conjugate_mem (k a : K) (hk : k ∈ SU2) (ha : a ∈ SU2) :
    conjugate k a ∈ SU2 := by
  have hs : k.conjTranspose ∈ SU2 := ((⟨k,hk⟩ : SU2)⁻¹).property
  exact SU2.mul_mem (SU2.mul_mem hs ha) hk

private theorem conjugate_one (k : K) (hk : k ∈ SU2) : conjugate k 1 = 1 := by
  rw [conjugate,mul_one,star_mul k hk]

private theorem conjugate_mul (k a b : K) (hk : k ∈ SU2) :
    conjugate k a * conjugate k b = conjugate k (a * b) := by
  calc
    _ = k.conjTranspose * a * (k * k.conjTranspose) * b * k := by
      simp only [conjugate,mul_assoc]
    _ = _ := by rw [mul_star k hk,mul_one,conjugate,mul_assoc k.conjTranspose a b]

private theorem as_diagonal (a : K) (h01 : a 0 1 = 0) (h10 : a 1 0 = 0) :
    a = Matrix.diagonal (fun i => a i i) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01,h10]

private theorem conjugate_diagonal (ell : ℕ) (z : ℂ) (a : K) (hk : killing ell z ∈ SU2)
    (h01 : a 0 1 = 0) (h10 : a 1 0 = 0) : conjugate (killing ell z) a = a := by
  have hComm : a * killing ell z = killing ell z * a := by
    by_cases hz : z = 0
    · simp [killing,hz]
    · conv_lhs => rw [as_diagonal a h01 h10]
      conv_rhs => rw [as_diagonal a h01 h10]
      simp only [killing,hz,ite_false,Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact mul_comm _ _
  rw [conjugate,mul_assoc,hComm,← mul_assoc,star_mul _ hk,one_mul]

run_cmd recordBoundary "SAME_PHYSICAL_KILLING_CONJUGATION_AND_DIAGONAL_AXIS"


theorem the_original_killing_atlas_builds_its_actual_coarse_bundle :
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
        ∀ i j, i ∈ RoundS4CyclicGeometry.axis → j ∈ RoundS4CyclicGeometry.axis →
          ∀ y ∈ V i ∩ V j, ∃ hy : y ∈ T,
            let a := axisProj ⟨y,hy⟩;
            a ∈ U i ∩ U j ∧ g0 i j y = g i j a ∧ g0 i j y 0 1 = 0 ∧ g0 i j y 1 0 = 0 := by
  intro E A hA S₀ F₀ E4₀ K₀ Vec₀ Sect₀ Smooth₀ hC hHerm hDet ν ell hPos hLt θ R rotate
    lift hLiftDet hTransport Γ push E2₀ Axis τ emb₀ radial scale d hSpec E5₀ normalRead radius
    normal basePart T z5₀ z4₀ power₀ Q base Sector one next L hLDet hLSmooth hLOne hLStep
  obtain ⟨q,hT,axisProj,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hFullAxis⟩ :=
    OriginalLiftSuppliesTheWholePhysicalKillingAtlas.the_original_lift_supplies_the_whole_physical_killing_atlas
      E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec L hLDet hLSmooth hLOne hLStep
  let N : Bool → E4 → S := fun c x => tube (axisChart c (base x),(x 2,x 3))
  let g : S → S → S → K := fun i j p => Matrix.of (fun a b : Fin 2 => inner ℂ (s j a p) (s i b p))
  let V : S → Set S := fun i => q '' U i
  obtain ⟨q',_hT',axisProj',_hOpenQ',_hSurj',hQVals',_hQFix',_hFiber',
    _hProjSmooth',hProjVals',hDescend⟩ :=
    OriginalKillingCocycleBuildsItsSmoothCoarseBundle.the_original_Killing_cocycle_builds_its_smooth_coarse_bundle.{0}
      ν ell hPos hLt
  have hSameQ : q' = q := by
    apply ContinuousMap.ext
    intro p
    obtain ⟨h₀,h₁,h₂,hz⟩ := hQVals p
    obtain ⟨h₀',h₁',h₂',hz'⟩ := hQVals' p
    exact sphere_eq_from_coordinates _ _ (h₀'.trans h₀.symm) (h₁'.trans h₁.symm)
      (h₂'.trans h₂.symm) (hz'.trans hz.symm)
  have hSameProj : axisProj' = axisProj := by
    funext p
    exact Subtype.ext ((hProjVals' p).2.trans (hProjVals p).2.symm)
  rw [hSameQ,hSameProj] at hDescend
  obtain ⟨g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead⟩ :=
    hDescend S U g (fun i => (hU i).1) (fun p => ⟨p,(hU p).2.1⟩)
      (fun i x y hx heq => (hU i).2.2.1 x hx y heq) hGSmooth hGSU hGId hGMul hGDeck hPhase
  run_tac liftM (recordBoundary "SAME_B889_QUOTIENT_AXIS_PROJECTION_AND_B854_BUNDLE")
  obtain ⟨_qKill,_hoKill,_hsKill,_hvKill,_hnKill,_heKill,hKill,_⟩ :=
    OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch.the_original_radius_preserving_killing_gauge_descends_its_actual_clutch.{0}
      ν ell hPos hLt PUnit
  have hKillSU (z : ℂ) : killing ell z ∈ SU2 := (hKill z).1
  let κ : S → K := fun x => killing ell (z5 (x : E5))
  have hPull (i j x : S) (hx : x ∈ U i ∩ U j) :
      g0 i j (q x) = conjugate (κ x) (g i j x) := hG0Formula i j x hx
  have hLiftMem (i x y : S) (hxy : q x = y) (hy : y ∈ V i) : x ∈ U i := by
    obtain ⟨w,hw,hwy⟩ := hy
    exact (hU i).2.2.1 w hw x (hwy.trans hxy.symm)
  have hG0Id (i y : S) (hy : y ∈ V i) : g0 i i y = 1 := by
    obtain ⟨x,hx,hxy⟩ := hy
    calc
      g0 i i y = conjugate (κ x) (g i i x) := hxy ▸ hPull i i x ⟨hx,hx⟩
      _ = 1 := by
        have hValue : g i i x = 1 := hGId i x hx
        rw [hValue,conjugate_one _ (hKillSU _)]
  have hG0Mul (i j k y : S) (hi : y ∈ V i) (hj : y ∈ V j) (hk : y ∈ V k) :
      g0 j k y * g0 i j y = g0 i k y := by
    obtain ⟨x,hxi,hxy⟩ := hi
    have hxj := hLiftMem j x y hxy hj
    have hxk := hLiftMem k x y hxy hk
    rw [← hxy,hPull j k x ⟨hxj,hxk⟩,hPull i j x ⟨hxi,hxj⟩,hPull i k x ⟨hxi,hxk⟩,
      conjugate_mul _ _ _ (hKillSU _),hGMul i j k x hxi hxj hxk]
  have hG0SU (i j y : S) (hy : y ∈ V i ∩ V j) : g0 i j y ∈ SU2 := by
    obtain ⟨x,hxi,hxy⟩ := hy.1
    have hxj := hLiftMem j x y hxy hy.2
    rw [← hxy,hPull i j x ⟨hxi,hxj⟩]
    exact conjugate_mem _ _ (hKillSU _) (hGSU i j x ⟨hxi,hxj⟩)
  run_tac liftM (recordBoundary "COMMON_ORIGINAL_PREIMAGE_AND_EXACT_COARSE_SU2_COCYCLE")
  obtain ⟨Q4,_Q5,_q3,_q4,_hOpenQ4,hSurjQ4,_hOpenQ5,_hSurjQ5,hQ4Vals,_⟩ :=
    OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts.the_original_sphere_angular_quotient_commutes_with_its_two_native_charts
      ν ell hPos hLt
  have hAxisV (i : S) (hi : i ∈ RoundS4CyclicGeometry.axis) : V i = U i := by
    obtain ⟨c,y₀,r,_hCenter,_hr,_hrHalf,hRegion,hWD,_hRot,_hScale,_hRad⟩ := hAxisU i hi
    let W : Set E4 := Metric.ball (emb y₀) r
    have hUi : U i = N c '' W := hRegion
    have hChart : EqOn (q ∘ N c) (N c ∘ angular ν) W := by
      intro x hx
      exact ((hCoordinates c).2.2.2.1 x (hWD hx)).2.2.1
    have hBall : angular ν '' W = W := angular_ball ν Q4 hSurjQ4 hQ4Vals y₀ r
    change q '' U i = U i
    rw [hUi]
    calc
      q '' (N c '' W) = (q ∘ N c) '' W := Set.image_image _ _ _
      _ = (N c ∘ angular ν) '' W := hChart.image_eq
      _ = N c '' (angular ν '' W) := (Set.image_image (N c) (angular ν) W).symm
      _ = N c '' W := by rw [hBall]
  have hAxisPull (i j : S) (hi : i ∈ RoundS4CyclicGeometry.axis)
      (hj : j ∈ RoundS4CyclicGeometry.axis) (y : S) (hy : y ∈ V i ∩ V j) :
      ∃ hyT : y ∈ T, let a := axisProj ⟨y,hyT⟩
        a ∈ U i ∩ U j ∧ g0 i j y = g i j a ∧ g0 i j y 0 1 = 0 ∧ g0 i j y 1 0 = 0 := by
    obtain ⟨x,hxi,hxy⟩ := hy.1
    have hxj := hLiftMem j x y hxy hy.2
    obtain ⟨hxT,hAxisMem,hGProj,h01,h10⟩ := hFullAxis i j hi hj x ⟨hxi,hxj⟩
    obtain ⟨hqT,hqProj⟩ := hProjQ x hxT
    have hyT : y ∈ T := hxy ▸ hqT
    have hProj : axisProj ⟨y,hyT⟩ = axisProj ⟨x,hxT⟩ := by
      subst y
      exact hqProj
    have hGProj' : g i j x = g i j (axisProj ⟨x,hxT⟩) := hGProj
    have hValue : g0 i j y = g i j (axisProj ⟨x,hxT⟩) := by
      rw [← hxy,hPull i j x ⟨hxi,hxj⟩,hGProj']
      exact conjugate_diagonal ell _ _ (hKillSU _) h01 h10
    refine ⟨hyT,?_⟩
    dsimp only
    exact ⟨hProj.symm ▸ hAxisMem,hValue.trans (congrArg (g i j) hProj.symm),
      (congrArg (fun k : K => k 0 1) hValue).trans h01,
      (congrArg (fun k : K => k 1 0) hValue).trans h10⟩
  run_tac liftM (recordBoundary "SAME_B837_AXIS_BALL_AND_LITERAL_DOWNSTAIRS_AXIS_TRANSITION")
  exact ⟨q,hT,axisProj,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hFullAxis,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisPull⟩

run_cmd recordBoundary "EXACT_ORIGINAL_COARSE_BUNDLE_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalKillingAtlasBuildsItsActualCoarseBundle
