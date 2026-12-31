import KnotHolonomy.ProofExecution20261113.ConstantNativeDeckFramesReadTheActualAxisConnection
import KnotHolonomy.ProofExecution20261113.OriginalExistingNativeFramesRealizeThePrescribedSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalAxisConnectionFormsExtendAcrossTheSameCoarseAtlas
import KnotHolonomy.ProofExecution20261113.OriginalAxisRetractionPullsBackTheSameNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalKillingAtlasSuppliesItsActualRegularConnection

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoarseBundleHasItsActualSmoothAxisReference

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B899:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_88360041cb57_B899_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B899" then
    IO.FS.withFile "B899_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Vec (p : Sphere) := TangentSpace (𝓡 4) p
private abbrev TS := TangentBundle (𝓡 4) Sphere
private abbrev Axis := RoundS4CyclicGeometry.axis
private abbrev Form := Fin 2 → Fin 2 → (p : Sphere) → Vec p →L[ℝ] ℂ

private theorem closed_axis : IsClosed Axis := by
  have hAmbient (i : Fin 5) : Continuous (fun p : E5 => p i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i
  have hc (i : Fin 5) : Continuous (fun p : Sphere => (p : E5) i) :=
    (hAmbient i).comp continuous_subtype_val
  exact (isClosed_eq (hc 3) continuous_const).inter (isClosed_eq (hc 4) continuous_const)

private def extendAxis {T : Set Sphere} {hT : IsOpen T}
    (projection : (⟨T,hT⟩ : TopologicalSpace.Opens Sphere) → Sphere) (p : Sphere) : Sphere :=
  @dite Sphere (p ∈ T) (Classical.propDecidable _) (fun hp => projection ⟨p,hp⟩) (fun _ => p)

private theorem extendAxis_apply {T : Set Sphere} {hT : IsOpen T}
    (projection : (⟨T,hT⟩ : TopologicalSpace.Opens Sphere) → Sphere) {p : Sphere} (hp : p ∈ T) :
    extendAxis projection p = projection ⟨p,hp⟩ := dite_eq_left hp

private theorem extendAxis_smooth {T : Set Sphere} {hT : IsOpen T}
    (projection : (⟨T,hT⟩ : TopologicalSpace.Opens Sphere) → Sphere)
    (h : ContMDiff (𝓡 4) (𝓡 4) ∞ projection) :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (extendAxis projection) T := by
  intro p hp
  let Tube : TopologicalSpace.Opens Sphere := ⟨T,hT⟩
  let x : Tube := ⟨p,hp⟩
  have hh : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun q : Tube => extendAxis projection q) x :=
    h.contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun q : Tube => extendAxis_apply projection q.property))
  exact ((contMDiffAt_subtype_iff (U := Tube) (f := extendAxis projection) (x := x)).mp hh).contMDiffWithinAt

private def emb (y : E2) : E4 := !₂[y 0,y 1,0,0]
private def base (x : E4) : E2 := !₂[x 0,x 1]
private def scale (t : ℝ) (x : E4) : E4 := !₂[x 0,x 1,t*x 2,t*x 3]

private theorem scale_zero (x : E4) : scale 0 x = emb (base x) := by
  ext i
  fin_cases i <;> simp [scale,emb,base]

private def flatten : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => emb (base x)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [emb,base,PiLp.add_apply]
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [emb,base,PiLp.smul_apply] }

private abbrev push (N : E4 → Sphere) (x v : E4) : Vec (N x) :=
  mfderiv 𝓘(ℝ,E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)

private theorem projected_tangent {N : E4 → Sphere} {P : Sphere → Sphere} {x : E4}
    (hN : ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ N)
    (hP : MDifferentiableAt (𝓡 4) (𝓡 4) P (N x))
    (hGerm : P ∘ N =ᶠ[𝓝 x] fun x => N (emb (base x))) (v : E4) :
    (mfderiv (𝓡 4) (𝓡 4) P (N x) (push N x v) : E4) =
      (push N (emb (base x)) (emb (base v)) : E4) := by
  let v' := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have hG : P ∘ N =ᶠ[𝓝 x] N ∘ flatten := hGerm
  have hLeft := mfderiv_comp_apply x hP (hN.mdifferentiableAt (by simp)) v'
  have hMiddle := DFunLike.congr_fun (hG.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := 𝓡 4)) v'
  have hRight := mfderiv_comp_apply x (hN.mdifferentiableAt (by simp)
    (x := flatten x)) (flatten.mdifferentiableAt (x := x)) v'
  change (mfderiv 𝓘(ℝ,E4) (𝓡 4) (P ∘ N) x v' : E4) =
    (mfderiv 𝓘(ℝ,E4) (𝓡 4) (N ∘ flatten) x v' : E4) at hMiddle
  have hf : (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) flatten x : E4 →L[ℝ] E4) = flatten :=
    flatten.mfderiv_eq
  rw [hf] at hRight
  exact hLeft.symm.trans (hMiddle.trans hRight)

run_cmd recordBoundary "SAME_OPEN_RETRACTION_AND_FLAT_DERIVATIVE"

private theorem form_eval_smooth {U : Set Sphere} (hU : IsOpen U)
    (a : (p : Sphere) → Vec p →L[ℝ] ℂ)
    (ha : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4 →L[ℝ] ℂ)) ∞
      (fun p => (⟨p,a p⟩ : Bundle.TotalSpace (E4 →L[ℝ] ℂ) (fun p : Sphere => Vec p →L[ℝ] ℂ))) U) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : TS => a t.proj t.snd) ((fun t : TS => t.proj) ⁻¹' U) := by
  intro t ht
  let H := fun t : TS => (⟨t.proj,a t.proj⟩ : Bundle.TotalSpace (E4 →L[ℝ] ℂ)
    (fun p : Sphere => Vec p →L[ℝ] ℂ))
  have Hs : ContMDiffAt (𝓡 4).tangent ((𝓡 4).prod 𝓘(ℝ,E4 →L[ℝ] ℂ)) ∞ H t :=
    ((ha t.proj ht).contMDiffAt (hU.mem_nhds ht)).comp t
      (Bundle.contMDiff_proj (TangentSpace (𝓡 4))).contMDiffAt
  have HEval : ContMDiffAt (𝓡 4).tangent ((𝓡 4).prod 𝓘(ℝ,ℂ)) ∞
      (fun t : TS => (⟨t.proj,a t.proj t.snd⟩ : Bundle.TotalSpace ℂ (Bundle.Trivial Sphere ℂ))) t :=
    Hs.clm_bundle_apply (contMDiffAt_id : ContMDiffAt (𝓡 4).tangent (𝓡 4).tangent ∞ (fun t : TS => t) t)
  have h := (contMDiffAt_totalSpace.mp HEval).2
  simp only [Bundle.Trivial.fiberBundle_trivializationAt'] at h
  exact h.contMDiffWithinAt

run_cmd recordBoundary "LITERAL_SMOOTH_COTANGENT_FORMS_EVALUATE_ON_TANGENTS"


set_option linter.unusedTactic false in
theorem the_original_coarse_bundle_has_its_actual_smooth_axis_reference :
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
            ∀ i, i ∈ RoundS4CyclicGeometry.axis → ∃ (c : Bool) (y₀ : E2) (R₀ ρ : ℝ),
              i = N c (emb y₀) ∧ 0 < ρ ∧ ρ < R₀ ∧ R₀ < Real.pi / 2 ∧ ρ ≤ 1 ∧
              U i = N c '' Metric.ball (emb y₀) R₀ ∧ Metric.ball (emb y₀) R₀ ⊆ D ∧
              ∀ x ∈ Metric.ball (emb y₀) ρ, N c x ∈ W ∩ V i ∧ ∀ v : E4,
                let z := N c (emb (base x));
                let Bval := β i (N c x) (push (N c) x v);
                Bval = Γ (s i) z (push (N c) (emb (base x)) (emb (base v))) ∧
                  Bval 0 1 = 0 ∧ Bval 1 0 = 0 := by
  intro E A hA S₀ F₀ E4₀ K₀ Vec₀ Sect₀ Smooth₀ hC hHerm hDet ν ell hPos hLt θ R rotate
    lift hLiftDet hTransport Γ push₀ E2₀ Axis₀ τ emb₀ radial scale₀ d hSpec E5₀ normalRead radius
    normal basePart T z5₀ z4₀ power Q base₀ Sector one next L hLDet hLSmooth hLOne hLStep
  obtain ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,
    B,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap⟩ :=
    OriginalKillingAtlasSuppliesItsActualRegularConnection.the_original_killing_atlas_supplies_its_actual_regular_connection
      E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec L hLDet hLSmooth hLOne hLStep
  let N : Bool → E4 → Sphere := fun c x => tube (axisChart c (base x),(x 2,x 3))
  let D : Set E4 := {x | radius (x 2,x 3) < ε}
  let V : Sphere → Set Sphere := fun i => q '' U i
  let g : Sphere → Sphere → Sphere → Mat := fun i j p =>
    Matrix.of (fun a b : Fin 2 => inner ℂ (s j a p) (s i b p))
  let projectAxis : Sphere → Sphere := extendAxis retract
  have hVOpen (i : Sphere) : IsOpen (V i) := hOpenQ (U i) (hU i).1
  have hAllCover (p : Sphere) : ∃ i : Sphere, p ∈ V i := by
    obtain ⟨x,hx⟩ := hSurj p
    exact ⟨x,x,(hU x).2.1,hx⟩
  have hSelfAxis (p : Sphere) (hp : p ∈ Axis) : p ∈ V p :=
    ⟨p,(hU p).2.1,hQFix p hp⟩
  have hMapAxis (i : Sphere) (hi : i ∈ Axis) (p : Sphere) (hp : p ∈ V i) :
      p ∈ T ∧ projectAxis p ∈ U i := by
    obtain ⟨hTp,hP,_⟩ := hAxisDown i i hi hi p ⟨hp,hp⟩
    exact ⟨hTp, by rw [show projectAxis p = retract ⟨p,hTp⟩ from extendAxis_apply retract hTp]; exact hP.1⟩
  have hDownEq (i : Sphere) (hi : i ∈ Axis) (j : Sphere) (hj : j ∈ Axis) (p : Sphere)
      (hp : p ∈ V i ∩ V j) : g0 i j p = g i j (projectAxis p) := by
    obtain ⟨hTp,_hP,hg,_⟩ := hAxisDown i j hi hj p hp
    rw [show projectAxis p = retract ⟨p,hTp⟩ from extendAxis_apply retract hTp]
    exact hg
  have hPSmooth : ContMDiffOn (𝓡 4) (𝓡 4) ∞ projectAxis T := extendAxis_smooth retract hProjSmooth
  obtain ⟨axisForm,hAxisFormValue,hAxisFormSmooth,hAxisFormLie,hAxisFormChanges⟩ :=
    OriginalAxisRetractionPullsBackTheSameNativeConnection.the_original_axis_retraction_pulls_back_the_same_native_connection
      E A hA hC hHerm hDet Sphere Axis U V s T projectAxis g0 hT hPSmooth
      (fun i hi => ⟨(hU i).1,hVOpen i,(fun p hp => (hMapAxis i hi p hp).1),
        (hU i).2.2.2.1,(hU i).2.2.2.2.1,(fun p hp => (hMapAxis i hi p hp).2)⟩)
      (fun i hi j hj p hp => hDownEq i hi j hj p hp)
  run_tac liftM (recordBoundary "SAME_B898_COARSE_ATLAS_AND_EXACT_B896_PULLED_AXIS_FORMS")
  obtain ⟨W,a₀,hWOpen,hWAxis,hA₀,hChanges,hNearAxis⟩ :=
    OriginalAxisConnectionFormsExtendAcrossTheSameCoarseAtlas.the_original_axis_connection_forms_extend_across_the_same_coarse_atlas
      Sphere V g0 hVOpen hAllCover hG0Smooth hG0SU hG0Id hG0Mul
      Axis Axis closed_axis (fun p hp => ⟨p,hp,hSelfAxis p hp⟩)
      axisForm (fun i hi => ⟨hAxisFormSmooth i hi,hAxisFormLie i hi⟩) hAxisFormChanges
  let β : Sphere → (p : Sphere) → Vec p → Mat :=
    fun i p v => Matrix.of (fun a b : Fin 2 => a₀ i a b p v)
  have hBetaSmooth (i : Sphere) (a b : Fin 2) :
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞ (fun t : TS => β i t.proj t.snd a b)
        ((fun t : TS => t.proj) ⁻¹' V i) :=
    form_eval_smooth (hVOpen i) (a₀ i a b) ((hA₀ i).1 a b)
  have hBetaAxis (i : Sphere) (hi : i ∈ Axis) (p : Sphere) (hp : p ∈ W ∩ V i) (v : Vec p) :
      β i p v = Γ (s i) (projectAxis p) (mfderiv (𝓡 4) (𝓡 4) projectAxis p v) :=
    (hNearAxis i hi p hp v).trans (hAxisFormValue i hi p hp.2 v)
  let indexAt : Sphere → Sphere := fun p => Classical.choose (hAllCover p)
  have hBase (i : Sphere) : (e i).baseSet = V i := (hTriv i).1
  have hBaseSets : (fun i : Sphere => (e i).baseSet) = V := funext hBase
  have hMem (i p : Sphere) : p ∈ (e i).baseSet ↔ p ∈ V i := by rw [hBase i]
  obtain ⟨B₀,hB₀Smooth,hB₀Read,hB₀Leibniz,hB₀Metric⟩ :=
    OriginalExistingNativeFramesRealizeThePrescribedSU2Connection.the_original_existing_native_frames_realize_the_prescribed_SU2_connection
      E₀ Sphere e indexAt g0 a₀
      (fun p => (hMem (indexAt p) p).mpr (Classical.choose_spec (hAllCover p)))
      (fun i => (hTriv i).2)
      (fun i p hp => hUnitDet i p ((hMem i p).mp hp))
      (fun i j p hp => hRead i j p ⟨(hMem i p).mp hp.1,(hMem j p).mp hp.2⟩)
      (fun i j a b => by rw [hBaseSets]; exact hG0Smooth i j a b)
      (fun i a b => by rw [hBaseSets]; exact (hA₀ i).1 a b)
      (fun i j p hp => hChanges i j p ⟨(hMem i p).mp hp.1,(hMem j p).mp hp.2⟩)
      (fun i p hp => (hA₀ i).2 p ((hMem i p).mp hp))
  run_tac liftM (recordBoundary "SAME_B894_COEFFICIENTS_AND_B892_ACTUAL_SMOOTH_REFERENCE_CONNECTION")
  have hLocalAxis (i : Sphere) (hi : i ∈ Axis) :
      ∃ (c : Bool) (y₀ : E2) (R₀ ρ : ℝ),
        i = N c (emb y₀) ∧ 0 < ρ ∧ ρ < R₀ ∧ R₀ < Real.pi / 2 ∧ ρ ≤ 1 ∧
        U i = N c '' Metric.ball (emb y₀) R₀ ∧ Metric.ball (emb y₀) R₀ ⊆ D ∧
        ∀ x ∈ Metric.ball (emb y₀) ρ, N c x ∈ W ∩ V i ∧ ∀ v : E4,
          let z := N c (emb (base x));
          let Bval := β i (N c x) (push (N c) x v);
          Bval = Γ (s i) z (push (N c) (emb (base x)) (emb (base v))) ∧
            Bval 0 1 = 0 ∧ Bval 1 0 = 0 := by
    obtain ⟨c,y₀,r,hCenterValue,hr,hrHalf,hRegion,hWD,hRotate,hScale,_hRadial⟩ := hAxisU i hi
    have hCenter : N c (emb y₀) = i := hCenterValue
    let Wbig := Metric.ball (emb y₀) r
    have hNC : ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ (N c) := (hCoordinates c).1
    have hUI : U i = N c '' Wbig := hRegion
    have hInclD : Wbig ⊆ D := hWD
    have hChartOpen : IsOpen (N c ⁻¹' W) := hWOpen.preimage hNC.continuous
    have hCenterW : emb y₀ ∈ N c ⁻¹' W := by
      change N c (emb y₀) ∈ W
      rw [hCenter]
      exact hWAxis hi
    obtain ⟨δ,hδ,hδW⟩ := Metric.isOpen_iff.mp hChartOpen (emb y₀) hCenterW
    let ρ : ℝ := min (r / 2) (min (δ / 2) 1)
    have hρ : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) zero_lt_one)
    have hρr : ρ < r := (min_le_left _ _).trans_lt (by linarith)
    have hρδ : ρ ≤ δ := (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    have hρOne : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨c,y₀,r,ρ,hCenter.symm,hρ,hρr,hrHalf,hρOne,hUI,hInclD,?_⟩
    have hMaps : MapsTo (N c) Wbig (U i) := by
      intro x hx
      rw [hUI]
      exact ⟨x,hx,rfl⟩
    have hOn (x : E4) (hx : x ∈ Wbig) :=
      (hCoordinates c).2.2.2.1 x (hInclD hx)
    have hEq : EqOn (R ∘ N c) (N c ∘ rotate) Wbig := fun x hx => (hOn x hx).2.2.2.1
    have hAxisFormula :=
      (ConstantNativeDeckFramesReadTheActualAxisConnection.constant_native_deck_frames_read_the_actual_axis_connection
        E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport (U i) (s i)
        (hU i).1 (hU i).2.2.2.1 (hU i).2.2.2.2.1
        (N c) Wbig hNC Metric.isOpen_ball hMaps hRotate hEq
        (fun x hx => (hU i).2.2.2.2.2 (N c x) (hMaps hx))).2.2.2
    intro x hx
    have hxBig : x ∈ Wbig := Metric.ball_subset_ball hρr.le hx
    have hxW : N c x ∈ W := hδW (Metric.ball_subset_ball hρδ hx)
    have hxV : N c x ∈ V i := by
      have hV : V i = U i := hAxisV i hi
      rw [hV]
      exact hMaps hxBig
    have hxFlat : emb (base x) ∈ Wbig := by
      rw [← scale_zero]
      exact hScale x hxBig 0 ⟨le_rfl,zero_le_one⟩
    have hRetraction (z : E4) (hz : z ∈ Wbig) : projectAxis (N c z) = N c (emb (base z)) := by
      obtain ⟨ht,he⟩ := (hOn z hz).2.2.2.2
      exact (extendAxis_apply retract ht).trans he
    have hp : N c x ∈ T := (hMapAxis i hi (N c x) hxV).1
    have hPAt : MDifferentiableAt (𝓡 4) (𝓡 4) projectAxis (N c x) :=
      ((hPSmooth (N c x) hp).contMDiffAt (hT.mem_nhds hp)).mdifferentiableAt (by simp)
    have hGerm : projectAxis ∘ N c =ᶠ[𝓝 x] fun z => N c (emb (base z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxBig] with z hz
      exact hRetraction z hz
    refine ⟨⟨hxW,hxV⟩,?_⟩
    intro v z Bval
    have hDiff := projected_tangent hNC hPAt hGerm v
    have hProjVal := hRetraction x hxBig
    have hBeta : Bval = Γ (s i) z (push (N c) (emb (base x)) (emb (base v))) := by
      change β i (N c x) (push (N c) x v) = _
      calc
        _ = Γ (s i) (projectAxis (N c x)) (mfderiv (𝓡 4) (𝓡 4) projectAxis (N c x) (push (N c) x v)) :=
          hBetaAxis i hi _ ⟨hxW,hxV⟩ _
        _ = _ := congrArg₂ (fun (p : Sphere) (w : E4) => Γ (s i) p w) hProjVal hDiff
    obtain ⟨hValue,h01,h10,_⟩ := hAxisFormula x hxFlat v
    exact ⟨hBeta, (congrArg (fun A : Mat => A 0 1) (hBeta.trans hValue.symm)).trans h01,
      (congrArg (fun A : Mat => A 1 0) (hBeta.trans hValue.symm)).trans h10⟩
  run_tac liftM (recordBoundary "SAME_CENTERED_CHART_HAS_LITERAL_DIAGONAL_AXIS_READOUT")
  exact ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,
    B,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap,
    W,B₀,a₀,hWOpen,hWAxis,hB₀Smooth,
    (fun i s₀ p hp => hB₀Read i s₀ p ((hMem i p).mpr hp)),hB₀Leibniz,hB₀Metric,
    hBetaSmooth,(fun i => (hA₀ i).2),hChanges,hBetaAxis,hLocalAxis⟩

run_cmd recordBoundary "EXACT_ORIGINAL_AXIS_REFERENCE_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalCoarseBundleHasItsActualSmoothAxisReference
