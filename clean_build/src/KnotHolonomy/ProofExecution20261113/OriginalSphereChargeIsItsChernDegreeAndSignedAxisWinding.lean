import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeRoundMeasure
import KnotHolonomy.ProofExecution20261113.OriginalNativeChernNumberIsItsActualIntegralClutchDegree
import KnotHolonomy.ProofExecution20261113.OriginalSphereRelativeStokesAcrossTheActualThinAxis
import KnotHolonomy.ProofExecution20261113.OriginalNativeKillingReadbackGivesTheCoverChargeIntegral
import KnotHolonomy.ProofExecution20261113.OriginalAngularModelHasTheActualTubeChargeCorrection
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicLineCurvatureGivesTheActualSignedWindingMass
import KnotHolonomy.ProofExecution20261113.OriginalConstantDeckAtlasSuppliesItsAdaptedAxisFrames

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function MeasureTheory CategoryTheory DifferentialGeometry.Topology Module KnotHolonomy.Topology.CircleFundamentalGroup
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle MeasureTheory Interval ENNReal unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereChargeIsItsChernDegreeAndSignedAxisWinding

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B920:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9645b56d6ba5_B920_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem multiply_angular_weight (ν ell : ℕ) (m : ℤ) (hν : ν ≠ 0) :
    (ν : ℂ) * ((2 * ((ell : ℝ) / (ν : ℝ)) * (m : ℝ) : ℝ) : ℂ) =
      2 * (ell : ℂ) * (m : ℂ) := by
  have hν' : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hν
  push_cast
  field_simp

private def chargeClaim : Prop :=
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Sect := (p : S) → E.Fiber p;
let Smooth := fun (s : Sect) =>
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s p));
∀ (hC : ∀ (f : S → ℂ) (s : Sect), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f → Smooth s →
    ∀ (p : S) (v : Vec p),
      A (fun q => f q • s q) p v = f p • A s p v + (mvfderiv (𝓡 4) f p v) • s p),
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
(∀ sigmaNative : Sect, Smooth sigmaNative → ∃ tauNative : Sect, Smooth tauNative ∧
    (∀ p : S, tauNative (R p) = lift p (sigmaNative p)) ∧
    ∀ (p : S) (v : Vec p),
      A tauNative (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = lift p (A sigmaNative p v)) →
let Γ := fun (s : Fin 2 → Sect) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let push := fun (N : E4 → S) (x v : E4) =>
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
let E2 := EuclideanSpace ℝ (Fin 2);
let Axis := ↥RoundS4CyclicGeometry.axis;
let tauNative : K := Matrix.diagonal ![(Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))) ^ (-(ell : ℤ)),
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
let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (Vec (p : S))) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
(∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (Vec (p : S)), Adapted p b) →
ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
  (fun w : Bundle.TotalSpace F E.Fiber => Bundle.TotalSpace.mk' F (R w.proj) (lift w.proj w.snd)) →
let proj : (p : Axis) → E.Fiber (p : S) →ₗ[ℂ] E.Fiber (p : S) :=
  fun p => (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
    ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S) →ₗ[ℂ] E.Fiber (p : S));
let readProj := fun (a : S) (p : Axis) =>
  let chart := S4LocalTwistedCharts.fundamentalChart E a;
  LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    ((chart.continuousLinearMapAt ℂ (p : S)).toLinearMap.comp
      ((proj p).comp (chart.symmL ℂ (p : S)).toLinearMap));
∀ (axisBivector : (p : Axis) → ⋀[ℝ]^2 (Vec (p : S))) (lineCurvature : Axis → ℂ),
  (∀ (p : Axis) (b : Basis (Fin 4) ℝ (Vec (p : S))), Adapted p b →
    axisBivector p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]) →
  (∀ (a : S) (p : Axis) (hp : (p : S) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
    let c := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a (p : S) hp (axisBivector p);
    lineCurvature p = Matrix.trace (readProj a p * c)) →
  Continuous lineCurvature →
let upCurv := fun (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : Vec p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
∀ (upWedge : (p : S) → AlternatingMap ℝ (Vec p) ℂ (Fin 4)) (upDensity : S → ℂ),
  (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (v : Fin 4 → Vec p),
    upWedge p v = (2 : ℂ) * Matrix.trace
      (upCurv a p hp (v 0) (v 1) * upCurv a p hp (v 2) (v 3) -
        upCurv a p hp (v 0) (v 2) * upCurv a p hp (v 1) (v 3) +
        upCurv a p hp (v 0) (v 3) * upCurv a p hp (v 1) (v 2))) →
  (∀ (p : S) (v : Fin 4 → Vec p),
    upWedge p v = (S4OutwardRoundVolume.outwardRoundVolume p v : ℂ) * upDensity p) →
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
  (∀ j (sigmaNative : Sect), Smooth sigmaNative → ∃ σj : Sect, Smooth σj ∧ ∀ p, σj (Sector j p) = L j p (sigmaNative p)) →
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
        (∀ p ∈ U i, Matrix.of (fun a b : Fin 2 => inner ℂ (s i a (R p)) (lift p (s i b p))) = tauNative)) ∧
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
          tauNative ^ j₀ * g i j p * (tauNative ^ j₀).conjTranspose) ∧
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
            ∃ (axisLabels : Finset S) (ε₀ : ℝ) (χ : ℝ → ℝ)
              (η : (p : S) → Vec p →L[ℝ] ℝ) (D₀ : S → (p : S) → Vec p →L[ℝ] K),
              let βlin : S → (p : S) → Vec p →L[ℝ] K := fun i p =>
                ContinuousLinearMap.pi (fun j : Fin 2 =>
                  ContinuousLinearMap.pi (fun k : Fin 2 => a₀ i j k p));
              let M := fun (i p : S) => βlin i p - angularWeight • D₀ i p;
              let a := fun (i p : S) (v : Vec p) => B i p v - M i p v;
              (∀ i ∈ axisLabels, i ∈ RoundS4CyclicGeometry.axis) ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ε₀ ≤ Real.sin ε ∧
              {p : S | rad p < ε₀} ⊆ W ∩ (⋃ i ∈ axisLabels, V i) ∧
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
              (∀ i j p, p ∈ (V i ∩ V j) ∩ O → ∀ v : Vec p,
                Matrix.of (fun l m : Fin 2 =>
                  (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g0 i j x l m) p v)) =
                    g0 i j p * M i p v - M j p v * g0 i j p ∧
                a j p v = g0 i j p * a i p v * g0 j i p) ∧
              let b := S4StereographicMetric.basis;
              let sigmaNative := S4StereographicMetric.sphereMap;
              let J := S4StereographicTransitionPositive.transition;
              let weight := S4StereographicMetric.conformalDensity;
              let O₄ : Set E4 := {x | z4 x ≠ 0};
              let Form := E4 [⋀^Fin 3]→L[ℝ] ℂ;
              let signed := fun (Tform : Form) =>
                (![Tform ![b 1,b 2,b 3],-Tform ![b 0,b 2,b 3],
                  Tform ![b 0,b 1,b 3],-Tform ![b 0,b 1,b 2] ] : Fin 4 → ℂ);
              let read := fun (C : S → (p : S) → Vec p →L[ℝ] K) (chart : E4 → S)
                (i : S) (j : Fin 4) (x : E4) => C i (chart x) (push chart x (b j));
              let diff := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
              let curv := fun (C : Fin 4 → E4 → K) (i j : Fin 4) (x : E4) =>
                diff i (C j) x - diff j (C i) x + C i x * C j x - C j x * C i x;
              let wedge := fun (C : Fin 4 → E4 → K) (x : E4) => (2 : ℂ) * Matrix.trace
                (curv C 0 1 x * curv C 2 3 x - curv C 0 2 x * curv C 1 3 x +
                  curv C 0 3 x * curv C 1 2 x);
              ∃ (Tg : Bool → E4 → Form) (fB fM : S → ℂ),
                (∀ c x, x ∉ O₄ → Tg c x = 0) ∧
                (∀ p, p ∉ O → fB p = 0 ∧ fM p = 0) ∧
                ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ fB O ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ fM O ∧
                (∀ c i, ContDiffOn ℝ ∞ (fun x => signed (Tg c x) i) O₄) ∧
                (∀ c R, 0 < R → ∃ C ≥ (0 : ℝ), ∀ i x,
                  x ∈ Metric.closedBall (0 : E4) R → ‖signed (Tg c x) i‖ ≤ C * ‖z4 x‖) ∧
                (∀ x ∈ O₄, ∀ v : Fin 3 → E4, Tg false x v =
                  Tg true (J x) (fun j => fderiv ℝ J x (v j))) ∧
                (∀ c x, x ∈ O₄ →
                  (∑ i : Fin 4, fderiv ℝ (fun y => signed (Tg c y) i) x (b i)) =
                    weight x • (fB (sigmaNative c x) - fM (sigmaNative c x))) ∧
                (∀ c i x, x ∈ O₄ → sigmaNative c x ∈ V i →
                  wedge (read B (sigmaNative c) i) x = weight x • fB (sigmaNative c x) ∧
                  wedge (read M (sigmaNative c) i) x = weight x • fM (sigmaNative c x)) ∧
                (∀ (L₀ : Set E4) (F₀ : E4 → S) (i : S) (c : Bool), IsOpen L₀ →
                  ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ F₀ L₀ → MapsTo F₀ L₀ (V i ∩ O) →
                  let chartRead : OpenPartialHomeomorph S E4 :=
                    if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH;
                  let q₀ := chartRead ∘ F₀;
                  ∀ x ∈ L₀,
                    wedge (read B F₀ i) x =
                      ((fderiv ℝ q₀ x).det * weight (q₀ x)) • fB (F₀ x) ∧
                    wedge (read M F₀ i) x =
                      ((fderiv ℝ q₀ x).det * weight (q₀ x)) • fM (F₀ x)) ∧
                letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
                letI : BorelSpace S := S4RoundVolume.borelSpace;
                let μ := S4RoundVolume.roundVolume;
                let area := Measure.map (axisChart false) ((volume : Measure E2).withDensity
                  (fun y : E2 => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb y))^2)));
                let normalize : ℂ := 1 / (8 * (Real.pi : ℂ)^2);
                let tubeSet := {p : S | rad p < Real.sin ε};
                let b₂ := fun j : Fin 2 => (EuclideanSpace.single j (1 : ℝ) : E2);
                let lineRead := fun (i : S) (j : Fin 2) (y : E2) =>
                  Γ (s i) (axisChart false y : S)
                    (mfderiv 𝓘(ℝ,E2) (𝓡 4) (fun u => (axisChart false u : S)) y (b₂ j)) 0 0;
                let lineCurl := fun i (y : E2) =>
                  (fderiv ℝ (lineRead i 1) y (b₂ 0) - fderiv ℝ (lineRead i 0) y (b₂ 1)).im;
                ∃ (hA₀ : CovariantDerivative.ContMDiffCovariantDerivative B₀ ∞)
                  (hC₀ : ∀ (f : S → ℂ) (s₀ : Sect₀),
                    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → Smooth₀ s₀ → ∀ p (v : Vec p),
                      B₀ (fun y => f y • s₀ y) p v = f p • B₀ s₀ p v + mvfderiv (𝓡 4) f p v • s₀ p),
                  let Rcurv := fun (i p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E₀ i).baseSet)
                    (v w : Vec p) =>
                    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
                      E₀ B₀ hA₀ hC₀ i p hp (exteriorPower.ιMulti ℝ 2 ![v,w]);
                  ∃ (referenceWedge : (p : S) → AlternatingMap ℝ (Vec p) ℂ (Fin 4))
                    (fRef : S → ℂ) (aCut cCut : ℝ) (cut : ℝ → ℝ),
                    let Ω := fun z : ℝ × ℝ => deriv cut (radius z) / radius z;
                    (∀ (i p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E₀ i).baseSet)
                      (v : Fin 4 → Vec p),
                      referenceWedge p v = (2 : ℂ) * Matrix.trace
                        (Rcurv i p hp (v 0) (v 1) * Rcurv i p hp (v 2) (v 3) -
                          Rcurv i p hp (v 0) (v 2) * Rcurv i p hp (v 1) (v 3) +
                          Rcurv i p hp (v 0) (v 3) * Rcurv i p hp (v 1) (v 2))) ∧
                    (∀ p (v : Fin 4 → Vec p),
                      referenceWedge p v = (S4OutwardRoundVolume.outwardRoundVolume p v : ℂ) * fRef p) ∧
                    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ fRef ∧ Integrable fRef μ ∧ Measurable fM ∧
                    0 < aCut ∧ aCut < cCut ∧ cCut < ε ∧ ContDiff ℝ ∞ cut ∧
                    (∀ t, t ≤ aCut → cut t = 1) ∧ (∀ t, cCut ≤ t → cut t = 0) ∧
                    (∀ t ∈ Set.Ico (0 : ℝ) (Real.pi / 2), cut t = χ (Real.sin t)) ∧
                    (∀ p, p ∉ tubeSet → fM p = fRef p) ∧
                    (∀ line : Axis → ℝ, Integrable line area →
                      (∀ i, i ∈ RoundS4CyclicGeometry.axis → ∀ y : E2,
                        (axisChart false y : S) ∈ U i →
                        lineCurl i y = (S4StereographicMetric.conformalFactor (emb y))^2 *
                          line (axisChart false y)) →
                      let m := -(∫ y, line y ∂area) / (2 * Real.pi);
                      (∀ (y : Axis) (z : ℝ × ℝ), (y : S) ≠ S4RoundVolume.southPole →
                        radius z < ε → z ≠ 0 →
                        ((Real.cos (radius z))^2 * Real.sinc (radius z)) •
                            (normalize * (fM (tube (y,z)) - fRef (tube (y,z)))) =
                          (((angularWeight / (2 * Real.pi^2)) * line y * Ω z : ℝ) : ℂ)) ∧
                      Integrable fM μ ∧
                      normalize * ((∫ p, fM p ∂μ) - (∫ p, fRef p ∂μ)) =
                        ((2 * angularWeight * m : ℝ) : ℂ)) ∧
                    Measurable (axisChart false) ∧ Integrable upDensity μ ∧
                    Integrable fB μ ∧ Integrable fM μ ∧
                    (∀ i, i ∈ RoundS4CyclicGeometry.axis → ∀ y : E2,
                      (axisChart false y : S) ∈ U i →
                      lineCurl i y = (S4StereographicMetric.conformalFactor (emb y))^2 *
                        (lineCurvature (axisChart false y)).im) ∧
                    (∫ p, fB p ∂μ) = (∫ p, fM p ∂μ) ∧
                    normalize * (∫ p, upDensity p ∂μ) =
                      (ν : ℂ) * (normalize * (∫ p, fB p ∂μ)) ∧
                    ∃ (k m : ℤ),
                      normalize * (∫ p, fRef p ∂μ) = (k : ℂ) ∧
                      (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p : Axis, lineCurvature p ∂area) = (m : ℂ) ∧
                      -(∫ p : Axis, (lineCurvature p).im ∂area) / (2 * Real.pi) = (m : ℝ) ∧
                      normalize * ((∫ p, fM p ∂μ) - (∫ p, fRef p ∂μ)) =
                        ((2 * angularWeight * (m : ℝ) : ℝ) : ℂ) ∧
                      normalize * (∫ p, upDensity p ∂μ) =
                        (ν : ℂ) * (k : ℂ) + 2 * (ell : ℂ) * (m : ℂ) ∧
                      (
                        let ChernSphere := ↥(Metric.sphere (0 : E4) 1);
                        let sigmaNative := (volume : Measure E4).toSphere;
                        let O := {x : E4 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2};
                        let U := Metric.ball (0 : E4) 2;
                        let qIn := S4StereographicMetric.sphereMap true;
                        let qOut := S4StereographicMetric.sphereMap false;
                        let b := S4StereographicMetric.basis;
                        let Frame := Fin 2 → (p : S) → E₀.Fiber p;
                        let Good := fun (W : Set S) (s : Frame) =>
                          IsOpen W ∧
                            (∀ j : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
                              (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s j p)) W) ∧
                            ∀ p ∈ W, Orthonormal ℂ (fun j : Fin 2 => s j p) ∧
                              E₀.determinant p (fun j : Fin 2 => s j p) = 1 ∧
                              ∀ v : E₀.Fiber p, (∑ j : Fin 2, inner ℂ (s j p) v • s j p) = v;
                        ∃ sIn sOut : Frame, Good (qIn '' U) sIn ∧ Good (qOut '' U) sOut ∧
                          let g := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
                            inner ℂ (sOut i (qIn x)) (sIn j (qIn x)));
                          let h := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
                            inner ℂ (sIn i (qIn x)) (sOut j (qIn x)));
                          let θ := fun (i : Fin 4) (x : E4) =>
                            h x * fderiv ℝ g x (b i);
                          let T := fun (i j k : Fin 4) (x : E4) => Matrix.trace
                            (θ i x * θ j x * θ k x + θ j x * θ k x * θ i x + θ k x * θ i x * θ j x -
                              θ i x * θ k x * θ j x - θ k x * θ j x * θ i x - θ j x * θ i x * θ k x);
                          let flux := fun u : ChernSphere =>
                            ((u : E4) 0 : ℂ) * T 1 2 3 u - ((u : E4) 1 : ℂ) * T 0 2 3 u +
                            ((u : E4) 2 : ℂ) * T 0 1 3 u - ((u : E4) 3 : ℂ) * T 0 1 2 u;
                          let F := fun x : E4 => (!₂[(g x 0 0).re, (g x 0 0).im,
                            (g x 0 1).re, (g x 0 1).im] : E4);
                          let eq := Metric.sphere (0 : E4) 1;
                          let D := fun x : E4 =>
                            Matrix.det (Matrix.of fun (i j : Fin 4) =>
                              (fderiv ℝ F x (b j)) i + F x i * x j);
                          ContDiffOn ℝ ∞ g O ∧ ContDiffOn ℝ ∞ h O ∧
                          (∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                            h x = (g x).conjTranspose) ∧
                          Integrable flux sigmaNative ∧
                          (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S, fRef p ∂μ) =
                            (-1 / (24 * (Real.pi : ℂ)^2)) * (∫ u : ChernSphere, flux u ∂sigmaNative) ∧
                          IsOpen O ∧ eq ⊆ O ∧ MapsTo F O eq ∧ ContDiffOn ℝ ∞ F O ∧
                          ∃ (f : ChernSphere → ChernSphere) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
                            (∀ u : ChernSphere, F u = (f u : E4)) ∧
                            (∀ u : ChernSphere, flux u = (-12 : ℂ) * (D u : ℂ)) ∧
                            Integrable (fun u : ChernSphere => D u) sigmaNative ∧ sigmaNative Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2) ∧
                            (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S, fRef p ∂μ) =
                              (1 / (2 * (Real.pi : ℂ)^2)) * ((∫ u : ChernSphere, D u ∂sigmaNative) : ℂ) ∧
                            let H := integralSingularHomology 3 ChernSphere;
                            let fCont : ContinuousMap ChernSphere ChernSphere := ⟨f, hf.continuous⟩;
                              integralSingularHomologyMap 3 fCont = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
                              (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S, fRef p ∂μ) = (k : ℂ)) ∧
                      (
                        let X := EuclideanSpace ℝ (Fin 2);
                        let E4 := S4StereographicMetric.E4;
                        letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
                        letI : BorelSpace S := S4RoundVolume.borelSpace;
                        let emb := fun x : X => (!₂[x 0, x 1, 0, 0] : E4);
                        let q := fun (c : Bool) (x : X) => S4StereographicMetric.sphereMap c (emb x);
                        let U := Metric.ball (0 : X) 2;
                        let native := fun c : Bool => if c then RoundS4CyclicGeometry.chartInfinityOPH
                          else RoundS4CyclicGeometry.chartZeroOPH;
                        let readDisk := fun (c : Bool) (p : S) => (!₂[native c p 0, native c p 1] : X);
                        let W := fun c : Bool => (native c).source ∩ readDisk c ⁻¹' U;
                        let b := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : X);
                        let col := fun (c : Bool) (x v : X) => mfderiv 𝓘(ℝ, X) (𝓡 4) (q c) x v;
                        let weight := fun x : X => (S4StereographicMetric.conformalFactor (emb x))^2;
                        let axChart := axisChart false;
                          let area := Measure.map axChart ((volume : Measure X).withDensity
                            (fun x => ENNReal.ofReal (weight x)));
                          ∃ n : ℕ,
                            let F := EuclideanSpace ℂ (Fin n);
                            ∃ (J : (q : S) → E.Fiber q →L[ℂ] F)
                              (R : (q : S) → F →L[ℂ] E.Fiber q),
                              (∀ (q : S) (v : E.Fiber q) (w : F),
                                inner ℂ (J q v) w = inner ℂ v (R q w)) ∧
                              (∀ (q : S) (v : E.Fiber q), R q (J q v) = v) ∧
                              (∀ a : S,
                                let e := S4LocalTwistedCharts.fundamentalChart E a;
                                ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℂ] F) ∞
                                  (fun q => (J q).comp (e.symmL ℂ q)) e.baseSet ∧
                                ContMDiffOn (𝓡 4) 𝓘(ℝ, F →L[ℂ] ASDSectors.SU2Model) ∞
                                  (fun q => (e.continuousLinearMapAt ℂ q).comp (R q)) e.baseSet) ∧
                            ∃ (hfix : ∀ (c : Bool) (x : X), q c x ∈ RoundS4CyclicGeometry.axis)
                              (e : Bool → Fin 2 → X → F),
                              let ax := fun (c : Bool) (x : X) => (⟨q c x, hfix c x⟩ : Axis);
                              let raw := fun (c : Bool) (i : Fin 2) (p : S) => R p (e c i (readDisk c p));
                              let det := fun (c : Bool) (p : S) => E.determinant p ![raw c 0 p,raw c 1 p];
                              let W₁ := fun c : Bool => W c ∩ {p | det c p ≠ 0};
                              let s := fun (c : Bool) (i : Fin 2) (p : S) =>
                                if i = 0 then raw c 0 p else (det c p)⁻¹ • raw c 1 p;
                              let β := fun (c : Bool) (i : Fin 2) (x : X) =>
                                inner ℂ (s c 0 (q c x)) (A (s c 0) (q c x) (col c x (b i)));
                              (∀ c : Bool, IsOpen (W₁ c) ∧ MapsTo (q c) U (W₁ c) ∧
                                (∀ i : Fin 2, ContDiffOn ℝ ∞ (e c i) U ∧
                                  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
                                    (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s c i p)) (W₁ c) ∧
                                  ContDiffOn ℝ ∞ (β c i) U) ∧
                                ∀ x ∈ U,
                                  s c 0 (q c x) = R (q c x) (e c 0 x) ∧
                                  Orthonormal ℂ (fun i : Fin 2 => s c i (q c x)) ∧
                                  E.determinant (q c x) (fun i : Fin 2 => s c i (q c x)) = 1 ∧
                                  proj (ax c x) (s c 0 (q c x)) = s c 0 (q c x) ∧
                                  proj (ax c x) (s c 1 (q c x)) = 0 ∧
                                  A (s c 0) (q c x) (col c x (b 0)) = β c 0 x • s c 0 (q c x) ∧
                                  A (s c 0) (q c x) (col c x (b 1)) = β c 1 x • s c 0 (q c x) ∧
                                  fderiv ℝ (β c 1) x (b 0) - fderiv ℝ (β c 0) x (b 1) =
                                    weight x • lineCurvature (ax c x)) ∧
                              let x₀ := fun t : ℝ => (!₂[Real.cos t, Real.sin t] : X);
                              let x₁ := fun t : ℝ => (!₂[-Real.cos t, Real.sin t] : X);
                              let p := fun t : ℝ => q false (x₀ t);
                              let z := fun t : ℝ => inner ℂ (s true 0 (p t)) (s false 0 (p t));
                              (∀ t : ℝ, q true (x₁ t) = p t ∧ ‖z t‖ = 1 ∧
                                (Matrix.of (fun i j : Fin 2 => inner ℂ (s true i (p t)) (s false j (p t)))) =
                                  Matrix.diagonal ![z t, (z t)⁻¹] ∧
                                (-Real.sin t) • β false 0 (x₀ t) + Real.cos t • β false 1 (x₀ t) -
                                  (Real.sin t • β true 0 (x₁ t) + Real.cos t • β true 1 (x₁ t)) =
                                  deriv z t / z t) ∧
                              ContDiff ℝ ∞ z ∧ Function.Periodic z (2 * Real.pi) ∧
                              Integrable lineCurvature area ∧
                              ∃ (phase : ℝ → ℝ) (k : ℤ) (loop : Path (1 : Circle) 1),
                                ContinuousOn phase (Set.Icc (-Real.pi) Real.pi) ∧
                                (∀ t ∈ Set.Icc (-Real.pi) Real.pi, z t = Complex.exp (Complex.I * (phase t : ℂ))) ∧
                                phase Real.pi - phase (-Real.pi) = 2 * Real.pi * (k : ℝ) ∧
                                (∀ t : unitInterval, ((loop t : Circle) : ℂ) =
                                  z (-Real.pi + (2 * Real.pi) * (t : ℝ)) / z (-Real.pi)) ∧
                                circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd k ∧
                                (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p : Axis, lineCurvature p ∂area) = -(k : ℂ) ∧
                                Integrable (fun p : Axis => (lineCurvature p).im) area ∧
                                -(∫ p : Axis, (lineCurvature p).im ∂area) / (2 * Real.pi) = -(k : ℝ) ∧ m = -k)

run_cmd recordBoundary "EXACT_CHARGE_TYPE"

set_option linter.unusedTactic false in
private theorem proveCharge : chargeClaim.{u} := by
  run_tac liftM (recordBoundary "ORIGINAL_PROOF_BEGIN")
  intro E A hA S F E4 K Vec Sect Smooth hC hHerm hDet ν ell hPos hLt θ R rotate
    lift hLiftDet hTransport Γ push E2 Axis tauNative emb radial scale d hSpec E5
    eigFirst eigOther Adapted hAdapted hLiftSmooth proj readProj axisBivector lineCurvature
    hBiv hCurv hContinuous upCurv upWedge upDensity hUpWedge hUpDensity
    normalRead radius normal basePart T z5 z4 power Q base Sector one next L hLDet hLSmooth hLOne hLStep
  run_tac liftM (recordBoundary "NATIVE_INPUTS_OPEN")
  have originalModel :=
    OriginalAngularModelHasTheActualTubeChargeCorrection.the_original_angular_model_has_the_actual_tube_charge_correction.{u} E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec
      L hLDet hLSmooth hLOne hLStep
  run_tac liftM (recordBoundary "B916_EXACT_MODEL_APPLICATION")
  obtain ⟨q,hT,axisProj,tube,axisChart,P,ε,U,s,modelTail1⟩ := originalModel
  run_tac liftM (recordBoundary "NATIVE_MODEL_VALUES_OPEN")
  refine ⟨q,hT,axisProj,tube,axisChart,P,ε,U,s,?_⟩
  run_tac liftM (recordBoundary "NATIVE_MODEL_VALUES")
  obtain ⟨hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,modelTail2⟩ := modelTail1
  refine ⟨hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,?_⟩
  run_tac liftM (recordBoundary "NATIVE_MODEL_LAWS")
  obtain ⟨g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,modelTail3⟩ := modelTail2
  refine ⟨g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,?_⟩
  run_tac liftM (recordBoundary "COARSE_BUNDLE")
  obtain ⟨B,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap,modelTail4⟩ := modelTail3
  refine ⟨B,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap,?_⟩
  run_tac liftM (recordBoundary "COARSE_CONNECTION")
  obtain ⟨W,B₀,a₀,hWOpen,hWAxis,hB₀Smooth,hB₀Read,hB₀Leibniz,hB₀Metric,
    hBetaSmooth,hBetaLie,hBetaOverlap,hBetaAxis,hLocalAxis,modelTail5⟩ := modelTail4
  refine ⟨W,B₀,a₀,hWOpen,hWAxis,hB₀Smooth,hB₀Read,hB₀Leibniz,hB₀Metric,
    hBetaSmooth,hBetaLie,hBetaOverlap,hBetaAxis,hLocalAxis,?_⟩
  run_tac liftM (recordBoundary "REFERENCE_CONNECTION")
  obtain ⟨axisLabels,ε₀,χ,η,D₀,hI,hε₀,hε₀₁,hεLe,hCoverSmall,hχ,hχBound,hχOne,hχSupport,hη,hηZero,
    hPreferred,hFar,hMSmooth,hMLie,hMOverlap,modelTail6⟩ := modelTail5
  refine ⟨axisLabels,ε₀,χ,η,D₀,hI,hε₀,hε₀₁,hεLe,hCoverSmall,hχ,hχBound,hχOne,hχSupport,hη,hηZero,
    hPreferred,hFar,hMSmooth,hMLie,hMOverlap,?_⟩
  run_tac liftM (recordBoundary "ANGULAR_MODEL")
  obtain ⟨Tg,fB,fM,hZeroT,hZeroDensity,hFSmoothB,hFSmoothM,hSignedSmooth,hBound,hTransition,hDivergence,hStereo,hPhysical,modelTail7⟩ := modelTail6
  refine ⟨Tg,fB,fM,hZeroT,hZeroDensity,hFSmoothB,hFSmoothM,hSignedSmooth,hBound,hTransition,hDivergence,hStereo,hPhysical,?_⟩
  run_tac liftM (recordBoundary "TRANSGRESSION_DENSITIES")
  obtain ⟨hA₀,hC₀,referenceWedge,fRef,aCut,cCut,cut,hReferenceWedge,hReferenceVolume,
    hReferenceSmooth,hReferenceInt,hMMeasurable,haCut,hCutOrder,hCutε,hCutSmooth,hCutOne,hCutZero,
    hCutInner,hOffTube,hTransfer⟩ := modelTail7
  refine ⟨hA₀,hC₀,referenceWedge,fRef,aCut,cCut,cut,hReferenceWedge,hReferenceVolume,
    hReferenceSmooth,hReferenceInt,hMMeasurable,haCut,hCutOrder,hCutε,hCutSmooth,hCutOne,hCutZero,
    hCutInner,hOffTube,?_⟩
  run_tac liftM (recordBoundary "SAME_B916_NATIVE_MODEL_AND_CUTOFF")

  let _ : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  let area := Measure.map (axisChart false) ((volume : Measure E2).withDensity
    (fun y : E2 => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb y))^2)))
  let normalize : ℂ := 1 / (8 * (Real.pi : ℂ)^2)
  let angularWeight : ℝ := (ell : ℝ) / (ν : ℝ)

  obtain ⟨_,_,_,ax,hAx,hAxMeas,_⟩ :=
    S4ActualFixedAxisTubeRoundMeasure.actual_fixed_tube_transports_round_volume_with_exact_normal_weight
      tube hTubeVals
  have hAxEq : ax = axisChart false := funext fun y =>
    Subtype.ext ((hAx y).trans (hAxisChartVals false y).symm)
  have hAxisMeas : Measurable (axisChart false) := hAxEq ▸ hAxMeas

  obtain ⟨hLineChart,hAxisPackage⟩ :=
    OriginalIntrinsicLineCurvatureGivesTheActualSignedWindingMass.the_original_intrinsic_line_curvature_gives_the_actual_signed_winding_mass.{u}
      E A hA hC ν ell hPos hLt lift hSpec hAdapted hLiftSmooth hTransport axisBivector
      lineCurvature hBiv hCurv hContinuous
  let axisRead : E2 → S := fun y => S4StereographicMetric.sphereMap false (emb y)
  have hReadEq : (fun y : E2 => (axisChart false y : S)) = axisRead :=
    funext (hAxisChartVals false)
  have hRMaps (i : S) : MapsTo R (U i) (U i) := by
    intro p hp
    apply (hU i).2.2.1 p hp (R p)
    apply (hFiber p (R p)).2
    exact ⟨1, by omega, by simp [R, θ]⟩
  let b₂ := fun j : Fin 2 => (EuclideanSpace.single j (1 : ℝ) : E2)
  let lineRead := fun (i : S) (j : Fin 2) (y : E2) =>
    Γ (s i) (axisChart false y : S)
      (mfderiv 𝓘(ℝ,E2) (𝓡 4) (fun t => (axisChart false t : S)) y (b₂ j)) 0 0
  let lineCurl := fun (i : S) (y : E2) =>
    (fderiv ℝ (lineRead i 1) y (b₂ 0) - fderiv ℝ (lineRead i 0) y (b₂ 1)).im
  have hLine (i : S) (_hi : i ∈ RoundS4CyclicGeometry.axis) (y : E2)
      (hy : (axisChart false y : S) ∈ U i) :
      lineCurl i y = (S4StereographicMetric.conformalFactor (emb y))^2 *
        (lineCurvature (axisChart false y)).im := by
    obtain ⟨hOpen,hMaps,hProject,hDiagonal⟩ :=
      OriginalConstantDeckAtlasSuppliesItsAdaptedAxisFrames.the_original_constant_deck_atlas_supplies_its_adapted_axis_frames.{u}
        E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport
        false (axisChart false) (U i) (s i) (hAxisChartVals false)
        (hU i).1 (hRMaps i) (hU i).2.2.2.1 (hU i).2.2.2.2.1 (hU i).2.2.2.2.2
    obtain ⟨_,_,hImaginary⟩ :=
      hLineChart false (axisChart false) (axisRead ⁻¹' U i) (U i) (s i)
        (hAxisChartVals false) hOpen (hU i).1 hMaps
        (hU i).2.2.2.1 (hU i).2.2.2.2.1 hProject hDiagonal
    have hy' : y ∈ axisRead ⁻¹' U i := by
      change axisRead y ∈ U i
      rw [← hReadEq]
      exact hy
    have hRead (j : Fin 2) :
        lineRead i j = fun x : E2 =>
          Γ (s i) (axisRead x) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead x (b₂ j)) 0 0 := by
      exact congrArg (fun chart : E2 → S => fun x =>
        Γ (s i) (chart x) (mfderiv 𝓘(ℝ,E2) (𝓡 4) chart x (b₂ j)) 0 0) hReadEq
    simpa only [lineCurl,hRead 0,hRead 1] using hImaginary y hy'
  obtain ⟨n,JAxis,RAxis,hAxisAdj,hAxisLeft,hAxisRead,hfix,fAxis,hAxisLocal,
      hAxisEquator,hAxisZSmooth,hAxisPeriod,hLineInt,phase,kAxis,loop,hPhaseCont,hPhaseExp,
      hPhaseChange,hLoopRead,hWind,hComplexMass,hImaginaryInt,hRealMass⟩ :=
    hAxisPackage (axisChart false) (hAxisChartVals false) hAxisMeas
  run_tac liftM (recordBoundary "SAME_B919_LOCAL_LINE_AND_B918_ACTUAL_WINDING")

  obtain ⟨hPoint,hMInt,hModelCorrection⟩ :=
    hTransfer (fun p : Axis => (lineCurvature p).im) hImaginaryInt hLine
  have hCover (p : S) (_hp : z5 (p : E5) ≠ 0) : ∃ i, p ∈ U i := ⟨p,(hU p).2.1⟩
  have hUpFrames (i : S) :=
    And.intro (hU i).1 (And.intro (hU i).2.2.2.1 (hU i).2.2.2.2.1)
  obtain ⟨_,hUpInt,hBInt,_,hCoverIntegral⟩ :=
    OriginalNativeKillingReadbackGivesTheCoverChargeIntegral.the_original_native_Killing_readback_gives_the_cover_charge_integral.{u}
      E A hA hC upWedge upDensity hUpWedge hUpDensity ν ell hPos hLt q U s B fB
      hQVals hOpenQ hCover hUpFrames hBSmooth hBInverse hFSmoothB
      (fun p hp => (hZeroDensity p hp).1) (fun c i x hx hi => (hStereo c i x hx hi).1)
  have hDiffInt : Integrable (fun p : S => fB p - fM p) μ := hBInt.sub hMInt
  have hStokes :=
    OriginalSphereRelativeStokesAcrossTheActualThinAxis.the_original_sphere_relative_stokes_holds_across_the_actual_thin_axis
      Tg (fun p => fB p - fM p) hDiffInt hSignedSmooth hBound hTransition hDivergence
  have hDownIntegral : (∫ p, fB p ∂μ) = (∫ p, fM p ∂μ) := by
    rw [integral_sub hBInt hMInt] at hStokes
    exact sub_eq_zero.mp hStokes
  run_tac liftM (recordBoundary "SAME_B911_COVER_AND_B846_TRANSGRESSION")

  obtain ⟨sIn,sOut,hIn,hOut,hGs,hHs,hSU,hFlux,hFluxEq,hOpenO,hEqO,hFMaps,hFSmooth,
      fDegree,hfDegree,hDegreeVals,hFluxDet,hDetInt,hSphereVol,hDetEq,k,hk,_⟩ :=
    OriginalNativeChernNumberIsItsActualIntegralClutchDegree.the_original_native_chern_number_is_its_actual_integral_clutch_degree.{0}
      E₀ B₀ hA₀ hC₀ referenceWedge fRef hReferenceWedge hReferenceVolume hReferenceInt
  let m : ℤ := -kAxis
  have hChernMass : normalize * (∫ p, fRef p ∂μ) = (k : ℂ) := hk.2
  have hComplexM : (Complex.I / (2 * (Real.pi : ℂ))) *
      (∫ p : Axis, lineCurvature p ∂area) = (m : ℂ) := by
    simpa only [m,Int.cast_neg] using hComplexMass
  have hRealM : -(∫ p : Axis, (lineCurvature p).im ∂area) / (2 * Real.pi) = (m : ℝ) := by
    simpa only [m,Int.cast_neg] using hRealMass
  have hCorrection : normalize * ((∫ p, fM p ∂μ) - (∫ p, fRef p ∂μ)) =
      ((2 * angularWeight * (m : ℝ) : ℝ) : ℂ) := by
    rw [← hRealM]
    exact hModelCorrection
  have hModelMass : normalize * (∫ p, fM p ∂μ) =
      (k : ℂ) + ((2 * angularWeight * (m : ℝ) : ℝ) : ℂ) := by
    rw [mul_sub, hChernMass] at hCorrection
    linear_combination hCorrection
  have hFinal : normalize * (∫ p, upDensity p ∂μ) =
      (ν : ℂ) * (k : ℂ) + 2 * (ell : ℂ) * (m : ℂ) := by
    calc
      _ = (ν : ℂ) * (normalize * (∫ p, fB p ∂μ)) := hCoverIntegral
      _ = (ν : ℂ) * (normalize * (∫ p, fM p ∂μ)) := by rw [hDownIntegral]
      _ = (ν : ℂ) * (k : ℂ) + 2 * (ell : ℂ) * (m : ℂ) := by
        rw [hModelMass, mul_add]
        exact congrArg (fun z : ℂ => (ν : ℂ) * (k : ℂ) + z)
          (multiply_angular_weight ν ell m (by omega))
  run_tac liftM (recordBoundary "SAME_SIGNED_CHERN_DEGREE_AND_UPPER_CHARGE")
  refine ⟨hTransfer,hAxisMeas,hUpInt,hBInt,hMInt,hLine,hDownIntegral,hCoverIntegral,
    k,m,hChernMass,hComplexM,hRealM,hCorrection,hFinal,?_,?_⟩
  · exact ⟨sIn,sOut,hIn,hOut,hGs,hHs,hSU,hFlux,hFluxEq,hOpenO,hEqO,hFMaps,hFSmooth,
      fDegree,hfDegree,hDegreeVals,hFluxDet,hDetInt,hSphereVol,hDetEq,hk.1,hk.2⟩
  · exact ⟨n,JAxis,RAxis,hAxisAdj,hAxisLeft,hAxisRead,hfix,fAxis,hAxisLocal,
      hAxisEquator,hAxisZSmooth,hAxisPeriod,hLineInt,phase,kAxis,loop,hPhaseCont,hPhaseExp,
      hPhaseChange,hLoopRead,hWind,hComplexMass,hImaginaryInt,hRealMass,rfl⟩

run_cmd recordBoundary "CHARGE_KERNEL_PROOF"

theorem the_original_sphere_charge_is_its_chern_degree_and_signed_axis_winding : chargeClaim.{u} := proveCharge.{u}

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalSphereChargeIsItsChernDegreeAndSignedAxisWinding
