import KnotHolonomy.ProofExecution20261113.OriginalRadialOverlapAcrossPhysicalChartsHasItsAxisPhase
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames
import KnotHolonomy.ProofExecution20261113.OriginalRadialOverlapPhaseSuppliesItsCoarseAxisGerm

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialFramesSupplyTheExactCoarsePhaseWitness

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B888:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f04dfaba3c9c_B888_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B888" then
    IO.FS.withFile "B888_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

theorem the_original_radial_frames_supply_the_exact_coarse_phase_witness :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (_hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (_hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Frame := Fin 2 → (p : S) → E.Fiber p;
let Smooth := fun (O : Set S) (s : Frame) =>
  ∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) O;
let Unitary := fun (O : Set S) (s : Frame) =>
  ∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z;
let Γ := fun (s : Frame) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let readFrame := fun (t s : Frame) (p : S) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (t i p) (s j p));
let E4 := S4StereographicMetric.E4;
let push := fun (N : E4 → S) (x v : E4) =>
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
let E2 := EuclideanSpace ℝ (Fin 2);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let scale := fun (s : ℝ) (x : E4) => (!₂[x 0,x 1,s * x 2,s * x 3] : E4);
let radial := fun x : E4 => (!₂[0,0,x 2,x 3] : E4);
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let power := fun (ν : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν;
let Q := fun (ν : ℕ) (x : E4) => (!₂[x 0,x 1,(power ν (z4 x)).re,(power ν (z4 x)).im] : E4);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let τ : K := Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  let θ := 2 * Real.pi / (ν : ℝ);
  let rotate := RoundS4CyclicGeometry.normalRotate θ;
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  ∀ (q : ContinuousMap S S) (T : Set S) (hT : IsOpen T),
    let Tube : TopologicalSpace.Opens S := ⟨T,hT⟩;
    ∀ (axisProj : Tube → S), IsOpenMap q →
    ∀ (U₀ U₁ : Set S) (s t : Frame),
      IsOpen U₀ → IsOpen U₁ → Smooth U₀ s → Smooth U₁ t → Unitary U₀ s → Unitary U₁ t →
      let h := readFrame s t;
      (∀ p ∈ U₀ ∩ U₁, h (R p) * τ = τ * h p) →
      ∀ (D O₀ O₁ : Set E4) (N₀ N₁ : E4 → S) (P₀ : S → E4),
        IsOpen (N₀ '' D) → ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ P₀ (N₀ '' D) →
        (∀ x ∈ D, P₀ (N₀ x) = x) → (∀ p ∈ N₀ '' D, P₀ p ∈ D ∧ N₀ (P₀ p) = p) →
        (∀ x ∈ D, ∃ hx : N₀ x ∈ T, axisProj ⟨N₀ x,hx⟩ = N₀ (emb (base x))) →
        (∀ x ∈ D, Q ν x ∈ D ∧ q (N₀ x) = N₀ (Q ν x)) →
        ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ N₀ → ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ N₁ →
        IsOpen O₀ → IsOpen O₁ → O₀ ⊆ D → MapsTo N₀ O₀ U₀ → MapsTo N₁ O₁ U₁ →
        (∀ x ∈ O₀, ∀ z ∈ Set.Icc (0 : ℝ) 1, scale z x ∈ O₀) →
        EqOn (R ∘ N₀) (N₀ ∘ rotate) O₀ →
        (∀ x ∈ O₀, Γ s (N₀ x) (push N₀ x (radial x)) = 0) →
        (∀ x ∈ O₁, Γ t (N₁ x) (push N₁ x (radial x)) = 0) →
        ∀ Φ : E4 → E4, ContDiffOn ℝ ∞ Φ O₀ → MapsTo Φ O₀ O₁ → EqOn N₀ (N₁ ∘ Φ) O₀ →
          (∀ x ∈ O₀, fderiv ℝ Φ x (radial x) = radial (Φ x)) →
          ∀ y ∈ q '' (N₀ '' O₀),
            ∃ (W Z : Set S) (hW : W ⊆ T) (φ : Fin 2 → S → ℂ),
              IsOpen W ∧ y ∈ W ∧ W ⊆ q '' (N₀ '' O₀) ∧ IsOpen Z ∧
              (∀ (p : S) (hp : p ∈ W), axisProj ⟨p,hW hp⟩ ∈ Z) ∧
              (∀ a : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (φ a) Z) ∧
              (∀ a p, φ a p = h (N₀ (emb (base (P₀ p)))) a a) ∧
              ∀ x ∈ N₀ '' O₀, q x ∈ W → ∃ hx : x ∈ T,
                h x = Matrix.diagonal (fun a => φ a (axisProj ⟨x,hx⟩)) := by
  intro E A hA hC S F K Vec Frame Smooth Unitary Γ readFrame E4 push
    E2 base emb scale radial z4 power Q ν ell hell horder ζ τ θ rotate R
    q T hT Tube axisProj hq U₀ U₁ s t hU₀ hU₁ hs ht hsUnitary htUnitary h hDeck
    D O₀ O₁ N₀ N₁ P₀ hOpenD hP₀ hLeftInv hRightInv hAxis hQ hN₀ hN₁
    hO₀ hO₁ hO₀D hN₀Maps hN₁Maps hScale hN₀Rotate hRadial₀ hRadial₁ Φ hΦ hΦMaps
    hOverlap hΦRadial y hy
  let b (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
  let A₀ (i : Fin 4) (x : E4) : K := Γ s (N₀ x) (push N₀ x (b i))
  let A₁ (i : Fin 4) (x : E4) : K := Γ t (N₁ x) (push N₁ x (b i))
  let read (P : Fin 4 → E4 → K) (x v : E4) : K := ∑ i : Fin 4, v i • P i x
  let gauge (x : E4) : K := h (N₀ x)
  have hPull :=
    OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames.the_original_native_connection_pulls_back_to_its_physical_tube_frames
      E A hA hC U₀ U₁ s t hU₀ hU₁ hs ht hsUnitary htUnitary N₀ N₁ hN₀ hN₁
      O₀ O₁ hO₀ hO₁ hN₀Maps hN₁Maps
  have hA₁ (i : Fin 4) : ContDiffOn ℝ ∞ (A₁ i) O₁ := (hPull.1 i).2
  have hA₀Radial (x : E4) (hx : x ∈ O₀) : read A₀ x (radial x) = 0 :=
    (hPull.2.1 x (radial x)).1.trans (hRadial₀ x hx)
  have hA₁Radial (x : E4) (hx : x ∈ O₁) : read A₁ x (radial x) = 0 :=
    (hPull.2.1 x (radial x)).2.trans (hRadial₁ x hx)
  have hGauge := hPull.2.2 Φ hΦ hΦMaps hOverlap
  have hGaugeSmooth : ContDiffOn ℝ ∞ gauge O₀ := hGauge.1
  have hGaugeSU (x : E4) (hx : x ∈ O₀) :
      gauge x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := (hGauge.2 x hx).1
  have hGaugeRead (x : E4) (hx : x ∈ O₀) (v : E4) :
      read A₁ (Φ x) (fderiv ℝ Φ x v) = (gauge x).conjTranspose * read A₀ x v * gauge x +
        (gauge x).conjTranspose * fderiv ℝ gauge x v := (hGauge.2 x hx).2 v
  have hGaugeDeck (x : E4) (hx : x ∈ O₀) : gauge (rotate x) * τ = τ * gauge x := by
    have hx₁ : N₀ x ∈ U₁ := by
      have he : N₀ x = N₁ (Φ x) := hOverlap hx
      rw [he]
      exact hN₁Maps (hΦMaps hx)
    have he := hDeck (N₀ x) ⟨hN₀Maps hx,hx₁⟩
    have hRotateValue : R (N₀ x) = N₀ (rotate x) := hN₀Rotate hx
    rw [hRotateValue] at he
    exact he
  have hPhase :=
    OriginalRadialOverlapAcrossPhysicalChartsHasItsAxisPhase.the_original_radial_overlap_across_physical_charts_has_its_axis_phase
      ν ell hell horder O₀ O₁ hO₀ hO₁ hScale Φ hΦ hΦMaps hΦRadial
      A₀ A₁ gauge hA₁ hA₀Radial hA₁Radial hGaugeSmooth hGaugeSU hGaugeRead hGaugeDeck
  let phase (a : Fin 2) (z : E2) : ℂ := gauge (emb z) a a
  have hPhaseSmooth (a : Fin 2) : ContDiffOn ℝ ∞ (phase a) (emb ⁻¹' O₀) := hPhase.2.2.2.1 a
  have hPhaseValue (x : E4) (hx : x ∈ O₀) :
      emb (base x) ∈ O₀ ∧ h (N₀ x) = Matrix.diagonal (fun a => phase a (base x)) := by
    have hExact := hPhase.2.2.2.2 x hx
    exact ⟨hExact.1,hExact.2.2.2⟩
  exact OriginalRadialOverlapPhaseSuppliesItsCoarseAxisGerm.the_original_radial_overlap_phase_supplies_its_coarse_axis_germ
    ν q T hT axisProj hq D N₀ P₀ hOpenD hP₀ hLeftInv hRightInv hAxis hQ
    O₀ h phase hO₀ hO₀D hPhaseSmooth hPhaseValue y hy

run_cmd recordBoundary "EXACT_PHYSICAL_PULLBACK_DIAGONAL_PHASE_AND_COARSE_GERM"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalRadialFramesSupplyTheExactCoarsePhaseWitness
