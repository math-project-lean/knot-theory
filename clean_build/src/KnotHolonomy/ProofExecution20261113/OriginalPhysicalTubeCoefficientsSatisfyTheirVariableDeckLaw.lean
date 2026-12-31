import KnotHolonomy.ProofExecution20261113.OriginalNativeTubeTransitionsPreserveNormalRays
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames
import KnotHolonomy.ProofExecution20261113.OriginalUnitaryDeterminantConnectionHasItsTraceFreeFrameCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalNativeDeckTransportIntertwinesItsFrameConnection

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalTubeCoefficientsSatisfyTheirVariableDeckLaw

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B874:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_68b1aabf5edd_B874_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B874" then
    IO.FS.withFile "B874_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev S := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev F := ASDSectors.SU2Model
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Vec (p : S) := TangentSpace (𝓡 4) p
private abbrev Section (E : ASDSectors.NativeSU2Bundle.{u} S) := (p : S) → E.Fiber p
private abbrev Frame (E : ASDSectors.NativeSU2Bundle.{u} S) := Fin 2 → Section E
private abbrev Connection (E : ASDSectors.NativeSU2Bundle.{u} S) :=
  CovariantDerivative (𝓡 4) F E.Fiber

private def sectionSmooth {E : ASDSectors.NativeSU2Bundle.{u} S} (s : Section E) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s p))

private def frameSmooth {E : ASDSectors.NativeSU2Bundle.{u} S} (U : Set S) (s : Frame E) : Prop :=
  ∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) U

private def frameUnitary {E : ASDSectors.NativeSU2Bundle.{u} S} (U : Set S) (s : Frame E) : Prop :=
  ∀ p ∈ U, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z

private def gamma {E : ASDSectors.NativeSU2Bundle.{u} S} (A : Connection E)
    (s : Frame E) (p : S) (v : Vec p) : K :=
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v))

private def push (N : E4 → S) (x v : E4) : Vec (N x) :=
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)

private def basis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def coeff {E : ASDSectors.NativeSU2Bundle.{u} S} (A : Connection E)
    (s : Frame E) (N : E4 → S) (i : Fin 4) (x : E4) : K :=
  gamma A s (N x) (push N x (basis i))

private def read (a : Fin 4 → E4 → K) (x v : E4) : K :=
  ∑ i : Fin 4, v i • a i x

private abbrev rotate (θ : ℝ) := RoundS4CyclicGeometry.normalRotate θ

private abbrev sphere (θ : ℝ) := RoundS4CyclicGeometry.sphereRotate θ

private abbrev Lift (E : ASDSectors.NativeSU2Bundle.{u} S) (θ : ℝ) :=
  (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (sphere θ p)

private def deckMatrix {E : ASDSectors.NativeSU2Bundle.{u} S} (θ : ℝ) (L : Lift E θ)
    (s : Frame E) (p : S) : K :=
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i (sphere θ p)) (L p (s j p)))

private def frameDerivative (D : S → K) (p : S) (v : Vec p) : K :=
  Matrix.of (fun i j : Fin 2 => mvfderiv (𝓡 4) (fun q : S => D q i j) p v)

private def rotateCLM (θ : ℝ) : E4 →L[ℝ] E4 :=
  (show E4 →ₗ[ℝ] E4 from
    { toFun := rotate θ
      map_add' := by
        intro x y
        ext i
        fin_cases i <;>
          simp [rotate, RoundS4CyclicGeometry.normalRotate, PiLp.add_apply] <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;>
          simp [rotate, RoundS4CyclicGeometry.normalRotate, PiLp.smul_apply] <;> ring
    }).toContinuousLinearMap

private theorem fderiv_rotate (θ : ℝ) (x : E4) : fderiv ℝ (rotate θ) x = rotateCLM θ :=
  (rotateCLM θ).fderiv

private theorem rotating_push (θ : ℝ) (N : E4 → S)
    (hN : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N)
    (x v : E4) (hEq : sphere θ ∘ N =ᶠ[𝓝 x] N ∘ rotate θ) :
    (⟨sphere θ (N x), mfderiv (𝓡 4) (𝓡 4) (sphere θ) (N x) (push N x v)⟩ :
      TangentBundle (𝓡 4) S) =
    ⟨N (rotate θ x), push N (rotate θ x) (rotate θ v)⟩ := by
  let w : TangentSpace 𝓘(ℝ, E4) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have hBase : sphere θ (N x) = N (rotate θ x) := hEq.eq_of_nhds
  have hSame := hEq.mfderiv_eq (I := 𝓘(ℝ, E4)) (I' := 𝓡 4)
  have hNAt (y : E4) : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) N y :=
    hN.contMDiffAt.mdifferentiableAt (by simp)
  have hSphereAt : MDifferentiableAt (𝓡 4) (𝓡 4) (sphere θ) (N x) :=
    (RoundS4CyclicGeometry.sphereRotate_smooth θ).contMDiffAt.mdifferentiableAt (by simp)
  have hRotAt : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (rotate θ) x :=
    (rotateCLM θ).differentiableAt.mdifferentiableAt
  have hRotate :
      mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (rotate θ) x w =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (rotate θ x)).symm (rotate θ v) := by
    rw [mfderiv_eq_fderiv, fderiv_rotate]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      w, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hRVector : (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphere θ ∘ N) x w : E4) =
      (mfderiv (𝓡 4) (𝓡 4) (sphere θ) (N x) (push N x v) : E4) :=
    mfderiv_comp_apply x hSphereAt (hNAt x) w
  have hSameVector : (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphere θ ∘ N) x w : E4) =
      (mfderiv 𝓘(ℝ, E4) (𝓡 4) (N ∘ rotate θ) x w : E4) :=
    DFunLike.congr_fun hSame w
  have hNVector : (mfderiv 𝓘(ℝ, E4) (𝓡 4) (N ∘ rotate θ) x w : E4) =
      (mfderiv 𝓘(ℝ, E4) (𝓡 4) N (rotate θ x) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (rotate θ) x w) : E4) :=
    mfderiv_comp_apply x (hNAt (rotate θ x)) hRotAt w
  have hNFinal :
      (mfderiv 𝓘(ℝ, E4) (𝓡 4) N (rotate θ x) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (rotate θ) x w) : E4) =
      (push N (rotate θ x) (rotate θ v) : E4) :=
    congrArg (fun a : TangentSpace 𝓘(ℝ, E4) (rotate θ x) =>
      (mfderiv 𝓘(ℝ, E4) (𝓡 4) N (rotate θ x) a : E4)) hRotate
  exact Bundle.TotalSpace.ext hBase (heq_of_eq (hRVector.symm.trans (hSameVector.trans (hNVector.trans hNFinal))))

run_cmd recordBoundary "ORIGINAL_NORMAL_ROTATION_AND_NATIVE_TANGENT_CHAIN"

private def matrixEntry (i j : Fin 2) : K →L[ℝ] ℂ :=
  let row : K →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.proj i
  let col : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  col.comp row

private theorem frameDerivative_pull (q : S → K) (N : E4 → S) (x v : E4)
    (hN : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) N x)
    (hq : ∀ i j : Fin 2, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun p : S => q p i j) (N x))
    (hf : DifferentiableAt ℝ (q ∘ N) x) :
    frameDerivative q (N x) (push N x v) = fderiv ℝ (q ∘ N) x v := by
  apply Matrix.ext
  intro i j
  let w : TangentSpace 𝓘(ℝ, E4) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  let r : E4 → ℂ := fun y => q (N y) i j
  have hEntry : HasFDerivAt r ((matrixEntry i j).comp (fderiv ℝ (q ∘ N) x)) x :=
    (matrixEntry i j).hasFDerivAt.comp x hf.hasFDerivAt
  change mvfderiv (𝓡 4) (fun p : S => q p i j) (N x) (mfderiv 𝓘(ℝ, E4) (𝓡 4) N x w) =
    (fderiv ℝ (q ∘ N) x v) i j
  calc
    _ = mvfderiv 𝓘(ℝ, E4) r x w := (mvfderiv_comp_apply x (hq i j) hN w).symm
    _ = fderiv ℝ r x v := by
      rw [mvfderiv_eq_fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        w, ContinuousLinearEquiv.apply_symm_apply]
    _ = _ := DFunLike.congr_fun hEntry.fderiv v

private theorem physical_coefficients (E : ASDSectors.NativeSU2Bundle.{u} S)
    (A : Connection E) (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S → ℂ) (s : Section E), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f → sectionSmooth s →
      ∀ (p : S) (v : Vec p),
        A (fun q => f q • s q) p v = f p • A s p v + (mvfderiv (𝓡 4) f p v) • s p)
    (hHerm : ∀ s t : Section E, sectionSmooth s → sectionSmooth t → ∀ (p : S) (v : Vec p),
      mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
        inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v))
    (hDetA : ∀ s t : Section E, sectionSmooth s → sectionSmooth t → ∀ (p : S) (v : Vec p),
      mvfderiv (𝓡 4) (fun q => E.determinant q ![s q, t q]) p v =
        E.determinant p ![A s p v, t p] + E.determinant p ![s p, A t p v])
    (θ : ℝ) (L : Lift E θ)
    (hDetL : ∀ (p : S) (v w : E.Fiber p),
      E.determinant (sphere θ p) ![L p v, L p w] = E.determinant p ![v, w])
    (hTransport : ∀ σ : Section E, sectionSmooth σ → ∃ τ : Section E, sectionSmooth τ ∧
      (∀ p : S, τ (sphere θ p) = L p (σ p)) ∧
      ∀ (p : S) (v : Vec p),
        A τ (sphere θ p) (mfderiv (𝓡 4) (𝓡 4) (sphere θ) p v) = L p (A σ p v))
    (U : Set S) (s : Frame E) (hU : IsOpen U) (hs : frameSmooth U s) (hFrame : frameUnitary U s)
    (N : E4 → S) (O : Set E4) (hN : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N)
    (hO : IsOpen O) (hMap : MapsTo N O U) (hRot : MapsTo (rotate θ) O O)
    (hEq : EqOn (sphere θ ∘ N) (N ∘ rotate θ) O) :
    let a := coeff A s N
    let δ := deckMatrix θ L s ∘ N
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (a i) O) ∧
    (∀ x ∈ O, ∀ i : Fin 4, (a i x).conjTranspose = -(a i x) ∧ Matrix.trace (a i x) = 0) ∧
    ContDiffOn ℝ ∞ δ O ∧ (∀ x ∈ O, δ x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ (x v : E4), read a x v = gamma A s (N x) (push N x v)) ∧
    ∀ x ∈ O, ∀ v : E4,
      read a (rotate θ x) (rotate θ v) * δ x + fderiv ℝ δ x v = δ x * read a x v := by
  intro a δ
  have hCharts :=
    OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames.the_original_native_connection_pulls_back_to_its_physical_tube_frames
      E A hA hC U U s s hU hU hs hs hFrame hFrame N N hN hN O O hO hO hMap hMap
  have hAOn (i : Fin 4) : ContDiffOn ℝ ∞ (a i) O := (hCharts.1 i).1
  have hRead (x v : E4) : read a x v = gamma A s (N x) (push N x v) := (hCharts.2.1 x v).1
  have hLie :=
    OriginalUnitaryDeterminantConnectionHasItsTraceFreeFrameCoefficients.the_original_unitary_determinant_connection_has_its_trace_free_frame_coefficients
      E A hHerm hDetA U s hU hs hFrame
  have hSkew (x : E4) (hx : x ∈ O) (i : Fin 4) :
      (a i x).conjTranspose = -(a i x) ∧ Matrix.trace (a i x) = 0 :=
    hLie.2 N x (hMap hx) (basis i)
  have hNative :=
    OriginalNativeDeckTransportIntertwinesItsFrameConnection.the_original_native_deck_transport_intertwines_its_frame_connection
      E A hA hC θ L hDetL hTransport U s hU hs hFrame
  let D : S → K := deckMatrix θ L s
  let V : Set S := U ∩ (sphere θ) ⁻¹' U
  have hV : IsOpen V :=
    hU.inter (hU.preimage (RoundS4CyclicGeometry.sphereRotate_smooth θ).continuous)
  have hVMap : MapsTo N O V := by
    intro x hx
    refine ⟨hMap hx, ?_⟩
    change sphere θ (N x) ∈ U
    have hp : sphere θ (N x) = N (rotate θ x) := hEq hx
    rw [hp]
    exact hMap (hRot hx)
  have hEntry (i j : Fin 2) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => D p i j) V := hNative.1 i j
  have hδ : ContDiffOn ℝ ∞ δ O := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    have h := (hEntry i j).comp hN.contMDiffOn hVMap
    exact h.contDiffOn
  refine ⟨hAOn, hSkew, hδ, (fun x hx => (hNative.2 (N x) (hVMap hx)).1), hRead, ?_⟩
  intro x hx v
  have hGerm : sphere θ ∘ N =ᶠ[𝓝 x] N ∘ rotate θ :=
    Filter.mem_of_superset (hO.mem_nhds hx) (fun _ hy => hEq hy)
  have hTangent := rotating_push θ N hN x v hGerm
  have hNativeTarget :
      gamma A s (sphere θ (N x)) (mfderiv (𝓡 4) (𝓡 4) (sphere θ) (N x) (push N x v)) =
        gamma A s (N (rotate θ x)) (push N (rotate θ x) (rotate θ v)) :=
    congrArg (fun t : TangentBundle (𝓡 4) S => gamma A s t.proj t.snd) hTangent
  have hDAt (i j : Fin 2) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun p => D p i j) (N x) :=
    ((hEntry i j).contMDiffAt (hV.mem_nhds (hVMap hx))).mdifferentiableAt (by simp)
  have hδAt : DifferentiableAt ℝ (D ∘ N) x :=
    (hδ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hδDerivative : frameDerivative D (N x) (push N x v) = fderiv ℝ δ x v :=
    frameDerivative_pull D N x v (hN.contMDiffAt.mdifferentiableAt (by simp)) hDAt hδAt
  have hn := (hNative.2 (N x) (hVMap hx)).2 (push N x v)
  change gamma A s (sphere θ (N x)) (mfderiv (𝓡 4) (𝓡 4) (sphere θ) (N x) (push N x v)) * δ x +
    frameDerivative D (N x) (push N x v) = δ x * gamma A s (N x) (push N x v) at hn
  rw [hNativeTarget, hδDerivative] at hn
  rw [hRead (rotate θ x) (rotate θ v), hRead x v]
  exact hn

run_cmd recordBoundary "B871_READOUT_B872_SKEW_AND_B873_DECK_LAW_ON_SAME_TUBE"


theorem the_original_physical_tube_coefficients_satisfy_their_variable_deck_law :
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
∀ (θ : ℝ),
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
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (a i) O) ∧
    (∀ x ∈ O, ∀ i : Fin 4, (a i x).conjTranspose = -(a i x) ∧ Matrix.trace (a i x) = 0) ∧
    ContDiffOn ℝ ∞ δ O ∧ (∀ x ∈ O, δ x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ (x v : E4), read a x v = Γ s (N x) (push N x v)) ∧
    ∀ x ∈ O, ∀ v : E4,
      read a (rotate x) (rotate v) * δ x + fderiv ℝ δ x v = δ x * read a x v := by
  intro E A hA S₀ F₀ E4₀ K₀ Vec₀ Sect₀ Smooth₀ hC hHerm hDetA θ R rotate₀ lift hDetL hTransport
    Γ₀ b₀ push₀ read₀ U s hU hs hFrame N O hN hO hMap hRotate hEq
  dsimp only [S₀, F₀, E4₀, K₀, Vec₀, Sect₀, Smooth₀, R, rotate₀, Γ₀, b₀, push₀, read₀]
    at hC hHerm hDetA hDetL hTransport hs hFrame hRotate hEq ⊢
  exact physical_coefficients E A hA hC hHerm hDetA θ lift hDetL hTransport U s hU hs hFrame
    N O hN hO hMap hRotate hEq

run_cmd recordBoundary "EXACT_ORIGINAL_VARIABLE_DECK_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalTubeCoefficientsSatisfyTheirVariableDeckLaw
