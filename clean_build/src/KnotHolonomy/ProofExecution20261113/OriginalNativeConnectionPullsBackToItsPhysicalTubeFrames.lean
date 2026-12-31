import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition
import KnotHolonomy.ProofExecution20261113.OriginalNativeTubeTransitionsPreserveNormalRays

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B871:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_898b3469e5fb_B871_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B871" then
    IO.FS.withFile "B871_RESIDENT_BOUNDARIES.log" .append fun out => do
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
private abbrev Frame (E : ASDSectors.NativeSU2Bundle.{u} S) := Fin 2 → (p : S) → E.Fiber p
private abbrev Connection (E : ASDSectors.NativeSU2Bundle.{u} S) :=
  CovariantDerivative (𝓡 4) F E.Fiber

private def frameSmooth (E : ASDSectors.NativeSU2Bundle.{u} S) (O : Set S) (s : Frame E) : Prop :=
  ∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) O

private def frameUnitary (E : ASDSectors.NativeSU2Bundle.{u} S) (O : Set S) (s : Frame E) : Prop :=
  ∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z

private def gamma {E : ASDSectors.NativeSU2Bundle.{u} S} (A : Connection E)
    (s : Frame E) (p : S) (v : Vec p) : K :=
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v))

private def readFrame {E : ASDSectors.NativeSU2Bundle.{u} S} (t s : Frame E) (p : S) : K :=
  Matrix.of (fun i j : Fin 2 => inner ℂ (t i p) (s j p))

private def frameDerivative (q : S → K) (p : S) (v : Vec p) : K :=
  Matrix.of (fun i j : Fin 2 => mvfderiv (𝓡 4) (fun x : S => q x i j) p v)

private def basis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def push (N : E4 → S) (x v : E4) : Vec (N x) :=
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)

private def lift (N : E4 → S) (v x : E4) : TangentBundle (𝓡 4) S :=
  ⟨N x, push N x v⟩

private def pull {E : ASDSectors.NativeSU2Bundle.{u} S} (A : Connection E)
    (s : Frame E) (N : E4 → S) (i : Fin 4) (x : E4) : K :=
  gamma A s (N x) (push N x (basis i))

private def read (P : Fin 4 → E4 → K) (x v : E4) : K :=
  ∑ i : Fin 4, v i • P i x

private theorem basis_expansion (v : E4) : (∑ i : Fin 4, v i • basis i) = v := by
  simpa only [basis, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem lift_smooth (N : E4 → S) (hN : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N) (v : E4) :
    ContMDiff 𝓘(ℝ, E4) (𝓡 4).tangent ∞ (lift N v) := by
  let a : E4 → TangentBundle 𝓘(ℝ, E4) E4 :=
    fun x => ⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v⟩
  have ha : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4)).tangent ∞ a :=
    contMDiff_vectorSpace_iff_contDiff.mpr (show ContDiff ℝ ∞ (fun _ : E4 => v) from contDiff_const)
  have hT : ContMDiff (𝓘(ℝ, E4)).tangent (𝓡 4).tangent ∞
      (tangentMap 𝓘(ℝ, E4) (𝓡 4) N) := hN.contMDiff_tangentMap (by simp)
  exact hT.comp ha

private theorem pull_smooth {E : ASDSectors.NativeSU2Bundle.{u} S} (A : Connection E)
    (s : Frame E) (N : E4 → S) (hN : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N)
    (O : Set E4) (U : Set S) (hMap : MapsTo N O U)
    (hΓ : ∀ i j : Fin 2, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle (𝓡 4) S => gamma A s p.proj p.snd i j)
      ((fun p : TangentBundle (𝓡 4) S => p.proj) ⁻¹' U))
    (k : Fin 4) : ContDiffOn ℝ ∞ (pull A s N k) O := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have hCompose : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, ℂ) ∞
      (fun x => pull A s N k x i j) O :=
    (hΓ i j).comp (lift_smooth N hN (basis k)).contMDiffOn (fun _ hx => hMap hx)
  exact hCompose.contDiffOn

private theorem read_pull {E : ASDSectors.NativeSU2Bundle.{u} S} (A : Connection E)
    (s : Frame E) (N : E4 → S) (x v : E4) :
    read (pull A s N) x v = gamma A s (N x) (push N x v) := by
  apply Matrix.ext
  intro i j
  let L : E4 →L[ℝ] ℂ :=
    (((innerSL ℂ (s i (N x))).restrictScalars ℝ).comp (A (s j) (N x))).comp
      ((mfderiv 𝓘(ℝ, E4) (𝓡 4) N x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
  have hL : (∑ k : Fin 4, v k • L (basis k)) = L v := calc
    _ = L (∑ k : Fin 4, v k • basis k) := by rw [map_sum]; simp only [map_smul]
    _ = _ := by rw [basis_expansion]
  simp only [read, Matrix.sum_apply, Matrix.smul_apply]
  exact hL

run_cmd recordBoundary "ACTUAL_BASIS_TANGENT_LIFT_AND_NATIVE_CONNECTION_READOUT"

open Filter
open scoped _root_.Topology

private def matrixEntry (i j : Fin 2) : K →L[ℝ] ℂ :=
  let row : K →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.proj i
  let col : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  col.comp row

private theorem lift_transition (N₀ N₁ : E4 → S) (Φ : E4 → E4)
    (x v : E4) (hEq : N₀ =ᶠ[𝓝 x] N₁ ∘ Φ)
    (hN₁ : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) N₁ (Φ x))
    (hΦ : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) Φ x) :
    lift N₀ v x = lift N₁ (fderiv ℝ Φ x v) (Φ x) := by
  let w : TangentSpace 𝓘(ℝ, E4) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have hBase : N₀ x = N₁ (Φ x) := hEq.eq_of_nhds
  have hSame := hEq.mfderiv_eq (I := 𝓘(ℝ, E4)) (I' := 𝓡 4)
  have hPhiValue :
      mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) Φ x w =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ x)).symm (fderiv ℝ Φ x v) := by
    rw [mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      w, ContinuousLinearEquiv.apply_symm_apply]
  have hSameVector : (push N₀ x v : E4) = (mfderiv 𝓘(ℝ, E4) (𝓡 4) (N₁ ∘ Φ) x w : E4) :=
    DFunLike.congr_fun hSame w
  have hCompVector : (mfderiv 𝓘(ℝ, E4) (𝓡 4) (N₁ ∘ Φ) x w : E4) =
      (mfderiv 𝓘(ℝ, E4) (𝓡 4) N₁ (Φ x) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) Φ x w) : E4) :=
    mfderiv_comp_apply x hN₁ hΦ w
  have hFinalVector :
      (mfderiv 𝓘(ℝ, E4) (𝓡 4) N₁ (Φ x) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) Φ x w) : E4) =
      (push N₁ (Φ x) (fderiv ℝ Φ x v) : E4) :=
    congrArg (fun a : TangentSpace 𝓘(ℝ, E4) (Φ x) =>
      (mfderiv 𝓘(ℝ, E4) (𝓡 4) N₁ (Φ x) a : E4)) hPhiValue
  have hVector := hSameVector.trans (hCompVector.trans hFinalVector)
  exact Bundle.TotalSpace.ext hBase (heq_of_eq hVector)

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

private theorem reverse_frame_law (g s t d : K) (hInv : g.conjTranspose * g = 1)
    (hOld : s = g * t * g.conjTranspose - d * g.conjTranspose) :
    t = g.conjTranspose * s * g + g.conjTranspose * d := by
  have hFirst : g.conjTranspose * (g * t * g.conjTranspose) * g = t := calc
    _ = (g.conjTranspose * g) * t * (g.conjTranspose * g) := by simp only [mul_assoc]
    _ = _ := by rw [hInv, one_mul, mul_one]
  have hSecond : g.conjTranspose * (d * g.conjTranspose) * g = g.conjTranspose * d := calc
    _ = (g.conjTranspose * d) * (g.conjTranspose * g) := by simp only [mul_assoc]
    _ = _ := by rw [hInv, mul_one]
  rw [hOld, mul_sub, sub_mul, hFirst, hSecond, sub_add_cancel]

run_cmd recordBoundary "SAME_CHART_GERM_TANGENT_CHAIN_AND_POSITIVE_GAUGE_SIGN"

private theorem charts_pullback (E : ASDSectors.NativeSU2Bundle.{u} S) (A : Connection E)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S → ℂ) (s : (q : S) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun q => Bundle.TotalSpace.mk' F q (s q)) →
      ∀ (q : S) (v : Vec q),
        A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
    (U₀ U₁ : Set S) (s t : Frame E) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hs : frameSmooth E U₀ s) (ht : frameSmooth E U₁ t)
    (hus : frameUnitary E U₀ s) (hut : frameUnitary E U₁ t)
    (N₀ N₁ : E4 → S) (hN₀ : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N₀)
    (hN₁ : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N₁)
    (O₀ O₁ : Set E4) (hO₀ : IsOpen O₀)
    (hMap₀ : MapsTo N₀ O₀ U₀) (hMap₁ : MapsTo N₁ O₁ U₁) :
    let A₀ := pull A s N₀
    let A₁ := pull A t N₁
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A₀ i) O₀ ∧ ContDiffOn ℝ ∞ (A₁ i) O₁) ∧
    (∀ x v : E4, read A₀ x v = gamma A s (N₀ x) (push N₀ x v) ∧
      read A₁ x v = gamma A t (N₁ x) (push N₁ x v)) ∧
    ∀ Φ : E4 → E4, ContDiffOn ℝ ∞ Φ O₀ → MapsTo Φ O₀ O₁ →
      EqOn N₀ (N₁ ∘ Φ) O₀ →
      let h := fun x : E4 => readFrame s t (N₀ x)
      ContDiffOn ℝ ∞ h O₀ ∧
      ∀ x ∈ O₀, h x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∀ v : E4, read A₁ (Φ x) (fderiv ℝ Φ x v) =
          (h x).conjTranspose * read A₀ x v * h x +
            (h x).conjTranspose * fderiv ℝ h x v := by
  intro A₀ A₁
  have hParent :=
    OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
      E A hA hC
  have hΓs := hParent.1 U₀ s hU₀ hs
  have hΓt := hParent.1 U₁ t hU₁ ht
  refine ⟨fun i => ⟨pull_smooth A s N₀ hN₀ O₀ U₀ hMap₀ hΓs i,
    pull_smooth A t N₁ hN₁ O₁ U₁ hMap₁ hΓt i⟩,
    fun x v => ⟨read_pull A s N₀ x v, read_pull A t N₁ x v⟩, ?_⟩
  intro Φ hΦ hΦMap hEq h
  let q : S → K := readFrame s t
  have hTrans := hParent.2.1 U₁ U₀ t s hU₁ hU₀ ht hs hut hus
  have hBoth : MapsTo N₀ O₀ (U₁ ∩ U₀) := by
    intro x hx
    refine ⟨?_, hMap₀ hx⟩
    have hp : N₀ x = N₁ (Φ x) := hEq hx
    rw [hp]
    exact hMap₁ (hΦMap hx)
  have hQ (i j : Fin 2) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => q p i j) (U₁ ∩ U₀) := hTrans.1 i j
  have hh : ContDiffOn ℝ ∞ h O₀ := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    have hd := (hQ i j).comp hN₀.contMDiffOn hBoth
    exact hd.contDiffOn
  refine ⟨hh, ?_⟩
  intro x hx
  have hAt : N₀ x ∈ U₁ ∩ U₀ := hBoth hx
  obtain ⟨hSU, hInv, _, hMul, hNative⟩ := hTrans.2.2 (N₀ x) hAt
  refine ⟨hSU, ?_⟩
  intro v
  have hNear : N₀ =ᶠ[𝓝 x] N₁ ∘ Φ :=
    Filter.mem_of_superset (hO₀.mem_nhds hx) (fun _ hy => hEq hy)
  have hΦAt : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) Φ x :=
    (hΦ.contDiffAt (hO₀.mem_nhds hx)).contMDiffAt.mdifferentiableAt (by simp)
  have hN₁At : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) N₁ (Φ x) :=
    hN₁.contMDiffAt.mdifferentiableAt (by simp)
  have hLift := lift_transition N₀ N₁ Φ x v hNear hN₁At hΦAt
  have hN₀At : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) N₀ x :=
    hN₀.contMDiffAt.mdifferentiableAt (by simp)
  have hQAt (i j : Fin 2) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun p : S => q p i j) (N₀ x) :=
    ((hQ i j).contMDiffAt ((hU₁.inter hU₀).mem_nhds hAt)).mdifferentiableAt (by simp)
  have hhAt : DifferentiableAt ℝ (q ∘ N₀) x :=
    (hh.contDiffAt (hO₀.mem_nhds hx)).differentiableAt (by simp)
  have hD : frameDerivative q (N₀ x) (push N₀ x v) = fderiv ℝ h x v :=
    frameDerivative_pull q N₀ x v hN₀At hQAt hhAt
  have hMul' : (q (N₀ x)).conjTranspose * q (N₀ x) = 1 :=
    (congrArg (fun M : K => M * q (N₀ x)) hInv.symm).trans hMul
  have hOld : gamma A s (N₀ x) (push N₀ x v) =
      q (N₀ x) * gamma A t (N₀ x) (push N₀ x v) * (q (N₀ x)).conjTranspose -
        frameDerivative q (N₀ x) (push N₀ x v) * (q (N₀ x)).conjTranspose := by
    have hv := hNative (push N₀ x v)
    rw [hInv] at hv
    exact hv
  have hPos := reverse_frame_law (q (N₀ x)) _ _ _ hMul' hOld
  calc
    _ = gamma A t (N₁ (Φ x)) (push N₁ (Φ x) (fderiv ℝ Φ x v)) :=
      read_pull A t N₁ (Φ x) (fderiv ℝ Φ x v)
    _ = gamma A t (N₀ x) (push N₀ x v) :=
      (congrArg (fun p : TangentBundle (𝓡 4) S => gamma A t p.proj p.snd) hLift).symm
    _ = _ := by rw [read_pull A s N₀]; exact hD ▸ hPos

run_cmd recordBoundary "ACTUAL_B804_REVERSED_FRAME_LAW_ON_BOTH_PHYSICAL_TUBES"


theorem the_original_native_connection_pulls_back_to_its_physical_tube_frames :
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
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let push := fun (N : E4 → S) (x v : E4) =>
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
let pull := fun (s : Frame) (N : E4 → S) (i : Fin 4) (x : E4) => Γ s (N x) (push N x (b i));
let read := fun (P : Fin 4 → E4 → K) (x v : E4) => ∑ i : Fin 4, v i • P i x;
∀ (U₀ U₁ : Set S) (s t : Frame),
  IsOpen U₀ → IsOpen U₁ → Smooth U₀ s → Smooth U₁ t → Unitary U₀ s → Unitary U₁ t →
  ∀ (N₀ N₁ : E4 → S),
    ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N₀ → ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N₁ →
    ∀ (O₀ O₁ : Set E4), IsOpen O₀ → IsOpen O₁ →
    MapsTo N₀ O₀ U₀ → MapsTo N₁ O₁ U₁ →
    let A₀ := pull s N₀;
    let A₁ := pull t N₁;
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A₀ i) O₀ ∧ ContDiffOn ℝ ∞ (A₁ i) O₁) ∧
    (∀ (x v : E4), read A₀ x v = Γ s (N₀ x) (push N₀ x v) ∧
      read A₁ x v = Γ t (N₁ x) (push N₁ x v)) ∧
    ∀ Φ : E4 → E4, ContDiffOn ℝ ∞ Φ O₀ → MapsTo Φ O₀ O₁ →
      EqOn N₀ (N₁ ∘ Φ) O₀ →
      let h := fun x : E4 => readFrame s t (N₀ x);
      ContDiffOn ℝ ∞ h O₀ ∧
      ∀ x ∈ O₀, h x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∀ v : E4, read A₁ (Φ x) (fderiv ℝ Φ x v) =
          (h x).conjTranspose * read A₀ x v * h x +
            (h x).conjTranspose * fderiv ℝ h x v := by
  intro E A hA hC S₀ F₀ K₀ Vec₀ Frame₀ Smooth₀ Unitary₀ Γ₀ readFrame₀ E4₀ b₀ push₀ pull₀ read₀
    U₀ U₁ s t hU₀ hU₁ hs ht hus hut N₀ N₁ hN₀ hN₁ O₀ O₁ hO₀ _hO₁ hMap₀ hMap₁
  dsimp only [S₀, F₀, K₀, Vec₀, Frame₀, Smooth₀, Unitary₀, Γ₀, readFrame₀, E4₀, b₀, push₀, pull₀, read₀]
    at hs ht hus hut ⊢
  exact charts_pullback E A hA hC U₀ U₁ s t hU₀ hU₁ hs ht hus hut N₀ N₁ hN₀ hN₁ O₀ O₁ hO₀ hMap₀ hMap₁

run_cmd recordBoundary "EXACT_ORIGINAL_PHYSICAL_TUBE_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames
