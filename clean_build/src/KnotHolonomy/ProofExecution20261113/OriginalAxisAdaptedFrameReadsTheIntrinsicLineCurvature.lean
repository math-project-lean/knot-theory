import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity
import KnotHolonomy.ProofExecution20261113.S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature
import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisCurvatureInItsOrientedDisks
import KnotHolonomy.ProofExecution20261113.S4SameOutwardCurvatureDensityHasItsActualLocalChernSimonsPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Module
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisAdaptedFrameReadsTheIntrinsicLineCurvature

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B917:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bdd40bcfc157_B917_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B917" then
    IO.FS.withFile "B917_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S4 := S4StereographicMetric.S4
private abbrev X := E4
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev KMat := Mat
private abbrev OneForm := Fin 4 → X → Mat
private abbrev TS := TangentBundle (𝓡 4) S4
private abbrev TE := TangentBundle 𝓘(ℝ,E4) E4
private abbrev b := S4StereographicMetric.basis
private abbrev σ := S4StereographicMetric.sphereMap
private abbrev τ := S4StereographicMetric.nativeTangent
private abbrev dir (i : Fin 4) (f : X → Mat) (x : X) : Mat := fderiv ℝ f x (b i)
private abbrev skewDerivative (A : OneForm) (i j : Fin 4) (x : X) : Mat :=
  dir i (A j) x - dir j (A i) x
private abbrev curvature (A : OneForm) (i j : Fin 4) (x : X) : Mat :=
  skewDerivative A i j x + A i x * A j x - A j x * A i x
private abbrev pullId (C : OneForm) (i : Fin 4) (x : X) : Mat :=
  ∑ j : Fin 4, (fderiv ℝ (id : X → X) x (b i)) j • C j (id x)
private abbrev gauge (g h : X → Mat) (C : OneForm) (i : Fin 4) (x : X) : Mat :=
  g x * C i x * h x - dir i g x * h x


private def matrixAssembly : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Mat :=
  (show (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Mat from
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private def matrixEntry (i j : Fin 2) : Mat →L[ℝ] ℂ :=
  (show Mat →ₗ[ℝ] ℂ from
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private theorem smooth_matrix {D : Set E4} {M : E4 → Mat}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) D) : ContDiffOn ℝ ∞ M D := by
  have hEntries : ContDiffOn ℝ ∞ (fun x (i j : Fin 2) => M x i j) D :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => h i j))
  exact matrixAssembly.contDiff.comp_contDiffOn hEntries

private theorem smooth_tangent_read {D : Set E4} (hD : IsOpen D)
    (N : E4 → S4) (hN : ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ N D) (w : E4) :
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 4).tangent ∞
      (fun x => (⟨N x,mfderiv 𝓘(ℝ,E4) (𝓡 4) N x w⟩ : TS)) D := by
  let seed : E4 → TE := fun x => ⟨x,w⟩
  have hSeed : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4).tangent ∞ seed := by
    intro x
    change ContMDiffAt 𝓘(ℝ,E4) (𝓘(ℝ,E4).prod 𝓘(ℝ,E4)) ∞
      (fun y => (⟨y,w⟩ : TE)) x
    refine (Bundle.contMDiffAt_section (IB := 𝓘(ℝ,E4))
      (E := TangentSpace (𝓘(ℝ,E4))) (s := fun _ : E4 => w) x).mpr ?_
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (I := 𝓘(ℝ,E4)) (x := x) (c := w))
  have ht := hN.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hD.uniqueMDiffOn
  have hc := ht.comp hSeed.contMDiffOn (fun x hx => hx)
  refine hc.congr (fun x hx => ?_)
  change (⟨N x,mfderiv 𝓘(ℝ,E4) (𝓡 4) N x w⟩ : TS) =
    ⟨N x,mfderivWithin 𝓘(ℝ,E4) (𝓡 4) N D x w⟩
  rw [mfderivWithin_of_mem_nhds (hD.mem_nhds hx)]

private theorem matrix_derivative_read {N : E4 → S4} {g : S4 → Mat} {x : E4}
    (hN : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) N x)
    (hg : ∀ i j, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun p => g p i j) (N x))
    (hG : DifferentiableAt ℝ (g ∘ N) x) (w : E4) :
    fderiv ℝ (g ∘ N) x w = Matrix.of (fun i j : Fin 2 =>
      (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun p => g p i j) (N x)
        (mfderiv 𝓘(ℝ,E4) (𝓡 4) N x w))) := by
  apply Matrix.ext
  intro i j
  let L := matrixEntry i j
  have hEntry := (L.hasFDerivAt.comp x hG.hasFDerivAt).fderiv
  have h1 : (fderiv ℝ (g ∘ N) x w) i j = fderiv ℝ ((fun p => g p i j) ∘ N) x w :=
    (DFunLike.congr_fun hEntry w).symm
  have h2 := mvfderiv_comp_apply x (hg i j) hN w
  rw [mvfderiv_eq_fderiv] at h2
  exact h1.trans h2


private theorem smoothStereo (c : Bool) (D : Set X) :
    ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ (σ c) D :=
  (S4StereographicMetric.sphereMap_smooth c ∞).contMDiffOn

private theorem smoothColumns {U : Set S4} (hU : IsOpen U)
    {C : (p : S4) → TangentSpace (𝓡 4) p → Mat}
    (hC : ∀ r s : Fin 2, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : TS => C t.proj t.snd r s) ((fun t : TS => t.proj) ⁻¹' U))
    (c : Bool) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => C (σ c x) (τ c x (b i))) (σ c ⁻¹' U) := by
  have hD := hU.preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hLift := smooth_tangent_read hD (σ c) (smoothStereo c _) (b i)
  apply smooth_matrix
  intro r s
  exact ((hC r s).comp hLift (fun _ hx => hx)).contDiffOn

private theorem read_matrix_smooth {U : Set S4} {G : S4 → Mat}
    (hG : ∀ r s : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => G p r s) U) (c : Bool) :
    ContDiffOn ℝ ∞ (G ∘ σ c) (σ c ⁻¹' U) := by
  apply smooth_matrix
  intro r s
  exact ((hG r s).comp (smoothStereo c _) (fun _ hx => hx)).contDiffOn

private theorem read_matrix_dir {U : Set S4} {G : S4 → Mat} (hU : IsOpen U)
    (hG : ∀ r s : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => G p r s) U)
    (c : Bool) (x : X) (hx : x ∈ σ c ⁻¹' U) (i : Fin 4) :
    dir i (G ∘ σ c) x =
      Matrix.of (fun r s : Fin 2 => mvfderiv (𝓡 4) (fun p : S4 => G p r s) (σ c x) (τ c x (b i))) := by
  have hD := hU.preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hS : MDifferentiableAt 𝓘(ℝ,X) (𝓡 4) (σ c) x :=
    (S4StereographicMetric.sphereMap_smooth c ∞).contMDiffAt.mdifferentiableAt (by simp)
  have hEntry (r s : Fin 2) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun p : S4 => G p r s) (σ c x) :=
    ((hG r s).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hRead : DifferentiableAt ℝ (G ∘ σ c) x :=
    ((read_matrix_smooth hG c).contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
  exact matrix_derivative_read hS hEntry hRead (b i)

private theorem pullId_eq (C : OneForm) (i : Fin 4) (x : X) : pullId C i x = C i x := by
  simp [pullId, fderiv_id, b, S4StereographicMetric.basis, PiLp.single_apply]

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def planeIndex (i : Fin 2) : Fin 4 := i.castLE (by decide)

private def planeEmbed : E2 →L[ℝ] E4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0, PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1, 0, 0])

private theorem planeEmbed_apply (x : E2) : planeEmbed x = (!₂[x 0,x 1,0,0] : E4) := by
  ext i
  fin_cases i <;> rfl

private theorem planeEmbed_basis (i : Fin 2) :
    planeEmbed (EuclideanSpace.single i (1 : ℝ) : E2) = b (planeIndex i) := by
  rw [planeEmbed_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp [planeIndex, b, S4StereographicMetric.basis]

private theorem plane_column (c : Bool) (emb : E2 → E4)
    (hEmb : (planeEmbed : E2 → E4) = emb) (x : E2) (i : Fin 2) :
    mfderiv 𝓘(ℝ, E2) (𝓡 4) (fun y : E2 => σ c (emb y)) x
        (EuclideanSpace.single i (1 : ℝ) : E2) =
      τ c (emb x) (b (planeIndex i)) := by
  subst emb
  have hS := (S4StereographicMetric.sphereMap_smooth c 1).mdifferentiableAt (by simp) (x := planeEmbed x)
  have hL : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E4) planeEmbed x :=
    (planeEmbed.hasFDerivAt (x := x)).differentiableAt.mdifferentiableAt
  have h := mfderiv_comp_apply x hS hL (EuclideanSpace.single i (1 : ℝ) : E2)
  rw [mfderiv_eq_fderiv, planeEmbed.hasFDerivAt.fderiv] at h
  change _ = τ c (planeEmbed x)
    (planeEmbed (EuclideanSpace.single i (1 : ℝ) : E2)) at h
  rw [planeEmbed_basis] at h
  exact h


private abbrev b₂ (i : Fin 2) : E2 := EuclideanSpace.single i (1 : ℝ)
private abbrev axisEmbed (x : E2) : E4 := !₂[x 0,x 1,0,0]

private theorem embed_value : (planeEmbed : E2 → E4) = axisEmbed :=
  funext planeEmbed_apply

private theorem embed_smooth : ContDiff ℝ ∞ axisEmbed :=
  embed_value ▸ planeEmbed.contDiff

private abbrev AxisForm := Fin 2 → E2 → Mat
private abbrev dir₂ (i : Fin 2) (f : E2 → Mat) (x : E2) : Mat := fderiv ℝ f x (b₂ i)
private abbrev curvature₂ (C : AxisForm) (x : E2) : Mat :=
  dir₂ 0 (C 1) x - dir₂ 1 (C 0) x + C 0 x * C 1 x - C 1 x * C 0 x

private theorem plane_derivative (f : E4 → Mat) (x : E2) (i : Fin 2)
    (hf : DifferentiableAt ℝ f (axisEmbed x)) :
    dir₂ i (f ∘ axisEmbed) x = fderiv ℝ f (axisEmbed x) (b (planeIndex i)) := by
  have hEmbed : HasFDerivAt axisEmbed planeEmbed x := embed_value ▸ planeEmbed.hasFDerivAt
  have hChain := hf.hasFDerivAt.comp x hEmbed
  calc
    _ = fderiv ℝ f (axisEmbed x) (planeEmbed (b₂ i)) := DFunLike.congr_fun hChain.fderiv (b₂ i)
    _ = _ := congrArg (fderiv ℝ f (axisEmbed x)) (planeEmbed_basis i)

private theorem curvature_on_plane {C : OneForm} {C₂ : AxisForm} {D : Set E4}
    (hD : IsOpen D) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) D)
    (he : ∀ i : Fin 2, C₂ i = C (planeIndex i) ∘ axisEmbed)
    (x : E2) (hx : axisEmbed x ∈ D) :
    curvature₂ C₂ x = curvature C 0 1 (axisEmbed x) := by
  have hd (i j : Fin 2) :
      dir₂ i (C₂ j) x = fderiv ℝ (C (planeIndex j)) (axisEmbed x) (b (planeIndex i)) := by
    rw [he j]
    exact plane_derivative _ x i
      (((hC (planeIndex j)).contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp))
  have h0 : planeIndex (0 : Fin 2) = (0 : Fin 4) := rfl
  have h1 : planeIndex (1 : Fin 2) = (1 : Fin 4) := rfl
  dsimp only [curvature₂, curvature, skewDerivative]
  rw [hd 0 1, hd 1 0, he 0, he 1]
  simp only [h0, h1, Function.comp_apply, dir]

private theorem diagonal_curl (C : AxisForm) (U : Set E2) (hU : IsOpen U)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (x : E2) (hx : x ∈ U)
    (hDiag : ∀ j : Fin 2, C j x 0 1 = 0 ∧ C j x 1 0 = 0) :
    fderiv ℝ (fun y => C 1 y 0 0) x (b₂ 0) - fderiv ℝ (fun y => C 0 y 0 0) x (b₂ 1) =
      curvature₂ C x 0 0 := by
  have hEntry (i j : Fin 2) :
      fderiv ℝ (fun y => C j y 0 0) x (b₂ i) = dir₂ i (C j) x 0 0 := by
    have hDiff := ((hC j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    exact DFunLike.congr_fun ((matrixEntry 0 0).hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv (b₂ i)
  rw [hEntry 0 1, hEntry 1 0]
  simp only [curvature₂, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    (hDiag 0).1, (hDiag 1).1, zero_mul, add_zero]
  ring

private theorem curvature_local {C C' : OneForm} {D : Set X} (hD : IsOpen D)
    (h : ∀ i, EqOn (C i) (C' i) D) (x : X) (hx : x ∈ D) (i j : Fin 4) :
    curvature C i j x = curvature C' i j x := by
  have hd (i j : Fin 4) : dir i (C j) x = dir i (C' j) x :=
    congrArg (fun L : X →L[ℝ] Mat => L (b i)) ((h j).eventuallyEq_of_mem (hD.mem_nhds hx)).fderiv_eq
  dsimp only [curvature,skewDerivative]
  rw [hd i j, hd j i, h i hx, h j hx]

private theorem curvature_gauge {D V : Set X} {C C' : OneForm} {g h : X → Mat}
    (hD : IsOpen D) (hV : IsOpen V) (hDV : D ⊆ V) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) V)
    (hg : ContDiffOn ℝ ∞ g D) (hh : ContDiffOn ℝ ∞ h D)
    (hInv : ∀ x ∈ D, g x * h x = 1 ∧ h x * g x = 1)
    (hRead : ∀ i, EqOn (C' i) (gauge g h C i) D) (x : X) (hx : x ∈ D) (i j : Fin 4) :
    curvature C' i j x = g x * curvature C i j x * h x := by
  have hPull : pullId C = C := funext (fun i => funext (pullId_eq C i))
  have hG :=
    (OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
      D V id C g h hD hV (fun _ hx => hDV hx) contDiffOn_id hC hg hh hInv).2.2.1 x hx i j
  change curvature (gauge g h (pullId C)) i j x = g x * curvature (pullId C) i j x * h x at hG
  rw [hPull] at hG
  exact (curvature_local hD hRead x hx i j).trans hG

run_cmd recordBoundary "ACTUAL_EMBEDDED_PLANE_DIRECTION_AND_CURVATURE_CONJUGACY"

private abbrev NativeFrame (E : ASDSectors.NativeSU2Bundle.{u} S4) :=
  Fin 2 → (p : S4) → E.Fiber p

private abbrev toFrame (E : ASDSectors.NativeSU2Bundle.{u} S4) (a : S4) (s : NativeFrame E)
    (p : S4) : Mat :=
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p)
    ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))

private abbrev toFundamental (E : ASDSectors.NativeSU2Bundle.{u} S4) (a : S4) (s : NativeFrame E)
    (p : S4) : Mat :=
  Matrix.of (fun i j : Fin 2 => ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p (s j p)) i)

private abbrev firstCoordinate : Mat := Matrix.diagonal ![(1 : ℂ),0]

private theorem actual_projector_matrix (E : ASDSectors.NativeSU2Bundle.{u} S4) (a p : S4)
    (s : NativeFrame E) (P : E.Fiber p →ₗ[ℂ] E.Fiber p)
    (hSpan : ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z)
    (h0 : P (s 0 p) = s 0 p) (h1 : P (s 1 p) = 0) :
    let e := S4LocalTwistedCharts.fundamentalChart E a
    LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        ((e.continuousLinearMapAt ℂ p).toLinearMap.comp (P.comp (e.symmL ℂ p).toLinearMap)) =
      toFundamental E a s p * firstCoordinate * toFrame E a s p := by
  intro e
  have hP (z : E.Fiber p) : P z = inner ℂ (s 0 p) z • s 0 p := by
    calc
      P z = P (∑ i : Fin 2, inner ℂ (s i p) z • s i p) := congrArg P (hSpan z).symm
      _ = _ := by simp only [Fin.sum_univ_two, map_add, map_smul, h0, h1, smul_zero, add_zero]
  apply Matrix.ext
  intro i j
  simp only [LinearMap.toMatrixAlgEquiv_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
  change (e.continuousLinearMapAt ℂ p (P (e.symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))) i =
    (toFundamental E a s p * firstCoordinate * toFrame E a s p) i j
  rw [hP, map_smul]
  simp [toFundamental, toFrame, firstCoordinate, e, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem trace_firstCoordinate (M : Mat) : Matrix.trace (firstCoordinate * M) = M 0 0 := by
  rw [Matrix.trace_fin_two]
  simp [firstCoordinate, Matrix.mul_apply, Fin.sum_univ_two]

private theorem trace_projector_gauge (h g M : Mat) :
    Matrix.trace ((h * firstCoordinate * g) * M) = (g * M * h) 0 0 := by
  calc
    _ = Matrix.trace (h * (firstCoordinate * (g * M))) := by simp only [mul_assoc]
    _ = Matrix.trace ((firstCoordinate * (g * M)) * h) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (firstCoordinate * (g * M * h)) := by rw [mul_assoc]
    _ = _ := trace_firstCoordinate _

run_cmd recordBoundary "ACTUAL_DECK_PROJECTOR_IN_THE_SUPPLIED_FRAME"


set_option linter.unusedVariables false in
theorem the_original_axis_adapted_frame_reads_the_intrinsic_line_curvature :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let M := Matrix (Fin 2) (Fin 2) ℂ;
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
    let readProj := fun (a : S4) (p : Axis) =>
      let e := S4LocalTwistedCharts.fundamentalChart E a;
      LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        ((e.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
          ((proj p).comp (e.symmL ℂ (p : S4)).toLinearMap));
    ∀ (Biv : (p : Axis) → ⋀[ℝ]^2 (V p)) (line : Axis → ℂ),
      (∀ p (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
        Biv p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]) →
      (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
        let curv := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
          E A hA hC a (p : S4) hp (Biv p);
        line p = Matrix.trace (readProj a p * curv)) →
      let E2 := EuclideanSpace ℝ (Fin 2);
      let E4 := S4StereographicMetric.E4;
      let F := ASDSectors.SU2Model;
      let emb := fun x : E2 => (!₂[x 0,x 1,0,0] : E4);
      let axis := fun (c : Bool) (x : E2) => S4StereographicMetric.sphereMap c (emb x);
      let b₂ := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2);
      let Frame := Fin 2 → (p : S4) → E.Fiber p;
      ∀ (c : Bool) (ax : E2 → Axis) (U : Set E2) (W : Set S4) (s : Frame),
        (∀ x, (ax x : S4) = axis c x) →
        IsOpen U → IsOpen W → MapsTo (axis c) U W →
        (∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
          (fun p => Bundle.TotalSpace.mk' F p (s i p)) W) →
        (∀ p ∈ W, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
          E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
          ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) →
        (∀ x ∈ U, proj (ax x) (s 0 (ax x : S4)) = s 0 (ax x : S4) ∧
          proj (ax x) (s 1 (ax x : S4)) = 0) →
        let Γ := fun (j : Fin 2) (x : E2) =>
          Matrix.of (fun a b : Fin 2 => inner ℂ (s a (axis c x))
            (A (s b) (axis c x) (mfderiv 𝓘(ℝ,E2) (𝓡 4) (axis c) x (b₂ j))));
        (∀ x ∈ U, ∀ j, Γ j x 0 1 = 0 ∧ Γ j x 1 0 = 0) →
        let β := fun j x => Γ j x 0 0;
        (∀ j, ContDiffOn ℝ ∞ (β j) U) ∧
        ∀ x ∈ U,
          fderiv ℝ (β 1) x (b₂ 0) - fderiv ℝ (β 0) x (b₂ 1) =
            (S4StereographicMetric.conformalFactor (emb x))^2 • line (ax x) := by
  intro E A hA hC Sphere Axis E5' Vec M Adapted ν ell hEll hLt θ eigFirst eigOther lift d hEig hAdapted
    proj readProj Biv line hBiv hLine E2' E4' F emb axis bAxis Frame c ax U W s hAx hU hW hMap
    hSmooth hUnit hProj Γ hDiag β
  have hNative :=
    OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition.{u}
      E A hA hC
  let Γs (p : S4) (v : TangentSpace (𝓡 4) p) : Mat :=
    Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v))
  let C₄ (i : Fin 4) (y : E4) := Γs (σ c y) (τ c y (b i))
  have hD₄ : IsOpen (σ c ⁻¹' W) :=
    hW.preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hC₄ (i : Fin 4) : ContDiffOn ℝ ∞ (C₄ i) (σ c ⁻¹' W) :=
    smoothColumns hW (C := Γs) (hNative.1 W s hW hSmooth) c i
  have hCol (i : Fin 2) (y : E2) :
      mfderiv 𝓘(ℝ,E2) (𝓡 4) (axis c) y (b₂ i) =
        τ c (axisEmbed y) (b (planeIndex i)) :=
    plane_column c axisEmbed embed_value y i
  have hΓ (i : Fin 2) : Γ i = C₄ (planeIndex i) ∘ axisEmbed := by
    funext y
    exact congrArg (Γs (axis c y)) (hCol i y)
  have hΓSmooth (i : Fin 2) : ContDiffOn ℝ ∞ (Γ i) U := by
    rw [hΓ i]
    exact (hC₄ (planeIndex i)).comp embed_smooth.contDiffOn (fun y hy => hMap hy)
  refine ⟨fun j => (matrixEntry 0 0).contDiff.comp_contDiffOn (hΓSmooth j), ?_⟩
  intro x hx
  let a := axis c x
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let V₄ := σ c ⁻¹' e.baseSet
  let V := W ∩ e.baseSet
  let D := σ c ⁻¹' V
  have hp : axis c x ∈ e.baseSet := mem_baseSet_trivializationAt ASDSectors.SU2Model E.Fiber a
  have hxD : axisEmbed x ∈ D := ⟨hMap hx,hp⟩
  have hV : IsOpen V := hW.inter e.open_baseSet
  have hD : IsOpen D := hV.preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hV₄ : IsOpen V₄ := e.open_baseSet.preimage
    (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  obtain ⟨wedgeForm, density, hWedge, hDensity, _⟩ :=
    S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity.the_original_curvature_has_its_intrinsic_outward_heat_density.{u}
      E A hA hC
  let C₀ (i : Fin 4) (y : E4) :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (σ c y) (τ c y (b i))
  have hC₀ (i : Fin 4) : ContDiffOn ℝ ∞ (C₀ i) V₄ :=
    (S4SameOutwardCurvatureDensityHasItsActualLocalChernSimonsPrimitive.the_same_outward_curvature_density_has_its_actual_local_chern_simons_primitive.{u}
      E A hA hC wedgeForm density hWedge hDensity a c).2.1 i
  let G := toFrame E a s
  let H := toFundamental E a s
  have hTransition := hNative.2.2 W s a hW hSmooth hUnit
  have hG (i j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun y => G y i j) V :=
    hTransition.1 i j
  have hH (i j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun y => H y i j) V :=
    hTransition.2.1 i j
  have hInv (y : E4) (hy : y ∈ D) :
      (G ∘ σ c) y * (H ∘ σ c) y = 1 ∧ (H ∘ σ c) y * (G ∘ σ c) y = 1 :=
    ⟨(hTransition.2.2 (σ c y) hy).1, (hTransition.2.2 (σ c y) hy).2.1⟩
  have hLocal (i : Fin 4) : EqOn (C₄ i) (gauge (G ∘ σ c) (H ∘ σ c) C₀ i) D := by
    intro y hy
    change C₄ i y = G (σ c y) * C₀ i y * H (σ c y) - dir i (G ∘ σ c) y * H (σ c y)
    rw [read_matrix_dir hV hG c y hy i]
    exact (hTransition.2.2 (σ c y) hy).2.2 (τ c y (b i))
  have hConj : curvature C₄ 0 1 (axisEmbed x) =
      G (axis c x) * curvature C₀ 0 1 (axisEmbed x) * H (axis c x) :=
    curvature_gauge hD hV₄ (fun _ hy => hy.2) hC₀ (read_matrix_smooth hG c)
      (read_matrix_smooth hH c) hInv hLocal (axisEmbed x) hxD 0 1
  have hPlane : curvature₂ Γ x = curvature C₄ 0 1 (axisEmbed x) :=
    curvature_on_plane hD₄ hC₄ hΓ x (hMap hx)
  let C₀₂ (i : Fin 2) (y : E2) :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (axis c y)
      (mfderiv 𝓘(ℝ,E2) (𝓡 4) (axis c) y (b₂ i))
  have hΓ₀ (i : Fin 2) : C₀₂ i = C₀ (planeIndex i) ∘ axisEmbed := by
    funext y
    exact congrArg (S4FundamentalConnectionCoordinates.fundamentalGamma E A a (axis c y)) (hCol i y)
  have hPlane₀ : curvature₂ C₀₂ x = curvature C₀ 0 1 (axisEmbed x) :=
    curvature_on_plane hV₄ hC₀ hΓ₀ x hp
  obtain ⟨hAxis, _hCurvature, bTang, hOrientation, hOrth, hN₂, hN₃, _hScale₀, _hScale₁, hTrace⟩ :=
    (S4OriginalFixedAxisCurvatureInItsOrientedDisks.the_original_fixed_axis_curvature_pulls_back_with_its_exact_area_factor.{u}
      E A hA hC a c).2.2 x hp
  let p : Axis := ⟨axis c x,hAxis⟩
  have hpEq : ax x = p := Subtype.ext (hAx x)
  have hProject := hProj x hx
  rw [hpEq] at hProject
  have hReadP : readProj a p = H (axis c x) * firstCoordinate * G (axis c x) :=
    actual_projector_matrix E a (p : S4) s (proj p)
      (hUnit (axis c x) (hMap hx)).2.2 hProject.1 hProject.2
  have hExactBiv : Biv p = exteriorPower.ιMulti ℝ 2 ![bTang 0,bTang 1] :=
    hBiv p bTang ⟨hOrientation,hOrth,hN₂,hN₃⟩
  have hExactLine := hLine a p hp
  change line p = Matrix.trace (readProj a p *
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a (p : S4) hp (Biv p)) at hExactLine
  rw [hExactBiv] at hExactLine
  have hArea :
      Matrix.trace (readProj a p * curvature C₀ 0 1 (axisEmbed x)) =
        (S4StereographicMetric.conformalFactor (axisEmbed x))^2 • line p := by
    rw [← hPlane₀,hExactLine]
    exact hTrace (readProj a p)
  calc
    _ = curvature₂ Γ x 0 0 := diagonal_curl Γ U hU hΓSmooth x hx (hDiag x hx)
    _ = curvature C₄ 0 1 (axisEmbed x) 0 0 := congrArg (matrixEntry 0 0) hPlane
    _ = (G (axis c x) * curvature C₀ 0 1 (axisEmbed x) * H (axis c x)) 0 0 :=
      congrArg (matrixEntry 0 0) hConj
    _ = Matrix.trace (readProj a p * curvature C₀ 0 1 (axisEmbed x)) := by
      rw [hReadP]
      exact (trace_projector_gauge _ _ _).symm
    _ = (S4StereographicMetric.conformalFactor (axisEmbed x))^2 • line p := hArea
    _ = _ := by rw [hpEq]


run_cmd recordBoundary "EXACT_ADAPTED_AXIS_LINE_CURL"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAxisAdaptedFrameReadsTheIntrinsicLineCurvature
