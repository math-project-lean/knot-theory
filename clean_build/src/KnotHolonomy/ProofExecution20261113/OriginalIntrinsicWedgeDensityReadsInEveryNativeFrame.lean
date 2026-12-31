import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity
import KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential
import KnotHolonomy.ProofExecution20261113.S4SameOutwardCurvatureDensityHasItsActualLocalChernSimonsPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 MeasureTheory
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalIntrinsicWedgeDensityReadsInEveryNativeFrame

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B909:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6840cac51921_B909_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B909" then
    IO.FS.withFile "B909_RESIDENT_BOUNDARIES.log" .append fun out => do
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
private abbrev weight := S4StereographicMetric.conformalDensity

private abbrev dir (i : Fin 4) (f : X → Mat) (x : X) : Mat := fderiv ℝ f x (b i)
private abbrev skewDerivative (A : OneForm) (i j : Fin 4) (x : X) : Mat :=
  dir i (A j) x - dir j (A i) x
private abbrev curvature (A : OneForm) (i j : Fin 4) (x : X) : Mat :=
  skewDerivative A i j x + A i x * A j x - A j x * A i x
private abbrev wedgeDensity (A : OneForm) (x : X) : ℂ := (2 : ℂ) * Matrix.trace
  (curvature A 0 1 x * curvature A 2 3 x - curvature A 0 2 x * curvature A 1 3 x +
    curvature A 0 3 x * curvature A 1 2 x)

private abbrev pullId (C : OneForm) (i : Fin 4) (x : X) : Mat :=
  ∑ j : Fin 4, (fderiv ℝ (id : X → X) x (b i)) j • C j (id x)
private abbrev gauge (g h : X → Mat) (C : OneForm) (i : Fin 4) (x : X) : Mat :=
  g x * C i x * h x - dir i g x * h x


private def matrixMul : KMat →L[ℝ] KMat →L[ℝ] KMat :=
  (LinearMap.mk₂ ℝ (fun A B : KMat => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private theorem smoothMul {V : Set X} {f g : X → KMat}
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) V := by
  have h : IsBoundedBilinearMap ℝ (fun p : KMat × KMat => p.1 * p.2) :=
    matrixMul.isBoundedBilinearMap
  exact h.contDiff.comp_contDiffOn (hf.prodMk hg)

private theorem smoothWedge {V : Set X} {C : OneForm} (hV : IsOpen V)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) V) : ContDiffOn ℝ ∞ (wedgeDensity C) V := by
  have hd (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y => dir i (C j) y) V :=
    ((hC j).fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  have hF (i j : Fin 4) : ContDiffOn ℝ ∞ (curvature C i j) V :=
    (((hd i j).sub (hd j i)).add (smoothMul (hC i) (hC j))).sub (smoothMul (hC j) (hC i))
  let trace : KMat →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
  have hTrace := trace.contDiff.comp_contDiffOn
    (((smoothMul (hF 0 1) (hF 2 3)).sub (smoothMul (hF 0 2) (hF 1 3))).add
      (smoothMul (hF 0 3) (hF 1 2)))
  exact contDiffOn_const.mul hTrace

private theorem wedgeGerm {D : Set X} {A B : OneForm} (hD : IsOpen D)
    (he : ∀ i, EqOn (A i) (B i) D) : EqOn (wedgeDensity A) (wedgeDensity B) D := by
  intro x hx
  have hd (i j : Fin 4) : dir i (A j) x = dir i (B j) x :=
    congrArg (fun L : X →L[ℝ] KMat => L (b i)) ((he j).eventuallyEq_of_mem (hD.mem_nhds hx)).fderiv_eq
  have hf (i j : Fin 4) : curvature A i j x = curvature B i j x := by
    dsimp only [curvature, skewDerivative]
    rw [hd i j, hd j i, he i hx, he j hx]
  simp only [wedgeDensity, hf]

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

private theorem gauge_keeps_wedge {D V : Set X} {C C' : OneForm} {g h : X → Mat}
    (hD : IsOpen D) (hV : IsOpen V) (hDV : D ⊆ V)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) V) (hg : ContDiffOn ℝ ∞ g D) (hh : ContDiffOn ℝ ∞ h D)
    (hInv : ∀ x ∈ D, g x * h x = 1 ∧ h x * g x = 1)
    (he : ∀ i, EqOn (C' i) (gauge g h C i) D) :
    EqOn (wedgeDensity C') (wedgeDensity C) D := by
  have hAgree (i : Fin 4) : EqOn (C' i) (gauge g h (pullId C) i) D := by
    intro x hx
    simpa only [gauge, pullId_eq] using he i hx
  intro x hx
  have hW : wedgeDensity (gauge g h (pullId C)) x =
      (fderiv ℝ (id : X → X) x).det • wedgeDensity C (id x) := by
    have hp :=
      (OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
        D V id C g h hD hV (fun _ hx => hDV hx) contDiffOn_id hC hg hh hInv).2.2.2 x hx
    rw [Complex.real_smul]
    exact hp
  have hd : (fderiv ℝ (id : X → X) x).det = 1 := by
    rw [fderiv_id]
    exact LinearMap.det_id
  refine (wedgeGerm hD hAgree hx).trans ?_
  simpa only [hd, one_smul, id_eq] using hW

run_cmd recordBoundary "NATIVE_TANGENT_READ_AND_ORIGINAL_IDENTITY_COORDINATE_GAUGE"

private abbrev ρ (c : Bool) : OpenPartialHomeomorph S4 X :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem stereo_covers (p : S4) : ∃ c, p ∈ (ρ c).source := by
  by_cases hp : (p : E5) = -RoundS4CyclicGeometry.north
  · refine ⟨true, (RoundS4CyclicGeometry.chartInfinity_source p).2 ?_⟩
    intro h
    have hh := congrArg (fun z : E5 => z 0) (hp.symm.trans h)
    change -(RoundS4CyclicGeometry.north 0) = RoundS4CyclicGeometry.north 0 at hh
    have h0 : RoundS4CyclicGeometry.north 0 = (1 : ℝ) := by
      simp [RoundS4CyclicGeometry.north]
    norm_num [h0] at hh
  · exact ⟨false, (RoundS4CyclicGeometry.chartZero_source p).2 hp⟩

private theorem stereo_left (c : Bool) (p : S4) (hp : p ∈ (ρ c).source) :
    σ c (ρ c p) = p := by
  have h := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · exact (congrFun h.1 (ρ false p)).symm.trans
      (RoundS4CyclicGeometry.chartZero_leftInverse p ((RoundS4CyclicGeometry.chartZero_source p).1 hp))
  · exact (congrFun h.2.1 (ρ true p)).symm.trans
      (RoundS4CyclicGeometry.chartInfinity_leftInverse p ((RoundS4CyclicGeometry.chartInfinity_source p).1 hp))

private theorem stereo_inv_smooth (c : Bool) (p : S4) (hp : p ∈ (ρ c).source) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ (ρ c) p := by
  cases c
  · exact RoundS4CyclicGeometry.chartZeroOPH_smooth.contMDiffAt
      (RoundS4CyclicGeometry.chartZeroOPH.open_source.mem_nhds hp)
  · exact RoundS4CyclicGeometry.chartInfinityOPH_smooth.contMDiffAt
      (RoundS4CyclicGeometry.chartInfinityOPH.open_source.mem_nhds hp)

private theorem posWeight (x : X) : 0 < weight x :=
  pow_pos (S4StereographicMetric.conformalFactor_positive x) 4

private theorem smoothWeight : ContDiff ℝ ∞ weight := by
  have hden : ContDiff ℝ ∞ S4StereographicMetric.denominator :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hne (x : X) : S4StereographicMetric.denominator x ≠ 0 := by
    unfold S4StereographicMetric.denominator
    positivity
  exact (contDiff_const.div hden hne).pow 4

private theorem smoothDensityFromCharts (U : S4 → Set S4) (C : S4 → Bool → OneForm)
    (density : S4 → ℂ) (hU : ∀ p, IsOpen (U p)) (hBase : ∀ p, p ∈ U p)
    (hc : ∀ a c i, ContDiffOn ℝ ∞ (C a c i) (σ c ⁻¹' U a))
    (he : ∀ a c x, x ∈ σ c ⁻¹' U a → wedgeDensity (C a c) x = weight x • density (σ c x)) :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ density := by
  intro p
  obtain ⟨c, hs⟩ := stereo_covers p
  let D := σ c ⁻¹' U p
  have hD : IsOpen D := (hU p).preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hWindow : ρ c p ∈ D := by
    change σ c (ρ c p) ∈ U p
    rw [stereo_left c p hs]
    exact hBase p
  let localDensity : X → ℂ := fun x => (weight x)⁻¹ • wedgeDensity (C p c) x
  have hSmooth : ContDiffOn ℝ ∞ localDensity D :=
    (smoothWeight.contDiffOn.inv (fun x _ => ne_of_gt (posWeight x))).smul (smoothWedge hD (hc p c))
  have hAt := hSmooth.contDiffAt (hD.mem_nhds hWindow)
  apply (hAt.contMDiffAt.comp p (stereo_inv_smooth c p hs)).congr_of_eventuallyEq
  filter_upwards [(hU p).mem_nhds (hBase p), (ρ c).open_source.mem_nhds hs] with q hq hqS
  have hR : σ c (ρ c q) = q := stereo_left c q hqS
  have hqD : ρ c q ∈ D := by
    change σ c (ρ c q) ∈ U p
    rwa [hR]
  change density q = localDensity (ρ c q)
  dsimp only [localDensity]
  rw [he p c (ρ c q) hqD, hR, smul_smul, inv_mul_cancel₀ (ne_of_gt (posWeight _)), one_smul]

run_cmd recordBoundary "SAME_DENSITY_SMOOTH_AT_ALL_SPHERE_POINTS"


theorem the_original_intrinsic_wedge_density_reads_in_every_native_frame :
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
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p), wedgeForm p e = wedge a p hp e) →
  (∀ (p : S4) (e : Fin 4 → V p),
    wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p) →
let E4 := S4StereographicMetric.E4;
let Mat := Matrix (Fin 2) (Fin 2) ℂ;
let b := S4StereographicMetric.basis;
let σ := S4StereographicMetric.sphereMap;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let Frame := Fin 2 → (p : S4) → E.Fiber p;
let Smooth := fun (O : Set S4) (s : Frame) =>
  ∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s i p)) O;
let Unitary := fun (O : Set S4) (s : Frame) =>
  ∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z;
let Γ := fun (s : Frame) (p : S4) (v : V p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let d := fun (i : Fin 4) (f : E4 → Mat) (x : E4) => fderiv ℝ f x (b i);
let curv := fun (C : Fin 4 → E4 → Mat) (i j : Fin 4) (x : E4) =>
  d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x;
let value := fun (C : Fin 4 → E4 → Mat) (x : E4) => (2 : ℂ) * Matrix.trace
  (curv C 0 1 x * curv C 2 3 x - curv C 0 2 x * curv C 1 3 x + curv C 0 3 x * curv C 1 2 x);
ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ density ∧ MeasureTheory.Integrable density μ ∧
∀ (U : Set S4) (s : Frame) (c : Bool), IsOpen U → Smooth U s → Unitary U s →
  let C := fun (i : Fin 4) (x : E4) => Γ s (σ c x) (S4StereographicMetric.nativeTangent c x (b i));
  IsOpen (σ c ⁻¹' U) ∧
  (∀ i, ContDiffOn ℝ ∞ (C i) (σ c ⁻¹' U)) ∧
  ∀ x ∈ σ c ⁻¹' U,
    value C x = S4StereographicMetric.conformalDensity x • density (σ c x) := by
  intro E A hA hC Sphere Vec K wedge wedgeForm density hWedge hDensity E4' Mat' basis σmap μ
    Frame Smooth Unitary Γ d F value
  let base (a : S4) := (S4LocalTwistedCharts.fundamentalChart E a).baseSet
  let C₀ (a : S4) (c : Bool) : OneForm := fun i x =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (σ c x) (τ c x (b i))
  have hBaseOpen (a : S4) : IsOpen (base a) :=
    (S4LocalTwistedCharts.fundamentalChart E a).open_baseSet
  have hBase (p : S4) : p ∈ base p :=
    mem_baseSet_trivializationAt ASDSectors.SU2Model E.Fiber p
  have hB792 :=
    S4SameOutwardCurvatureDensityHasItsActualLocalChernSimonsPrimitive.the_same_outward_curvature_density_has_its_actual_local_chern_simons_primitive.{u}
      E A hA hC wedgeForm density hWedge hDensity
  have hC₀ (a : S4) (c : Bool) (i : Fin 4) :
      ContDiffOn ℝ ∞ (C₀ a c i) (σ c ⁻¹' base a) :=
    (hB792 a c).2.1 i
  have hOriginal (a : S4) (c : Bool) (x : X) (hx : x ∈ σ c ⁻¹' base a) :
      wedgeDensity (C₀ a c) x = weight x • density (σ c x) := by
    have hp := hB792 a c
    have hCS :=
      OriginalFourDimensionalChernSimonsDifferential.the_original_chern_simons_differential_is_the_curvature_square
        (σ c ⁻¹' base a) (C₀ a c) hp.1 (hC₀ a c)
    rw [Complex.real_smul]
    exact (hCS.2 x hx).symm.trans (hp.2.2.2 x hx)
  have hsmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ density :=
    smoothDensityFromCharts base C₀ density hBaseOpen hBase hC₀ hOriginal
  have hInt : Integrable density μ := by
    let : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    let : BorelSpace S4 := S4RoundVolume.borelSpace
    let : IsFiniteMeasure S4RoundVolume.roundVolume :=
      S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
    exact hsmooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hsmooth, hInt, ?_⟩
  intro U s c hU hs hus C
  have hNative :=
    OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition.{u}
      E A hA hC
  have hU4 := hU.preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hSmoothC (i : Fin 4) : ContDiffOn ℝ ∞ (C i) (σ c ⁻¹' U) :=
    smoothColumns hU (hNative.1 U s hU hs) c i
  refine ⟨hU4, hSmoothC, ?_⟩
  intro x hx
  let a := σ c x
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let W := U ∩ base a
  let D := σ c ⁻¹' W
  let V := σ c ⁻¹' base a
  have hW : IsOpen W := hU.inter (hBaseOpen a)
  have hD : IsOpen D := hW.preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hV : IsOpen V := (hBaseOpen a).preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hDV : D ⊆ V := fun _ hy => hy.2
  have hxD : x ∈ D := ⟨hx,hBase a⟩
  let H : S4 → Mat := fun p => Matrix.of (fun i j : Fin 2 => (e.continuousLinearMapAt ℂ p (s j p)) i)
  let G : S4 → Mat := fun p => Matrix.of (fun i j : Fin 2 => inner ℂ (s i p)
    (e.symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
  have hTransition := hNative.2.2 U s a hU hs hus
  have hG (i j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => G p i j) W :=
    hTransition.1 i j
  have hH (i j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => H p i j) W :=
    hTransition.2.1 i j
  have hInv (y : X) (hy : y ∈ D) :
      (G ∘ σ c) y * (H ∘ σ c) y = 1 ∧ (H ∘ σ c) y * (G ∘ σ c) y = 1 :=
    ⟨(hTransition.2.2 (σ c y) hy).1,(hTransition.2.2 (σ c y) hy).2.1⟩
  have hEq (i : Fin 4) : EqOn (C i) (gauge (G ∘ σ c) (H ∘ σ c) (C₀ a c) i) D := by
    intro y hy
    change C i y = G (σ c y) * C₀ a c i y * H (σ c y) - dir i (G ∘ σ c) y * H (σ c y)
    rw [read_matrix_dir hW hG c y hy i]
    exact (hTransition.2.2 (σ c y) hy).2.2 (τ c y (b i))
  have hValue := gauge_keeps_wedge hD hV hDV (hC₀ a c) (read_matrix_smooth hG c)
    (read_matrix_smooth hH c) hInv hEq hxD
  exact hValue.trans (hOriginal a c x (hDV hxD))


run_cmd recordBoundary "EXACT_DENSITY_AND_EVERY_NATIVE_FRAME"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalIntrinsicWedgeDensityReadsInEveryNativeFrame
