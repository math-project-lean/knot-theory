import KnotHolonomy.ProofExecution20261113.OriginalRadialConnectionSuppliesItsRelativeCurvatureBounds
import KnotHolonomy.ProofExecution20261113.OriginalRelativeFormSuppliesTheActualThinAxisStokesCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalCoarseConnectionHasItsActualAngularComparisonModel
import KnotHolonomy.ProofExecution20261113.OriginalAngularFormKeepsItsExactTubeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionReadbackInActualPhysicalCharts
import KnotHolonomy.ProofExecution20261113.OriginalRelativeTransgressionGluedOnTheRegularSphere
import KnotHolonomy.ProofExecution20261113.OriginalTubeTransgressionBoundsTransferToStereographicBalls

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularModelHasItsActualRelativeStokesInputs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B910:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_30861a1c6770_B910_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B910" then
    IO.FS.withFile "B910_RESIDENT_BOUNDARIES.log" .append fun out => do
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
private abbrev TE := TangentBundle 𝓘(ℝ,E4) E4
private abbrev Axis := RoundS4CyclicGeometry.axis
private abbrev basis := S4StereographicMetric.basis
private abbrev stereo := S4StereographicMetric.sphereMap
private abbrev Form := E4 [⋀^Fin 3]→L[ℝ] ℂ
private abbrev OneForm := Fin 4 → E4 → Mat
private abbrev BundleForm := Sphere → (p : Sphere) → Vec p →L[ℝ] Mat

private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def z5 (p : Sphere) : ℂ := ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I
private def reg4 : Set E4 := {x | z4 x ≠ 0}
private def regS : Set Sphere := {p | z5 p ≠ 0}
private def rad (x : E4) : ℝ := ‖z4 x‖
private def emb (y : E2) : E4 := !₂[y 0,y 1,0,0]
private def base (x : E4) : E2 := !₂[x 0,x 1]
private def radial (x : E4) : E4 := !₂[0,0,x 2,x 3]
private def scale (t : ℝ) (x : E4) : E4 := !₂[x 0,x 1,t*x 2,t*x 3]
private def quotient (ν : ℕ) (x : E4) : E4 :=
  let w := (‖z4 x‖ : ℂ) * (z4 x / (‖z4 x‖ : ℂ)) ^ ν
  !₂[x 0,x 1,w.re,w.im]
private def normal (z : ℝ × ℝ) : E5 :=
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) + z.2 • EuclideanSpace.single 4 (1 : ℝ)
private def readNormal (p : E5) : ℝ × ℝ := (p 3,p 4)
private def norm2 (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1^2 + z.2^2)
private def H : Mat := Matrix.diagonal ![Complex.I,-Complex.I]
private def Kill (ell : ℕ) (z : ℂ) : Mat :=
  if z = 0 then 1 else Matrix.diagonal ![(z / (‖z‖ : ℂ)) ^ (-(ell : ℤ)),(z / (‖z‖ : ℂ)) ^ ell]
private abbrev push (N : E4 → Sphere) (x v : E4) : Vec (N x) :=
  mfderiv 𝓘(ℝ,E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
private abbrev read (A : BundleForm) (N : E4 → Sphere) (i : Sphere) : OneForm :=
  fun j x => A i (N x) (push N x (basis j))
private def chartRead (c : Bool) : OpenPartialHomeomorph Sphere E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem read_add (a b : E5) : readNormal (a+b) = readNormal a + readNormal b := rfl
private theorem read_smul (r : ℝ) (a : E5) : readNormal (r • a) = r • readNormal a := rfl
private theorem read_normal (z : ℝ × ℝ) : readNormal (normal z) = z := by
  apply Prod.ext <;> norm_num [readNormal,normal,PiLp.single_apply]

private theorem normSq_z4 (x : E4) : Complex.normSq (z4 x) = x 2^2 + x 3^2 := by
  simp [z4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

private theorem local_radius (x : E4) : norm2 (x 2,x 3) = rad x := by
  rw [rad,Complex.norm_def,normSq_z4]
  rfl

private theorem local_normal {N : E4 → Sphere} {a : E2 → ↥Axis} {x : E4}
    (h : (N x : E5) = Real.cos (norm2 (x 2,x 3)) • ((a (base x) : Sphere) : E5) +
      Real.sinc (norm2 (x 2,x 3)) • normal (x 2,x 3)) :
    z5 (N x) = (Real.sinc (rad x) : ℂ) * z4 x := by
  have hz : readNormal ((a (base x) : Sphere) : E5) = 0 :=
    Prod.ext (a (base x)).property.1 (a (base x)).property.2
  have hr := congrArg readNormal h
  rw [read_add,read_smul,read_smul,hz,read_normal,local_radius,smul_zero,zero_add] at hr
  have h₃ : (N x : E5) 3 = Real.sinc (rad x) * x 2 := congrArg Prod.fst hr
  have h₄ : (N x : E5) 4 = Real.sinc (rad x) * x 3 := congrArg Prod.snd hr
  unfold z5 z4
  rw [h₃,h₄]
  push_cast
  ring

private theorem sinc_positive (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x < Real.pi / 2) : 0 < Real.sinc x := by
  rcases h₀.eq_or_lt with h | h
  · simp [← h]
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_pos])) h

private theorem local_sine_radius {N : E4 → Sphere} {x : E4} (hπ : rad x < Real.pi / 2)
    (hz : z5 (N x) = (Real.sinc (rad x) : ℂ) * z4 x) :
    ‖z5 (N x)‖ = Real.sin (rad x) := by
  have hS : 0 < Real.sinc (rad x) := sinc_positive _ (norm_nonneg _) hπ
  rw [hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS]
  change Real.sinc (rad x) * rad x = Real.sin (rad x)
  by_cases hx : rad x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx,div_mul_cancel₀ _ hx]

private theorem local_gauge {N : E4 → Sphere} {x : E4} (hπ : rad x < Real.pi / 2)
    (hz : z5 (N x) = (Real.sinc (rad x) : ℂ) * z4 x) (hx : x ∈ reg4) (ell : ℕ) :
    Kill ell (z5 (N x)) = Kill ell (z4 x) := by
  have hS : 0 < Real.sinc (rad x) := sinc_positive _ (norm_nonneg _) hπ
  have hsC : (Real.sinc (rad x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have he : (‖z5 (N x)‖ : ℂ) = (Real.sinc (rad x) : ℂ) * (‖z4 x‖ : ℂ) := by
    rw [hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS,Complex.ofReal_mul]
  have hNZ : z5 (N x) ≠ 0 := hz.symm ▸ mul_ne_zero hsC hx
  unfold Kill
  rw [ite_eq_right hNZ,ite_eq_right (show z4 x ≠ 0 from hx)]
  have hu : z5 (N x) / (‖z5 (N x)‖ : ℂ) = z4 x / (‖z4 x‖ : ℂ) := by
    rw [he,hz,mul_div_mul_left _ _ hsC]
  rw [hu]

private theorem regular_of_tube {N : E4 → Sphere} {x : E4} (hπ : rad x < Real.pi / 2)
    (hz : z5 (N x) = (Real.sinc (rad x) : ℂ) * z4 x) :
    N x ∈ regS ↔ x ∈ reg4 := by
  change z5 (N x) ≠ 0 ↔ z4 x ≠ 0
  rw [hz]
  exact mul_ne_zero_iff_left (Complex.ofReal_ne_zero.mpr (sinc_positive _ (norm_nonneg _) hπ).ne')

private theorem axis_of_normal_zero (p : Sphere) (hp : z5 p = 0) : p ∈ Axis := by
  change (p : E5) 3 = 0 ∧ (p : E5) 4 = 0
  exact ⟨by simpa [z5,Complex.mul_re] using congrArg Complex.re hp,
    by simpa [z5,Complex.mul_im] using congrArg Complex.im hp⟩

private theorem angular_read (x v : E4) :
    ((star (z4 x) * z4 v).im / (rad x)^2) =
      ((-x 3) * v 2 + x 2 * v 3) / (x 2^2 + x 3^2) := by
  rw [rad,Complex.sq_norm,normSq_z4]
  congr 1
  simp [z4,Complex.mul_im,Complex.mul_re]
  ring

private theorem scale_zero (x : E4) : scale 0 x = emb (base x) := by
  ext i
  fin_cases i <;> simp [scale,emb,base]

private def flatten : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => emb (base x)
      map_add' := by intro x y; ext i; fin_cases i <;> simp [emb,base,PiLp.add_apply]
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [emb,base,PiLp.smul_apply] }

private theorem chain_to_chart {N P : E4 → Sphere} {f : Sphere → Sphere} {u : E4 → E4} {x : E4}
    (hN : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) N x)
    (hP : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) P (u x))
    (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f (N x)) (hu : DifferentiableAt ℝ u x)
    (he : f ∘ N =ᶠ[𝓝 x] P ∘ u) (v : E4) :
    (mfderiv (𝓡 4) (𝓡 4) f (N x) (push N x v) : E4) = (push P (u x) (fderiv ℝ u x v) : E4) := by
  let v' := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have h1 := mfderiv_comp_apply x hf hN v'
  have h2 := DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := 𝓡 4)) v'
  change (mfderiv 𝓘(ℝ,E4) (𝓡 4) (f ∘ N) x v' : E4) =
    (mfderiv 𝓘(ℝ,E4) (𝓡 4) (P ∘ u) x v' : E4) at h2
  have h3 := mfderiv_comp_apply x hP hu.mdifferentiableAt v'
  rw [mfderiv_eq_fderiv] at h3
  exact h1.symm.trans (h2.trans h3)

private theorem chart_right (c : Bool) (x : E4) : chartRead c (stereo c x) = x := by
  have hc := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · change RoundS4CyclicGeometry.chartZeroOPH (S4StereographicMetric.sphereMap false x) = x
    rw [← hc.1]
    exact RoundS4CyclicGeometry.chartZero_inverse x
  · change RoundS4CyclicGeometry.chartInfinityOPH (S4StereographicMetric.sphereMap true x) = x
    rw [← hc.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_inverse x

private theorem coordinate_expansion (w : E4) : ∑ j : Fin 4, w j • basis j = w := by
  simpa only [basis,S4StereographicMetric.basis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w

run_cmd recordBoundary "ACTUAL_TUBE_RADIUS_GAUGE_AND_TWO_NATIVE_CHAIN_RULES"

private theorem base_emb (y : E2) : base (emb y) = y := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> rfl

private def signed (T : Form) : Fin 4 → ℂ :=
  ![T ![basis 1,basis 2,basis 3],-T ![basis 0,basis 2,basis 3],
    T ![basis 0,basis 1,basis 3],-T ![basis 0,basis 1,basis 2]]

private abbrev nativeFiber := ASDSectors.SU2Model
private def gamma_clm {E : ASDSectors.NativeSU2Bundle.{u} Sphere}
    (A : CovariantDerivative (𝓡 4) nativeFiber E.Fiber) (s : Fin 2 → (p : Sphere) → E.Fiber p)
    (p : Sphere) : Vec p →L[ℝ] Mat :=
  ContinuousLinearMap.pi (fun a : Fin 2 => ContinuousLinearMap.pi (fun b : Fin 2 =>
    ((innerSL ℂ (s a p)).restrictScalars ℝ).comp (A (s b) p)))

private abbrev S4 := Sphere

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


private def z5Ambient (x : E5) : ℂ := (x 3 : ℂ) + (x 4 : ℂ) * Complex.I
private def gauge (ell : ℕ) (p : Sphere) : Mat := Kill ell (z5 p)
private abbrev ScalarSmooth (f : Sphere → ℂ) (p : Sphere) := ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f p
private abbrev EntriesSmooth (f : Sphere → Mat) (p : Sphere) := ∀ a b : Fin 2, ScalarSmooth (fun q => f q a b) p

private theorem z5_contDiff : ContDiff ℝ ∞ z5Ambient := by
  have h (i : Fin 5) : ContDiff ℝ ∞ (fun x : E5 => x i) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp (h 3)).add
    ((Complex.ofRealCLM.contDiff.comp (h 4)).mul contDiff_const)

private theorem gauge_smooth (ell : ℕ) (p : Sphere) (hp : p ∈ regS) :
    EntriesSmooth (gauge ell) p := by
  intro a b
  let z : Sphere → ℂ := fun p => z5Ambient (p : E5)
  have hz : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ z :=
    z5_contDiff.contMDiff.comp contMDiff_coe_sphere
  have hNZ : z p ≠ 0 := hp
  have hNorm : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ : ℂ)) (z p) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ hNZ)
  have hNormNZ : (‖z p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hNZ)
  have hUnit : ContDiffAt ℝ ∞ (fun w : ℂ => w / (‖w‖ : ℂ)) (z p) :=
    by
      have hfun : (fun w : ℂ => w / (‖w‖ : ℂ)) = fun w => w * (‖w‖ : ℂ)⁻¹ :=
        funext (fun w => div_eq_mul_inv _ _)
      rw [hfun]
      exact (contDiffAt_id : ContDiffAt ℝ ∞ (fun w : ℂ => w) (z p)).mul (hNorm.inv hNormNZ)
  have hUnitNZ : z p / (‖z p‖ : ℂ) ≠ 0 := div_ne_zero hNZ hNormNZ
  have hNear : ∀ᶠ q in 𝓝 p, z q ≠ 0 := hz.continuous.continuousAt (isOpen_ne.mem_nhds hNZ)
  apply ContMDiffAt.congr_of_eventuallyEq (f := fun q =>
    (Matrix.diagonal ![(z q / (‖z q‖ : ℂ)) ^ (-(ell : ℤ)),
      (z q / (‖z q‖ : ℂ)) ^ ell] : Mat) a b)
  · by_cases h : a = b
    · subst b
      fin_cases a
      · change ScalarSmooth (fun q => (z q / (‖z q‖ : ℂ)) ^ (-(ell : ℤ))) p
        simp only [zpow_neg,zpow_natCast]
        exact ((hUnit.pow ell).inv (pow_ne_zero _ hUnitNZ)).contMDiffAt.comp p hz.contMDiffAt
      · change ScalarSmooth (fun q => (z q / (‖z q‖ : ℂ)) ^ ell) p
        exact (hUnit.pow ell).contMDiffAt.comp p hz.contMDiffAt
    · simpa only [Matrix.diagonal_apply_ne _ h] using
        (contMDiffAt_const : ScalarSmooth (fun _ : Sphere => (0 : ℂ)) p)
  · filter_upwards [hNear] with q hq
    rw [gauge,Kill,ite_eq_right (show z5 q ≠ 0 from hq)]
    rfl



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


private def deriv (i : Fin 4) (f : E4 → Mat) (x : E4) : Mat := fderiv ℝ f x (basis i)
private def comm (A B : Mat) : Mat := A*B-B*A
private def curv₁ (A : OneForm) (i j : Fin 4) (x : E4) : Mat :=
  deriv i (A j) x - deriv j (A i) x + comm (A i x) (A j x)
private def curv₂ (A : OneForm) (i j : Fin 4) (x : E4) : Mat :=
  deriv i (A j) x - deriv j (A i) x + A i x * A j x - A j x * A i x
private def diffForm (A B : OneForm) : OneForm := fun i x => A i x - B i x
private def relD₁ (A B : OneForm) (i j : Fin 4) (x : E4) : Mat :=
  deriv i (diffForm A B j) x - deriv j (diffForm A B i) x +
    comm (B i x) (diffForm A B j x) - comm (B j x) (diffForm A B i x)
private def relD₂ (A B : OneForm) (i j : Fin 4) (x : E4) : Mat :=
  deriv i (diffForm A B j) x - deriv j (diffForm A B i) x +
    B i x * diffForm A B j x - diffForm A B j x * B i x -
      B j x * diffForm A B i x + diffForm A B i x * B j x
private def cyclic (a : OneForm) (F : Fin 4 → Fin 4 → E4 → Mat)
    (i j k : Fin 4) (x : E4) : Mat :=
  a i x * F j k x + a j x * F k i x + a k x * F i j x
private def coefficient (a : OneForm) (F D : Fin 4 → Fin 4 → E4 → Mat)
    (i j k : Fin 4) (x : E4) : ℂ :=
  Matrix.trace (2 • cyclic a F i j k x + cyclic a D i j k x +
    (2 / 3 : ℂ) • cyclic a (fun i j y => comm (a i y) (a j y)) i j k x)
private def rel₁ (A B : OneForm) (x : E4) (v : Fin 3 → E4) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    ((v 0 i) * (v 1 j) * (v 2 k)) • coefficient (diffForm A B) (curv₁ B) (relD₁ A B) i j k x
private def rel₂ (A B : OneForm) (x : E4) (v : Fin 3 → E4) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    ((v 0 i) * (v 1 j) * (v 2 k)) • coefficient (diffForm A B) (curv₂ B) (relD₂ A B) i j k x

private theorem relate_chart_forms (A M₁ M₂ : OneForm) {S : Set E4} (hS : IsOpen S)
    (hSame : ∀ i, EqOn (M₁ i) (M₂ i) S) (x : E4) (hx : x ∈ S) (v : Fin 3 → E4) :
    rel₁ A M₁ x v = rel₂ A M₂ x v := by
  have hVal (i : Fin 4) : M₁ i x = M₂ i x := hSame i hx
  have hMD (i j : Fin 4) : deriv i (M₁ j) x = deriv i (M₂ j) x := by
    have hh : M₁ j =ᶠ[𝓝 x] M₂ j := by filter_upwards [hS.mem_nhds hx] with y hy using hSame j hy
    exact DFunLike.congr_fun hh.fderiv_eq _
  have hAd (i : Fin 4) : diffForm A M₁ i x = diffForm A M₂ i x := by simp only [diffForm,hVal]
  have hAD (i j : Fin 4) : deriv i (diffForm A M₁ j) x = deriv i (diffForm A M₂ j) x := by
    have hh : diffForm A M₁ j =ᶠ[𝓝 x] diffForm A M₂ j := by
      filter_upwards [hS.mem_nhds hx] with y hy
      exact congrArg (A j y - ·) (hSame j hy)
    exact DFunLike.congr_fun hh.fderiv_eq _
  have hFCurv (i j : Fin 4) : curv₁ M₁ i j x = curv₂ M₂ i j x := by
    simp only [curv₁,curv₂,comm,hVal,hMD]
    abel
  have hDCurv (i j : Fin 4) : relD₁ A M₁ i j x = relD₂ A M₂ i j x := by
    simp only [relD₁,relD₂,comm,hVal,hAd,hAD]
    abel
  unfold rel₁ rel₂
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [coefficient,cyclic,hAd,hFCurv,hDCurv]

private theorem flatten_basis (j : Fin 4) :
    flatten (basis j) = if j < 2 then basis j else 0 := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> fin_cases j <;>
    norm_num [flatten,emb,base,basis,S4StereographicMetric.basis,PiLp.single_apply]

private theorem normal_continuous : Continuous z4 := by
  have h (i : Fin 4) : Continuous (fun p : E4 => p i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  exact (Complex.continuous_ofReal.comp (h 2)).add
    ((Complex.continuous_ofReal.comp (h 3)).mul continuous_const)

private theorem regular_open : IsOpen reg4 := isOpen_ne_fun normal_continuous continuous_const

private theorem center_regular_radius (y : E2) : rad (emb y) = 0 := by simp [rad,z4,emb]

private theorem fill_right_derivative {U : Set E4} (hU : IsOpen U)
    {x : E4} (hx : x ∈ U) {φ ψ : E4 → E4}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ (φ x))
    (he : EqOn (ψ ∘ φ) id U) (v : E4) :
    fderiv ℝ ψ (φ x) (fderiv ℝ φ x v) = v := by
  have hG : ψ ∘ φ =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy using he hy
  have hC := (hψ.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  have hh := hC.symm.trans (hG.fderiv_eq.trans (fderiv_id (𝕜 := ℝ) (x := x)))
  exact DFunLike.congr_fun hh v

run_cmd recordBoundary "EXACT_LOCAL_TRANSGRESSION_AND_NATIVE_INVERSE_TANGENT"


set_option linter.unusedTactic false in
theorem the_original_angular_model_has_its_actual_relative_stokes_inputs :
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
              (∀ i j p, p ∈ (V i ∩ V j) ∩ O → ∀ v : Vec p,
                Matrix.of (fun l m : Fin 2 =>
                  (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g0 i j x l m) p v)) =
                    g0 i j p * M i p v - M j p v * g0 i j p ∧
                a j p v = g0 i j p * a i p v * g0 j i p) ∧
              let b := S4StereographicMetric.basis;
              let σ := S4StereographicMetric.sphereMap;
              let J := S4StereographicTransitionPositive.transition;
              let weight := S4StereographicMetric.conformalDensity;
              let O₄ : Set E4 := {x | z4 x ≠ 0};
              let Form := E4 [⋀^Fin 3]→L[ℝ] ℂ;
              let signed := fun (Tform : Form) =>
                (![Tform ![b 1,b 2,b 3],-Tform ![b 0,b 2,b 3],
                  Tform ![b 0,b 1,b 3],-Tform ![b 0,b 1,b 2]] : Fin 4 → ℂ);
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
                    weight x • (fB (σ c x) - fM (σ c x))) ∧
                (∀ c i x, x ∈ O₄ → σ c x ∈ V i →
                  wedge (read B (σ c) i) x = weight x • fB (σ c x) ∧
                  wedge (read M (σ c) i) x = weight x • fM (σ c x)) ∧
                ∀ (L₀ : Set E4) (F₀ : E4 → S) (i : S) (c : Bool), IsOpen L₀ →
                  ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ F₀ L₀ → MapsTo F₀ L₀ (V i ∩ O) →
                  let chartRead : OpenPartialHomeomorph S E4 :=
                    if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH;
                  let q₀ := chartRead ∘ F₀;
                  ∀ x ∈ L₀,
                    wedge (read B F₀ i) x =
                      ((fderiv ℝ q₀ x).det * weight (q₀ x)) • fB (F₀ x) ∧
                    wedge (read M F₀ i) x =
                      ((fderiv ℝ q₀ x).det * weight (q₀ x)) • fM (F₀ x) := by
  intro E A hA S₀ F₀ E4₀ K₀ Vec₀ Sect₀ Smooth₀ hC hHerm hDet ν ell hPos hLt θ R rotate
    lift hLiftDet hTransport Γ push₀ E2₀ Axis₀ τ emb₀ radial₀ scale₀ d hSpec E5₀ normalRead radius
    normal₀ basePart T z5₀ z4₀ power Q₀ base₀ Sector one next L hLDet hLSmooth hLOne hLStep
  obtain ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,
    B,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap,
    W,B₀,a₀,hWOpen,hWAxis,hB₀Smooth,hB₀Read,hB₀Leibniz,hB₀Metric,
    hBetaSmooth,hBetaLie,hBetaOverlap,hBetaAxis,hLocalAxis,
    I,ε₀,χ,η,D₀,hI,hε₀,hε₀₁,hεLe,hCoverSmall,hχ,hχBound,hχOne,hχSupport,hη,hηZero,
    hPreferred,hFar,hMSmooth,hMLie,hMOverlap⟩ :=
    OriginalCoarseConnectionHasItsActualAngularComparisonModel.the_original_coarse_connection_has_its_actual_angular_comparison_model
      E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec L hLDet hLSmooth hLOne hLStep
  run_tac liftM (recordBoundary "SAME_B902_CONNECTION_AND_SIGNED_ANGULAR_MODEL")
  let N : Bool → E4 → Sphere := fun c x => tube (axisChart c (base x),(x 2,x 3))
  let D : Set E4 := {x | norm2 (x 2,x 3) < ε}
  let V : Sphere → Set Sphere := fun i => q '' U i
  let β : Sphere → (p : Sphere) → Vec p → Mat := fun i p v => Matrix.of (fun j k : Fin 2 => a₀ i j k p v)
  let βlin : BundleForm := fun i p =>
    ContinuousLinearMap.pi (fun j : Fin 2 => ContinuousLinearMap.pi (fun k : Fin 2 => a₀ i j k p))
  let wℓ : ℝ := (ell : ℝ) / (ν : ℝ)
  let M : BundleForm := fun i p => βlin i p - wℓ • D₀ i p
  let projectAxis : Sphere → Sphere := extendAxis retract
  have hVOpen (i : Sphere) : IsOpen (V i) := hOpenQ (U i) (hU i).1
  have hVCover (p : Sphere) : ∃ i : Sphere, p ∈ V i := by
    obtain ⟨r,hr⟩ := hSurj p
    exact ⟨r,r,(hU r).2.1,hr⟩
  have hGInv (i j p : Sphere) (hp : p ∈ V i ∩ V j) :
      g0 i j p * g0 j i p = 1 ∧ g0 j i p * g0 i j p = 1 :=
    ⟨(hG0Mul j i j p hp.2 hp.1 hp.2).trans (hG0Id j p hp.2),
     (hG0Mul i j i p hp.1 hp.2 hp.1).trans (hG0Id i p hp.1)⟩
  obtain ⟨Tg,fB,fM,hZeroT,hZeroF,hSignedSmooth,hFSmoothB,hFSmoothM,hStereo,hDiv,hGlobal,hPhysical⟩ :=
    OriginalRelativeTransgressionGluedOnTheRegularSphere.the_original_relative_transgression_glues_on_the_regular_sphere
      Sphere V g0 B M hVOpen (fun p _ => hVCover p) hG0Smooth hGInv hBSmooth hMSmooth hBOverlap
      (fun i j p hp v => (hMOverlap i j p hp v).1)
  obtain ⟨_hReg4,_hRegS,hRegStereo,hReadStereo,_hJ,hNativeRead⟩ :=
    OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts
  have hReadB := (hNativeRead Sphere V g0 B hVOpen hBSmooth hG0Smooth hGInv hBOverlap).1
  have hΓSmooth :=
    (OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
      E A hA hC).1
  have hQSmooth : ContDiffOn ℝ ∞ (quotient ν) reg4 :=
    (OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian.1 ν).1
  obtain ⟨hRegOpen,_hQReg,_hR,hqSmooth,_hInv⟩ :=
    OriginalSphereAngularQuotientHasNativeRegularLocalInverses.the_original_sphere_angular_quotient_has_native_regular_local_inverses
      ν ell hPos hLt q hQVals
  have hProjAt (p : Sphere) (hp : p ∈ T) : MDifferentiableAt (𝓡 4) (𝓡 4) projectAxis p :=
    (((extendAxis_smooth retract hProjSmooth) p hp).contMDiffAt (hT.mem_nhds hp)).mdifferentiableAt (by simp)
  obtain ⟨rflat,rfar,cut,hrflat,hrorder,hrfar,_hSinFlat,_hSinFar,_hCutSmooth,_hCutBound,hFlat,_hFar,_hCutInner,hReadEta⟩ :=
    OriginalAngularFormKeepsItsExactTubeCutoff.the_original_angular_form_keeps_its_exact_tube_cutoff
      ε₀ χ hε₀ hε₀₁ hχ hχBound hχOne hχSupport
  have hNativeNormal (c : Bool) (x : E4) :
      z5 (N c x) = (Real.sinc (rad x) : ℂ) * z4 x := local_normal (hTubeVals (axisChart c (base x)) (x 2,x 3))
  have hSmallAmbient (x : E4) (hx : x ∈ D) : rad x < Real.pi / 2 := by
    have hlt : norm2 (x 2,x 3) < ε := hx
    rw [local_radius] at hlt
    exact hlt.trans hεHalf
  run_tac liftM (recordBoundary "EXACT_B906_GLOBAL_DENSITIES_AND_B903_CUTOFF")
  have hLocal (c : Bool) (x₀ : E4) (hx₀ : x₀ ∉ reg4) :
      ∃ (Wloc : Set E4) (φ : E4 → E4) (Nloc : E4 → Sphere) (Tloc : E4 → Form) (C : ℝ),
        IsOpen Wloc ∧ x₀ ∈ Wloc ∧ ContDiffOn ℝ ∞ φ Wloc ∧ 0 ≤ C ∧
        (∀ x ∈ Wloc, Nloc (φ x) = stereo c x ∧ rad (φ x) < Real.pi / 2 ∧
          ‖z5 (Nloc (φ x))‖ = Real.sin (rad (φ x))) ∧
        (∀ x ∈ Wloc ∩ reg4, ∀ i, ‖signed (Tloc (φ x)) i‖ ≤ C * rad (φ x)) ∧
        (∀ x ∈ Wloc ∩ reg4, ∀ v : Fin 3 → E4,
          Tg c x v = Tloc (φ x) (fun i => fderiv ℝ φ x (v i))) := by
    let i := stereo c x₀
    have hiReg : i ∉ regS := by
      intro h
      have hh : x₀ ∈ stereo c ⁻¹' regS := h
      rw [show stereo c ⁻¹' regS = reg4 from hRegStereo c] at hh
      exact hx₀ hh
    have hi : i ∈ Axis := axis_of_normal_zero i (not_not.mp hiReg)
    obtain ⟨c',y₀,r,hCenter₀,hr,hrHalf,hRegion,hWD,hRotate,hScale,hRadial⟩ := hAxisU i hi
    let Nloc : E4 → Sphere := N c'
    let Wbig : Set E4 := Metric.ball (emb y₀) r
    have hCenter : Nloc (emb y₀) = i := hCenter₀
    have hRegion' : U i = Nloc '' Wbig := hRegion
    have hBigD : Wbig ⊆ D := hWD
    have hN : ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ Nloc := (hCoordinates c').1
    have hNBig : MapsTo Nloc Wbig (U i) := by
      intro x hx
      rw [hRegion']
      exact ⟨x,hx,rfl⟩
    have hOn (x : E4) (hx : x ∈ Wbig) := (hCoordinates c').2.2.2.1 x (hBigD hx)
    have hBallOpen : IsOpen (Nloc ⁻¹' W ∩ {x | rad x < rflat}) :=
      (hWOpen.preimage hN.continuous).inter (isOpen_lt normal_continuous.norm continuous_const)
    have hBallCenter : emb y₀ ∈ Nloc ⁻¹' W ∩ {x | rad x < rflat} := by
      refine ⟨?_,?_⟩
      · change Nloc (emb y₀) ∈ W
        rw [hCenter]
        exact hWAxis hi
      · change rad (emb y₀) < rflat
        rw [center_regular_radius]
        exact hrflat
    obtain ⟨δ,hδ,hδInside⟩ := Metric.isOpen_iff.mp hBallOpen _ hBallCenter
    let ρ := min (r/2) (min (δ/2) 1)
    have hρ : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) zero_lt_one)
    have hρr : ρ < r := (min_le_left _ _).trans_lt (by linarith)
    have hρδ : ρ ≤ δ := (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    let Wball := Metric.ball (emb y₀) ρ
    let Up : Set E4 := Wball ∩ reg4
    let Down : Set E4 := quotient ν '' Up
    have hSmallBig : Wball ⊆ Wbig := Metric.ball_subset_ball hρr.le
    have hNInside (x : E4) (hx : x ∈ Wball) : Nloc x ∈ W ∧ rad x < rflat :=
      hδInside (Metric.ball_subset_ball hρδ hx)
    have hNReg (x : E4) (hx : x ∈ Wbig) : Nloc x ∈ regS ↔ x ∈ reg4 :=
      regular_of_tube (hSmallAmbient x (hBigD hx)) (hNativeNormal c' x)
    let Aup : OneForm := fun j x => Γ (s i) (Nloc x) (push Nloc x (basis j))
    let Adown : OneForm := read B Nloc i
    let AxisToBall : OneForm := fun j x => Aup j (emb (base x))
    have hAupSmooth (j : Fin 4) : ContDiffOn ℝ ∞ (Aup j) Wbig := by
      apply smooth_matrix
      intro l m
      exact ((hΓSmooth (U i) (s i) (hU i).1 (hU i).2.2.2.1 l m).comp
        (smooth_tangent_read Metric.isOpen_ball Nloc hN.contMDiffOn (basis j))
        (fun x hx => hNBig hx)).contDiffOn
    have hRadZero (x : E4) (hx : x ∈ Wbig) : ∑ j : Fin 4, radial x j • Aup j x = 0 := by
      have hh : Γ (s i) (Nloc x) (push Nloc x (radial x)) = 0 := hRadial x hx
      let Tform : E4 →L[ℝ] Mat := (gamma_clm A (s i) (Nloc x)).comp (mfderiv 𝓘(ℝ,E4) (𝓡 4) Nloc x)
      change ∑ j : Fin 4, (radial x) j • Tform (basis j) = 0
      calc
        _ = Tform (∑ j : Fin 4, (radial x) j • basis j) := by rw [map_sum]; simp
        _ = 0 := by rw [coordinate_expansion]; exact hh
    have hRotComm : EqOn (R ∘ Nloc) (Nloc ∘ rotate) Wbig := fun x hx => (hOn x hx).2.2.2.1
    have hAxisFormula :=
      (ConstantNativeDeckFramesReadTheActualAxisConnection.constant_native_deck_frames_read_the_actual_axis_connection
        E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport (U i) (s i)
        (hU i).1 (hU i).2.2.2.1 (hU i).2.2.2.2.1
        Nloc Wbig hN Metric.isOpen_ball hNBig hRotate hRotComm
        (fun x hx => (hU i).2.2.2.2.2 (Nloc x) (hNBig hx))).2.2.2
    have hDg (y : E2) (hy : emb y ∈ Wbig) (j : Fin 4) (hj : j = 0 ∨ j = 1) :
        Aup j (emb y) 0 1 = 0 ∧ Aup j (emb y) 1 0 = 0 := by
      have hB : emb (base (basis j)) = basis j := by
        change flatten (basis j) = _
        rw [flatten_basis,ite_eq_left (by rcases hj with rfl | rfl <;> decide)]
      have hy' : emb (base (emb y)) ∈ Wbig := by rwa [base_emb]
      obtain ⟨hEq,h01,h10,_⟩ := hAxisFormula (emb y) hy' (basis j)
      change _ = Γ (s i) (Nloc (emb (base (emb y)))) (push Nloc (emb (base (emb y))) (emb (base (basis j)))) at hEq
      rw [base_emb,hB] at hEq
      exact ⟨(congrArg (fun m : Mat => m 0 1) hEq).symm.trans h01,
        (congrArg (fun m : Mat => m 1 0) hEq).symm.trans h10⟩
    obtain ⟨hUpOpen,hDownOpen,hDownEq,hUpReg,_hRight,hAxisNormal,hAxisSmooth,hAxisDiag,_hQAxis,C,hC,hCBound⟩ :=
      OriginalRadialConnectionSuppliesItsRelativeCurvatureBounds.the_original_radial_connection_supplies_its_relative_curvature_bounds
        ν ell hPos hLt y₀ ρ r hρ hρr hρ1 Aup hAupSmooth hRadZero hDg
    have hDownIs : Down = Up := hDownEq
    have hUpIsOpen : IsOpen Up := hUpOpen
    have hDownMaps : MapsTo Nloc Down (V i ∩ regS) := by
      intro x hx
      have hu : x ∈ Up := hDownIs ▸ hx
      have hbig := hSmallBig hu.1
      have hV : V i = U i := hAxisV i hi
      exact ⟨hV.symm ▸ hNBig hbig,(hNReg x hbig).mpr hu.2⟩
    have hUpMaps : MapsTo Nloc Up (V i ∩ regS) := by
      rw [← hDownIs]
      exact hDownMaps
    run_tac liftM (recordBoundary "ACTUAL_RADIAL_FRAME_AND_B895_BOUNDS_IN_SAME_NATIVE_CHART")
    let G : E4 → Mat := fun x => Kill ell (z4 x)
    let k : Sphere → Mat := gauge ell
    have hKOn : EqOn (k ∘ Nloc) G Up := fun x hx =>
      local_gauge (hSmallAmbient x (hBigD (hSmallBig hx.1))) (hNativeNormal c' x) hx.2 ell
    have hKN (x : E4) (hx : x ∈ Up) : ContDiffAt ℝ ∞ (k ∘ Nloc) x := by
      have h : ContDiffOn ℝ ∞ (k ∘ Nloc) Up := by
        apply smooth_matrix
        intro l m x hx
        exact (((gauge_smooth ell (Nloc x) (hUpMaps hx).2 l m).comp x hN.contMDiffAt).contDiffAt).contDiffWithinAt
      exact (h x hx).contDiffAt (hUpIsOpen.mem_nhds hx)
    have hQGerm (x : E4) (hx : x ∈ Up) : q ∘ Nloc =ᶠ[𝓝 x] Nloc ∘ quotient ν := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hSmallBig hx.1)] with y hy
      exact (hOn y hy).2.2.1
    have hGaugeLaw (x : E4) (hx : x ∈ Up) (j : Fin 4) :
        Aup j x = G x *
          (∑ l : Fin 4, (fderiv ℝ (quotient ν) x (basis j)) l • Adown l (quotient ν x)) *
          (G x).conjTranspose - deriv j G x * (G x).conjTranspose := by
      have hNAt := hN.mdifferentiableAt (by simp) (x := x)
      have hqAt := ((hqSmooth (Nloc x) (hUpMaps hx).2).contMDiffAt (hRegOpen.mem_nhds (hUpMaps hx).2))
        |>.mdifferentiableAt (by simp)
      have hQAt := ((hQSmooth x hx.2).contDiffAt (regular_open.mem_nhds hx.2)).differentiableAt (by simp)
      have hTan := chain_to_chart hNAt (hN.mdifferentiableAt (by simp)) hqAt hQAt (hQGerm x hx) (basis j)
      have hQx : q (Nloc x) = Nloc (quotient ν x) := (hQGerm x hx).self_of_nhds
      have hDK : deriv j G x = Matrix.of (fun l m : Fin 2 =>
          (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun p => k p l m) (Nloc x) (push Nloc x (basis j)))) := by
        have hGerm : G =ᶠ[𝓝 x] k ∘ Nloc := by
          filter_upwards [hUpIsOpen.mem_nhds hx] with y hy using (hKOn hy).symm
        exact (DFunLike.congr_fun hGerm.fderiv_eq (basis j)).trans
          (matrix_derivative_read hNAt (fun a b => (gauge_smooth ell _ (hUpMaps hx).2 a b).mdifferentiableAt (by simp))
            ((hKN x hx).differentiableAt (by simp)) (basis j))
      have hsum : B i (q (Nloc x)) (mfderiv (𝓡 4) (𝓡 4) q (Nloc x) (push Nloc x (basis j))) =
          ∑ l : Fin 4, (fderiv ℝ (quotient ν) x (basis j)) l • Adown l (quotient ν x) := by
        have hc := congrArg₂ (fun (p : Sphere) (u : E4) => B i p u) hQx hTan
        refine hc.trans ?_
        let u := fderiv ℝ (quotient ν) x (basis j)
        let Cp : E4 →L[ℝ] Mat := (B i (Nloc (quotient ν x))).comp
          (mfderiv 𝓘(ℝ,E4) (𝓡 4) Nloc (quotient ν x))
        change Cp u = ∑ l : Fin 4, u l • Cp (basis l)
        calc
          Cp u = Cp (∑ l : Fin 4, u l • basis l) := congrArg Cp (coordinate_expansion u).symm
          _ = _ := by rw [map_sum]; simp
      have hInv := hBInverse i (Nloc x) ⟨hNBig (hSmallBig hx.1),(hUpMaps hx).2⟩ (push Nloc x (basis j))
      change Aup j x = k (Nloc x) * B i (q (Nloc x))
        (mfderiv (𝓡 4) (𝓡 4) q (Nloc x) (push Nloc x (basis j))) * (k (Nloc x)).conjTranspose -
        Matrix.of (fun l m : Fin 2 =>
          (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun p => k p l m) (Nloc x) (push Nloc x (basis j)))) *
          (k (Nloc x)).conjTranspose at hInv
      rw [← hDK,hsum,show k (Nloc x) = G x from hKOn hx] at hInv
      exact hInv
    have hARead (j : Fin 4) : ContDiffOn ℝ ∞ (Adown j) Down :=
      hReadB Down Nloc i hDownOpen hN.contMDiffOn hDownMaps j
    have hBf (j : Fin 4) : ContDiffOn ℝ ∞ (AxisToBall j) Down := by
      rw [hDownIs]
      exact (hAxisSmooth j).mono (fun x (hx : x ∈ Up) => hSmallBig hx.1)
    have hDiagDown (x : E4) (hx : x ∈ Down) (j : Fin 4) : ∃ v : Fin 2 → ℂ, AxisToBall j x = Matrix.diagonal v := by
      have hu : x ∈ Up := hDownIs ▸ hx
      exact hAxisDiag x (hSmallBig hu.1) j
    obtain ⟨Tloc,hTloc,_hTlocBasis,_hSmoothTloc,hTBounds,_hTdiv,_hFCurv⟩ :=
      OriginalRelativeFormSuppliesTheActualThinAxisStokesCoefficients.the_original_relative_form_supplies_the_actual_thin_axis_stokes_coefficients
        ν ell hPos hLt Up hUpIsOpen hUpReg hDownOpen Aup Adown AxisToBall
        (fun j => ⟨(hAupSmooth j).mono (fun x hx => hSmallBig hx.1),hARead j,hBf j⟩) hDiagDown hGaugeLaw
        C hC hCBound
    obtain ⟨C',hC',hTBound⟩ := hTBounds
    run_tac liftM (recordBoundary "SAME_B858_LOCAL_RELATIVE_FORM_FROM_ACTUAL_KILLING_DERIVATIVE")
    have hProject (y : E4) (hy : y ∈ Wbig) : projectAxis (Nloc y) = Nloc (emb (base y)) := by
      obtain ⟨hyT,hyEq⟩ := (hOn y hy).2.2.2.2
      exact (extendAxis_apply retract hyT).trans hyEq
    have hBetaChart (x : E4) (hx : x ∈ Up) (j : Fin 4) :
        β i (Nloc x) (push Nloc x (basis j)) = AxisToBall j x := by
      have hxBig := hSmallBig hx.1
      have hxV := (hUpMaps hx).1
      have hNAt : Nloc x ∈ T := ((hOn x hxBig).2.2.2.2).choose
      have hGerm : projectAxis ∘ Nloc =ᶠ[𝓝 x] Nloc ∘ flatten := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxBig] with y hy
        exact hProject y hy
      have hT := chain_to_chart (hN.mdifferentiableAt (by simp)) (hN.mdifferentiableAt (by simp))
        (hProjAt (Nloc x) hNAt) (flatten.differentiableAt (x := x)) hGerm (basis j)
      have hPull : β i (Nloc x) (push Nloc x (basis j)) =
          Γ (s i) (Nloc (flatten x)) (push Nloc (flatten x) (flatten (basis j))) := by
        refine (hBetaAxis i hi (Nloc x) ⟨(hNInside x hx.1).1,hxV⟩ _).trans ?_
        have hVec : (mfderiv (𝓡 4) (𝓡 4) projectAxis (Nloc x) (push Nloc x (basis j)) : E4) =
            (push Nloc (flatten x) (flatten (basis j)) : E4) := by
          rw [flatten.fderiv] at hT
          exact hT
        exact congrArg₂ (fun (p : Sphere) (w : E4) => Γ (s i) p w) (hProject x hxBig) hVec
      rw [hPull,flatten_basis]
      by_cases hj : j < 2
      · rw [ite_eq_left hj]
        rfl
      · have hFlatMem : emb (base x) ∈ Wbig := by
          rw [← scale_zero]
          exact hScale x hxBig 0 ⟨le_rfl,zero_le_one⟩
        have hZero : AxisToBall j x = 0 := by
          have hh := hAxisNormal (base x) hFlatMem
          fin_cases j
          · exact (hj (by decide)).elim
          · exact (hj (by decide)).elim
          · exact hh.1
          · exact hh.2
        rw [ite_eq_right hj,hZero]
        change gamma_clm A (s i) (Nloc (flatten x)) (push Nloc (flatten x) 0) = 0
        have hPushZero : push Nloc (flatten x) 0 = 0 :=
          ((mfderiv 𝓘(ℝ,E4) (𝓡 4) Nloc (flatten x)).comp
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (flatten x)).symm.toContinuousLinearMap)).map_zero
        rw [hPushZero,map_zero]
    have hEtaRead := hReadEta Nloc Up η hN hUpIsOpen
      (fun x hx => ⟨hx.2,hSmallAmbient x (hBigD (hSmallBig hx.1)),hNativeNormal c' x⟩) hη
    let Model : OneForm := fun j x => AxisToBall j x -
      (wℓ * ((star (z4 x) * z4 (basis j)).im / (rad x)^2)) • H
    have hModel (j : Fin 4) : EqOn (Model j) (read M Nloc i j) Up := by
      intro x hx
      have hηValue : η (Nloc x) (push Nloc x (basis j)) =
          cut (rad x) * (((-x 3) * (basis j) 2 + x 2 * (basis j) 3) / (x 2^2 + x 3^2)) :=
        (hEtaRead x hx).2 (basis j)
      rw [hFlat (rad x) (hNInside x hx.1).2.le,one_mul,← angular_read x (basis j)] at hηValue
      have hM := (hPreferred i hi (Nloc x) (hUpMaps hx).1 (push Nloc x (basis j))).2
      change read M Nloc i j x = β i (Nloc x) (push Nloc x (basis j)) -
        (wℓ * η (Nloc x) (push Nloc x (basis j))) • H at hM
      rw [hBetaChart x hx j,hηValue] at hM
      exact hM.symm
    have hMatch (x : E4) (hx : x ∈ Up) (v : Fin 3 → E4) :
        Tloc x v = rel₂ (read B Nloc i) (read M Nloc i) x v := by
      have hval : Tloc x v = rel₁ Adown Model x v := hTloc x v
      exact hval.trans (relate_chart_forms Adown Model (read M Nloc i) hUpIsOpen hModel x hx v)
    let Dst : Set E4 := stereo c ⁻¹' (Nloc '' D)
    let φ : E4 → E4 := P c' ∘ stereo c
    have hDst : IsOpen Dst := (hCoordinates c').2.1.preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
    have hφ : ContDiffOn ℝ ∞ φ Dst :=
      ((hCoordinates c').2.2.1.comp (S4StereographicMetric.sphereMap_smooth c ∞).contMDiffOn
        (fun _ hx => hx)).contDiffOn
    let Wloc : Set E4 := Dst ∩ φ ⁻¹' Wball
    have hWloc : IsOpen Wloc := hφ.continuousOn.isOpen_inter_preimage hDst Metric.isOpen_ball
    have hCenterD : emb y₀ ∈ D := hBigD (Metric.mem_ball_self hr)
    have hx₀D : x₀ ∈ Dst := ⟨emb y₀,hCenterD,hCenter⟩
    have hx₀W : x₀ ∈ Wloc := by
      refine ⟨hx₀D,?_⟩
      have hLeft : P c' (Nloc (emb y₀)) = emb y₀ := ((hCoordinates c').2.2.2.1 _ hCenterD).1
      change φ x₀ ∈ Wball
      have hφx : φ x₀ = emb y₀ := by
        change P c' i = emb y₀
        rw [← hCenter]
        exact hLeft
      rw [hφx]
      exact Metric.mem_ball_self hρ
    have hLocalRead (x : E4) (hx : x ∈ Wloc) : Nloc (φ x) = stereo c x :=
      ((hCoordinates c').2.2.2.2 (stereo c x) hx.1).2
    have hLocalRadius (x : E4) (hx : x ∈ Wloc) : rad (φ x) < Real.pi / 2 :=
      hSmallAmbient _ (hBigD (hSmallBig hx.2))
    have hφMaps (x : E4) (hx : x ∈ Wloc ∩ reg4) : φ x ∈ Up := by
      refine ⟨hx.1.2,?_⟩
      have hr : stereo c x ∈ regS := by
        change x ∈ stereo c ⁻¹' regS
        rw [show stereo c ⁻¹' regS = reg4 from hRegStereo c]
        exact hx.2
      exact (hNReg (φ x) (hSmallBig hx.1.2)).mp (hLocalRead x hx.1 ▸ hr)
    refine ⟨Wloc,φ,Nloc,Tloc,C',hWloc,hx₀W,hφ.mono inter_subset_left,hC',?_,?_,?_⟩
    · intro x hx
      exact ⟨hLocalRead x hx,hLocalRadius x hx,local_sine_radius (hLocalRadius x hx) (hNativeNormal c' (φ x))⟩
    · intro x hx j
      exact hTBound j (φ x) ((hDownIs.symm ▸ hφMaps x hx) : φ x ∈ Down)
    · intro x hx v
      let ψ : E4 → E4 := chartRead c ∘ Nloc
      have hψφ : EqOn (ψ ∘ φ) id Wloc := by
        intro y hy
        change chartRead c (Nloc (φ y)) = y
        rw [hLocalRead y hy,chart_right]
      have hRegPt : Nloc (φ x) ∈ regS := (hUpMaps (hφMaps x hx)).2
      have hψ : DifferentiableAt ℝ ψ (φ x) :=
        ((((hReadStereo c (Nloc (φ x)) hRegPt).2.2.2).comp (φ x) hN.contMDiffAt).contDiffAt)
          |>.differentiableAt (by simp)
      have hφAt : DifferentiableAt ℝ φ x :=
        ((hφ _ hx.1.1).contDiffAt (hDst.mem_nhds hx.1.1)).differentiableAt (by simp)
      let w : Fin 3 → E4 := fun j => fderiv ℝ φ x (v j)
      have hRight : (fun j : Fin 3 => fderiv ℝ ψ (φ x) (w j)) = v :=
        funext (fun j => fill_right_derivative hWloc hx.1 hφAt hψ hψφ (v j))
      have h := (hPhysical Up Nloc i c hUpIsOpen hN.contMDiffOn hUpMaps (φ x) (hφMaps x hx) w).1
      change rel₂ (read B Nloc i) (read M Nloc i) (φ x) w =
        Tg c (ψ (φ x)) (fun j => fderiv ℝ ψ (φ x) (w j)) at h
      rw [show ψ (φ x) = x from hψφ hx.1,hRight] at h
      exact ((hMatch (φ x) (hφMaps x hx) w).trans h).symm
  run_tac liftM (recordBoundary "EVERY_ACTUAL_STEREOGRAPHIC_AXIS_CENTER_HAS_THE_B907_INPUT")
  have hBound := OriginalTubeTransgressionBoundsTransferToStereographicBalls.original_tube_transgression_bounds_transfer_to_stereographic_balls
    Tg hZeroT (fun c j => (hSignedSmooth c j).continuousOn) hLocal
  exact ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,
    B,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap,
    W,B₀,a₀,hWOpen,hWAxis,hB₀Smooth,hB₀Read,hB₀Leibniz,hB₀Metric,
    hBetaSmooth,hBetaLie,hBetaOverlap,hBetaAxis,hLocalAxis,
    I,ε₀,χ,η,D₀,hI,hε₀,hε₀₁,hεLe,hCoverSmall,hχ,hχBound,hχOne,hχSupport,hη,hηZero,
    hPreferred,hFar,hMSmooth,hMLie,hMOverlap,
    Tg,fB,fM,hZeroT,hZeroF,hFSmoothB,hFSmoothM,hSignedSmooth,hBound,hStereo,hDiv,
    (fun c i x hx hp => (hGlobal c i x hx hp).2),
    (fun L₀ F₀ i c hopen hs hm x hx => (hPhysical L₀ F₀ i c hopen hs hm x hx 0).2)⟩

run_cmd recordBoundary "EXACT_ORIGINAL_RELATIVE_STOKES_INPUTS_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAngularModelHasItsActualRelativeStokesInputs
