import KnotHolonomy.ProofExecution20261113.OriginalNativeDeckTransportIntertwinesItsFrameConnection
import KnotHolonomy.ProofExecution20261113.OriginalKillingAtlasBuildsItsActualCoarseBundle
import KnotHolonomy.ProofExecution20261113.OriginalSU2ChartTransportPreservesTheConnectionLaws
import KnotHolonomy.ProofExecution20261113.OriginalAngularQuotientDescendsTheSameInvariantOneForm

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalKillingAtlasSuppliesItsActualRegularConnection

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B898:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d3149fb0f11b_B898_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B898" then
    IO.FS.withFile "B898_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Ambient := S4StereographicMetric.E5
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev Vec (p : Sphere) := TangentSpace (𝓡 4) p
private abbrev Tangent := TangentBundle (𝓡 4) Sphere
private abbrev ScalarSmooth (f : Sphere → ℂ) (p : Sphere) :=
  ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f p
private abbrev EntriesSmooth (f : Sphere → Mat) (p : Sphere) :=
  ∀ a b : Fin 2, ScalarSmooth (fun q => f q a b) p

private def z5 (x : Ambient) : ℂ := (x 3 : ℂ) + (x 4 : ℂ) * Complex.I
private def regular : Set Sphere := {p | z5 (p : Ambient) ≠ 0}
private def phase (ν : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))
private def phaseMatrix (ν ell : ℕ) : Mat :=
  Matrix.diagonal ![phase ν ^ (-(ell : ℤ)), phase ν ^ ell]
private def angle (ν : ℕ) : ℝ := 2 * Real.pi / (ν : ℝ)
private def killing (ell : ℕ) (z : ℂ) : Mat :=
  if z = 0 then 1 else Matrix.diagonal ![(z / (‖z‖ : ℂ)) ^ (-(ell : ℤ)), (z / (‖z‖ : ℂ)) ^ ell]
private def gauge (ell : ℕ) (p : Sphere) : Mat := killing ell (z5 (p : Ambient))

private theorem ambient_normal_rotation (θ : ℝ) (x : Ambient) :
    z5 (RoundS4CyclicGeometry.ambientRotate θ x) = Complex.exp ((θ : ℂ) * Complex.I) * z5 x := by
  change ((Real.cos θ * x 3 - Real.sin θ * x 4 : ℝ) : ℂ) +
    ((Real.sin θ * x 3 + Real.cos θ * x 4 : ℝ) : ℂ) * Complex.I =
      Complex.exp ((θ : ℂ) * Complex.I) * ((x 3 : ℂ) + (x 4 : ℂ) * Complex.I)
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  push_cast
  linear_combination -(Complex.sin (θ : ℂ) * (x 4 : ℂ)) * Complex.I_sq

private theorem generator_normal (ν : ℕ) (p : Sphere) :
    z5 (RoundS4CyclicGeometry.sphereRotate (angle ν) p : Ambient) = phase ν * z5 (p : Ambient) := by
  change z5 (RoundS4CyclicGeometry.ambientRotate (angle ν) (p : Ambient)) = _
  rw [ambient_normal_rotation]
  congr 2
  unfold angle
  push_cast
  ring

private theorem gauge_phase (ν ell : ℕ) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν) :
    (∀ z, killing ell z ∈ SU) ∧ ∀ p ∈ regular,
      gauge ell (RoundS4CyclicGeometry.sphereRotate (angle ν) p) = phaseMatrix ν ell * gauge ell p := by
  obtain ⟨_q,_hOpen,_hSurj,_hValue,_hNorm,_hFiber,hKill,_⟩ :=
    OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch.the_original_radius_preserving_killing_gauge_descends_its_actual_clutch.{0}
      ν ell hPos hLt PUnit
  refine ⟨fun z => (hKill z).1,?_⟩
  intro p hp
  change killing ell (z5 (RoundS4CyclicGeometry.sphereRotate (angle ν) p : Ambient)) = _
  rw [generator_normal]
  exact (hKill (z5 (p : Ambient))).2 hp

private theorem z5_contDiff : ContDiff ℝ ∞ z5 := by
  have h (i : Fin 5) : ContDiff ℝ ∞ (fun x : Ambient => x i) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp (h 3)).add
    ((Complex.ofRealCLM.contDiff.comp (h 4)).mul contDiff_const)

private theorem gauge_smooth (ell : ℕ) (p : Sphere) (hp : p ∈ regular) :
    EntriesSmooth (gauge ell) p := by
  intro a b
  let z : Sphere → ℂ := fun p => z5 (p : Ambient)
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
    simp only [gauge,killing,show z5 (q : Ambient) ≠ 0 from hq,ite_false,z]

local instance : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ := by
  constructor
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2)).contMDiff

private abbrev ScalarDiff (f : Sphere → ℂ) (p : Sphere) :=
  MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p

private abbrev scalarDerivative (f : Sphere → ℂ) (p : Sphere) (v : Vec p) : ℂ :=
  mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f p v

private abbrev matrixDerivative (f : Sphere → Mat) (p : Sphere) (v : Vec p) : Mat :=
  Matrix.of (fun a b : Fin 2 => scalarDerivative (fun q => f q a b) p v)

private theorem scalarDerivativeAdd {p : Sphere} {f g : Sphere → ℂ}
    (hf : ScalarDiff f p) (hg : ScalarDiff g p) (v : Vec p) :
    scalarDerivative (fun q => f q + g q) p v =
      scalarDerivative f p v + scalarDerivative g p v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.add hg.hasMFDerivAt).mfderiv v

private theorem scalarDerivativeSub {p : Sphere} {f g : Sphere → ℂ}
    (hf : ScalarDiff f p) (hg : ScalarDiff g p) (v : Vec p) :
    scalarDerivative (fun q => f q - g q) p v =
      scalarDerivative f p v - scalarDerivative g p v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.sub hg.hasMFDerivAt).mfderiv v

private theorem scalarDerivativeMul {p : Sphere} {f g : Sphere → ℂ}
    (hf : ScalarDiff f p) (hg : ScalarDiff g p) (v : Vec p) :
    scalarDerivative (fun q => f q * g q) p v =
      scalarDerivative f p v * g p + f p * scalarDerivative g p v := by
  have h := DFunLike.congr_fun (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv v
  change scalarDerivative (fun q => f q * g q) p v =
    f p * scalarDerivative g p v + g p * scalarDerivative f p v at h
  exact h.trans (by ring)

private theorem scalarConjugateAt {p : Sphere} {f : Sphere → ℂ}
    (hf : ScalarDiff f p) :
    HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => star (f q)) p
      (Complex.conjCLE.toContinuousLinearMap.comp (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f p)) := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hC : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C (f p) C :=
    C.hasFDerivAt.hasMFDerivAt
  exact hC.comp p hf.hasMFDerivAt

private theorem matrixDerivativeProduct {p : Sphere} {f g : Sphere → Mat}
    (hf : ∀ a b : Fin 2, ScalarDiff (fun q => f q a b) p)
    (hg : ∀ a b : Fin 2, ScalarDiff (fun q => g q a b) p) (v : Vec p) :
    matrixDerivative (fun q => f q * g q) p v =
      matrixDerivative f p v * g p + f p * matrixDerivative g p v := by
  apply Matrix.ext
  intro a b
  have hfun : (fun q => (f q * g q) a b) =
      fun q => f q a 0 * g q 0 b + f q a 1 * g q 1 b := by
    funext q
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
  change scalarDerivative (fun q => (f q * g q) a b) p v = _
  rw [hfun]
  have h₀ : ScalarDiff (fun q => f q a 0 * g q 0 b) p := (hf a 0).mul (hg 0 b)
  have h₁ : ScalarDiff (fun q => f q a 1 * g q 1 b) p := (hf a 1).mul (hg 1 b)
  have hd₀ := scalarDerivativeMul (hf a 0) (hg 0 b) v
  have hd₁ := scalarDerivativeMul (hf a 1) (hg 1 b) v
  refine (scalarDerivativeAdd h₀ h₁ v).trans ((congrArg₂ (· + ·) hd₀ hd₁).trans ?_)
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply]
  ring

private theorem matrixDerivativeAdjoint {p : Sphere} {f : Sphere → Mat}
    (hf : ∀ a b : Fin 2, ScalarDiff (fun q => f q a b) p) (v : Vec p) :
    matrixDerivative (fun q => (f q).conjTranspose) p v =
      (matrixDerivative f p v).conjTranspose := by
  apply Matrix.ext
  intro a b
  exact DFunLike.congr_fun (scalarConjugateAt (hf b a)).mfderiv v

private theorem matrixDerivativeCongr {p : Sphere} {f g : Sphere → Mat}
    (he : f =ᶠ[𝓝 p] g) (v : Vec p) : matrixDerivative f p v = matrixDerivative g p v := by
  apply Matrix.ext
  intro a b
  have he' : (fun q => f q a b) =ᶠ[𝓝 p] fun q => g q a b :=
    he.mono (fun q hq => congrArg (fun M : Mat => M a b) hq)
  exact DFunLike.congr_fun (he'.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ))) v

private theorem matrixDerivativeConstant (M : Mat) (p : Sphere) (v : Vec p) :
    matrixDerivative (fun _ => M) p v = 0 := by
  apply Matrix.ext
  intro a b
  change scalarDerivative (fun _ => M a b) p v = 0
  rw [scalarDerivative,mfderiv_const,_root_.zero_apply]
  rfl

run_cmd recordBoundary "ORIGINAL_REAL_MANIFOLD_MATRIX_DIFFERENTIAL"

private theorem unitaryLeft {M : Mat} (h : M ∈ SU) : M.conjTranspose * M = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp h).1

private theorem unitaryRight {M : Mat} (h : M ∈ SU) : M * M.conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp h).1

private theorem entries_product {f g : Sphere → Mat} {p : Sphere}
    (hf : EntriesSmooth f p) (hg : EntriesSmooth g p) :
    EntriesSmooth (fun q => f q * g q) p := by
  intro a b
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hf a 0).mul (hg 0 b)).add ((hf a 1).mul (hg 1 b))

private theorem entries_adjoint {f : Sphere → Mat} {p : Sphere}
    (hf : EntriesSmooth f p) : EntriesSmooth (fun q => (f q).conjTranspose) p := by
  intro a b
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp p (hf b a)

private theorem entries_diff {f : Sphere → Mat} {p : Sphere} (hf : EntriesSmooth f p) :
    ∀ a b : Fin 2, ScalarDiff (fun q => f q a b) p :=
  fun a b => (hf a b).mdifferentiableAt (by simp)

private theorem derivative_comp {f : Sphere → Mat} {r : Sphere → Sphere} {p : Sphere}
    (hf : EntriesSmooth f (r p)) (hr : MDifferentiableAt (𝓡 4) (𝓡 4) r p) (v : Vec p) :
    matrixDerivative (f ∘ r) p v =
      matrixDerivative f (r p) (mfderiv (𝓡 4) (𝓡 4) r p v) := by
  apply Matrix.ext
  intro a b
  exact mfderiv_comp_apply p (entries_diff hf a b) hr v

private theorem derivative_tangent_smooth {f : Sphere → ℂ} {O : Set Sphere}
    (hOpen : IsOpen O) (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ f O) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : Tangent => scalarDerivative f t.proj t.snd) ((fun t : Tangent => t.proj) ⁻¹' O) := by
  have hTan := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hOpen.uniqueMDiffOn
  have hSnd : ContMDiff 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : TangentBundle 𝓘(ℝ,ℂ) ℂ => t.snd) :=
    contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ,ℂ)
  apply (hSnd.comp_contMDiffOn hTan).congr
  intro t ht
  change scalarDerivative f t.proj t.snd = mfderivWithin (𝓡 4) 𝓘(ℝ,ℂ) f O t.proj t.snd
  rw [mfderivWithin_of_mem_nhds (hOpen.mem_nhds ht)]

run_cmd recordBoundary "REAL_MATRIX_DERIVATIVES_AND_SMOOTH_TANGENT_EVALUATION"


private abbrev C2 := ASDSectors.SU2Model
private abbrev Native := ASDSectors.NativeSU2Bundle.{u} Sphere
private abbrev Section (E : Native) := (p : Sphere) → E.Fiber p
private abbrev Frame (E : Native) := Fin 2 → Section E
private abbrev Connection (E : Native) := CovariantDerivative (𝓡 4) C2 E.Fiber
private abbrev SmoothSection (E : Native) (σ : Section E) :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,C2)) ∞ (fun p => Bundle.TotalSpace.mk' C2 p (σ p))
private abbrev SmoothFrame (E : Native) (O : Set Sphere) (s : Frame E) :=
  ∀ a : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,C2)) ∞
    (fun p => Bundle.TotalSpace.mk' C2 p (s a p)) O
private abbrev UnitaryFrame (E : Native) (O : Set Sphere) (s : Frame E) :=
  ∀ p ∈ O, Orthonormal ℂ (fun a : Fin 2 => s a p) ∧ E.determinant p (fun a : Fin 2 => s a p) = 1 ∧
    ∀ w : E.Fiber p, (∑ a : Fin 2, inner ℂ (s a p) w • s a p) = w
private abbrev coeff {E : Native} (A : Connection E) (s : Frame E) (p : Sphere) (v : Vec p) : Mat :=
  Matrix.of (fun a b : Fin 2 => inner ℂ (s a p) (A (s b) p v))

private theorem global_section_germ (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    (O : Set Sphere) (hO : IsOpen O) (s : Section E)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun q => Bundle.TotalSpace.mk' C2 q (s q)) O)
    (p : Sphere) (hp : p ∈ O) :
    ∃ σ : Section E, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun q => Bundle.TotalSpace.mk' C2 q (σ q)) ∧ (∀ᶠ q in 𝓝 p, σ q = s q) := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
    (hO.mem_nhds hp)
  let σ : Section E := fun q => χ q • s q
  refine ⟨σ, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ tsupport χ
    · exact χ.contMDiffAt.smul_section (hs.contMDiffAt (hO.mem_nhds (hχ hq)))
    · have hzero : ∀ᶠ x in 𝓝 q, χ x = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with x hx
        have hn : x ∉ support χ := fun h => hx (subset_closure h)
        simpa [Function.mem_support] using hn
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := C2)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with x hx
      simp [σ,hx,Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with q hq
    simp [σ,hq]

private theorem trace_determinant_update {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (det : V [⋀^Fin 2]→L[ℂ] ℂ) (s : Fin 2 → V) (hDet : det s = 1) (w : V)
    (hRep : (∑ j : Fin 2, inner ℂ (s j) w • s j) = w) (i : Fin 2) :
    det (Function.update s i w) = inner ℂ (s i) w := by
  have hUpdate (j : Fin 2) : det (Function.update s i (s j)) = if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j
      simpa [Function.update_eq_self] using hDet
    · have hValues : (Function.update s i (s j)) i = (Function.update s i (s j)) j := by
        simp [h]
      rw [ite_eq_right h]
      exact det.map_eq_zero_of_eq _ hValues (Ne.symm h)
  have hRep' : inner ℂ (s 0) w • s 0 + inner ℂ (s 1) w • s 1 = w := by
    simpa only [Fin.sum_univ_two] using hRep
  conv_lhs => rw [← hRep']
  rw [det.map_update_add,det.map_update_smul,det.map_update_smul,hUpdate,hUpdate]
  fin_cases i <;> simp

private theorem vector_derivative_zero_of_constant_germ {p : Sphere} {f : Sphere → ℂ} {c : ℂ}
    (h : f =ᶠ[𝓝 p] fun _ => c) : mvfderiv (𝓡 4) f p = 0 := by
  have h0 : mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f p = 0 := by
    rw [h.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℂ)),mfderiv_const,ContinuousLinearMap.comp_zero]
  rw [mvfderiv,h0,ContinuousLinearMap.comp_zero]

private theorem original_coeff_lie (E : Native) (A : Connection E)
    (hHerm : ∀ r t : Section E, SmoothSection E r → SmoothSection E t →
      ∀ (p : Sphere) (v : Vec p),
        mvfderiv (𝓡 4) (fun q => inner ℂ (r q) (t q)) p v =
          inner ℂ (A r p v) (t p) + inner ℂ (r p) (A t p v))
    (hDet : ∀ r t : Section E, SmoothSection E r → SmoothSection E t →
      ∀ (p : Sphere) (v : Vec p),
        mvfderiv (𝓡 4) (fun q => E.determinant q ![r q,t q]) p v =
          E.determinant p ![A r p v,t p] + E.determinant p ![r p,A t p v])
    (O : Set Sphere) (s : Frame E) (hOpen : IsOpen O) (hs : SmoothFrame E O s)
    (hu : UnitaryFrame E O s) (p : Sphere) (hp : p ∈ O) (v : Vec p) :
    (coeff A s p v).conjTranspose = -(coeff A s p v) ∧ Matrix.trace (coeff A s p v) = 0 := by
  have hExists (a : Fin 2) := global_section_germ E O hOpen (s a) (hs a) p hp
  choose σ hσ hGerm using hExists
  have hValue (a : Fin 2) : σ a p = s a p := (hGerm a).self_of_nhds
  have hAeq (a : Fin 2) : A (σ a) p = A (s a) p := by
    apply A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hσ a).contMDiffAt.mdifferentiableAt (by simp))
      (((hs a).contMDiffAt (hOpen.mem_nhds hp)).mdifferentiableAt (by simp)) univ_mem
    exact hGerm a
  constructor
  · apply Matrix.ext
    intro a b
    have hConstGerm : (fun q => inner ℂ (σ a q) (σ b q)) =ᶠ[𝓝 p]
        fun _ => if a = b then (1 : ℂ) else 0 := by
      filter_upwards [hGerm a,hGerm b,hOpen.mem_nhds hp] with q ha hb hq
      rw [ha,hb]
      exact (orthonormal_iff_ite.mp (hu q hq).1) a b
    have h := hHerm (σ a) (σ b) (hσ a) (hσ b) p v
    rw [vector_derivative_zero_of_constant_germ hConstGerm,_root_.zero_apply,
      hValue a,hValue b,hAeq a,hAeq b] at h
    change star (inner ℂ (s b p) (A (s a) p v)) = -inner ℂ (s a p) (A (s b) p v)
    calc
      star (inner ℂ (s b p) (A (s a) p v)) = inner ℂ (A (s a) p v) (s b p) := inner_conj_symm _ _
      _ = -inner ℂ (s a p) (A (s b) p v) := eq_neg_of_add_eq_zero_left h.symm
  · have hFrame (q : Sphere) : (![s 0 q,s 1 q] : Fin 2 → E.Fiber q) = fun a => s a q := by
      funext a
      fin_cases a <;> rfl
    have hConstGerm : (fun q => E.determinant q ![σ 0 q,σ 1 q]) =ᶠ[𝓝 p] fun _ => (1 : ℂ) := by
      filter_upwards [hGerm 0,hGerm 1,hOpen.mem_nhds hp] with q ha hb hq
      rw [ha,hb,hFrame]
      exact (hu q hq).2.1
    have h := hDet (σ 0) (σ 1) (hσ 0) (hσ 1) p v
    rw [vector_derivative_zero_of_constant_germ hConstGerm,_root_.zero_apply,
      hValue,hValue,hAeq,hAeq] at h
    have hL : (![A (s 0) p v,s 1 p] : Fin 2 → E.Fiber p) =
        Function.update (fun a => s a p) 0 (A (s 0) p v) := by
      funext a
      fin_cases a <;> simp [Function.update]
    have hR : (![s 0 p,A (s 1) p v] : Fin 2 → E.Fiber p) =
        Function.update (fun a => s a p) 1 (A (s 1) p v) := by
      funext a
      fin_cases a <;> simp [Function.update]
    rw [hL,hR,trace_determinant_update _ _ (hu p hp).2.1 _ ((hu p hp).2.2 _) 0,
      trace_determinant_update _ _ (hu p hp).2.1 _ ((hu p hp).2.2 _) 1] at h
    rw [Matrix.trace_fin_two]
    exact h.symm

run_cmd recordBoundary "ORIGINAL_HERMITIAN_AND_DETERMINANT_LAWS_GIVE_SU2"

private theorem gauge_lie (ell : ℕ) (hK : ∀ z, killing ell z ∈ SU)
    (hOpen : IsOpen regular) (p : Sphere) (hp : p ∈ regular) (v : Vec p) (A : Mat)
    (hA₁ : A.conjTranspose = -A) (hA₂ : Matrix.trace A = 0) :
    (((gauge ell p).conjTranspose * (A * gauge ell p + matrixDerivative (gauge ell) p v))).conjTranspose =
      -((gauge ell p).conjTranspose * (A * gauge ell p + matrixDerivative (gauge ell) p v)) ∧
    Matrix.trace ((gauge ell p).conjTranspose * (A * gauge ell p + matrixDerivative (gauge ell) p v)) = 0 := by
  let U : Bool → Set Sphere := fun b => if b then regular else univ
  let f : Bool → Sphere → SU := fun b x =>
    if b then ⟨gauge ell x,hK _⟩ else 1
  let g : Bool → Bool → Sphere → Mat := fun i j x => ((f j x * (f i x)⁻¹ : SU) : Mat)
  have hf₀ (x : Sphere) : f false x = 1 := rfl
  have hf₁ (x : Sphere) : f true x = ⟨gauge ell x,hK _⟩ := rfl
  have hg₀₁ (x : Sphere) : g false true x = gauge ell x := by simp [g,hf₀,hf₁]
  have hg₁₀ (x : Sphere) : g true false x = (gauge ell x).conjTranspose := by
    simp only [g,hf₀,hf₁,one_mul]
    rfl
  have hgId (i : Bool) (x : Sphere) : g i i x = 1 := by
    change ((f i x * (f i x)⁻¹ : SU) : Mat) = 1
    rw [mul_inv_cancel] 
    rfl
  have hgMul (i j l : Bool) (x : Sphere) : g j l x * g i j x = g i l x := by
    change ((f l x * (f j x)⁻¹ * (f j x * (f i x)⁻¹) : SU) : Mat) = _
    simp only [g,mul_assoc,inv_mul_cancel_left]
  have hU (b : Bool) : IsOpen (U b) := by
    cases b
    · exact isOpen_univ
    · exact hOpen
  have hgSmooth (i j : Bool) (a b : Fin 2) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun x => g i j x a b) (U i ∩ U j) := by
    cases i <;> cases j
    · simp only [hgId]
      exact contMDiffOn_const
    · intro x hx
      simp only [hg₀₁]
      exact (gauge_smooth ell x (show x ∈ regular from hx.2) a b).contMDiffWithinAt
    · intro x hx
      simp only [hg₁₀]
      exact (entries_adjoint (gauge_smooth ell x (show x ∈ regular from hx.1)) a b).contMDiffWithinAt
    · simp only [hgId]
      exact contMDiffOn_const
  have hLie :=
    (OriginalSU2ChartTransportPreservesTheConnectionLaws.the_original_SU2_chart_transport_preserves_the_connection_laws.{0}
      Bool U g hU (fun x => ⟨false,Set.mem_univ x⟩) hgSmooth (fun i j x _ => (f j x * (f i x)⁻¹).property)
      (fun i x _ => hgId i x) (fun i j l x _ _ _ => hgMul i j l x)).2.2.2
      false true p ⟨Set.mem_univ p,hp⟩ v A hA₁ hA₂
  have hGerm : (fun x => g false true x) = gauge ell := funext hg₀₁
  have hDer : matrixDerivative (fun x => g false true x) p v =
      matrixDerivative (gauge ell) p v := congrArg (fun l => matrixDerivative l p v) hGerm
  change (((g true false p) * (A * g false true p + matrixDerivative (fun x => g false true x) p v))).conjTranspose =
      -(g true false p * (A * g false true p + matrixDerivative (fun x => g false true x) p v)) ∧
    Matrix.trace (g true false p * (A * g false true p + matrixDerivative (fun x => g false true x) p v)) = 0 at hLie
  rw [hg₀₁,hg₁₀,hDer] at hLie
  exact hLie

private def correctedForm {p : Sphere} (k : Mat)
    (G D : Fin 2 → Fin 2 → Vec p →L[ℝ] ℂ) : Vec p →L[ℝ] Mat :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
    ∑ i : Fin 2, (k.conjTranspose a i) • ((∑ j : Fin 2, (k j b) • G i j) + D i b)

private theorem correctedForm_value {p : Sphere} (k : Mat)
    (G D : Fin 2 → Fin 2 → Vec p →L[ℝ] ℂ) (v : Vec p) :
    correctedForm k G D v =
      k.conjTranspose * (Matrix.of (fun i j => G i j v) * k + Matrix.of (fun i j => D i j v)) := by
  apply Matrix.ext
  intro a b
  change (∑ i : Fin 2, k.conjTranspose a i • ((∑ j : Fin 2, (k j b) • G i j) + D i b)) v = _
  simp only [sum_apply,smul_apply,add_apply,Matrix.mul_apply,Matrix.add_apply,Matrix.of_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h : (∑ j : Fin 2, k j b * G i j v) = ∑ j : Fin 2, G i j v * k j b := by
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [h]

private abbrev coeffCLM {E : Native} (A : Connection E) (s : Frame E) (p : Sphere) (a b : Fin 2) :
    Vec p →L[ℝ] ℂ :=
  ((innerSL ℂ (s a p)).restrictScalars ℝ).comp (A (s b) p)

private def form {E : Native} (A : Connection E) (s : Frame E) (k : Sphere → Mat) (p : Sphere) :
    Vec p →L[ℝ] Mat :=
  correctedForm (k p) (coeffCLM A s p)
    (fun i j => mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun q => k q i j) p)

private theorem form_value {E : Native} (A : Connection E) (s : Frame E) (k : Sphere → Mat)
    (p : Sphere) (v : Vec p) :
    form A s k p v = (k p).conjTranspose * (coeff A s p v * k p + matrixDerivative k p v) :=
  correctedForm_value _ _ _ _

private theorem form_smooth {E : Native} (A : Connection E) (s : Frame E) (k : Sphere → Mat)
    (O : Set Sphere) (hO : IsOpen O) (hk : ∀ p ∈ O, EntriesSmooth k p)
    (hΓ : ∀ a b : Fin 2, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : Tangent => coeff A s t.proj t.snd a b) ((fun t : Tangent => t.proj) ⁻¹' O)) :
    ∀ a b : Fin 2, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : Tangent => form A s k t.proj t.snd a b) ((fun t : Tangent => t.proj) ⁻¹' O) := by
  have hDer (a b : Fin 2) := derivative_tangent_smooth hO (f := fun x => k x a b)
    (fun x hx => (hk x hx a b).contMDiffWithinAt)
  have hK (a b : Fin 2) : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : Tangent => k t.proj a b) ((fun t : Tangent => t.proj) ⁻¹' O) := by
    intro t ht
    exact ((hk t.proj ht a b).comp t (Bundle.contMDiff_proj (TangentSpace (𝓡 4))).contMDiffAt).contMDiffWithinAt
  have hAdj (a b : Fin 2) : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : Tangent => (k t.proj).conjTranspose a b) ((fun t : Tangent => t.proj) ⁻¹' O) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn (hK b a)
  intro a b
  simp only [form_value,Matrix.mul_apply,Matrix.add_apply,Matrix.of_apply,Fin.sum_univ_two]
  exact ((hAdj a 0).mul ((((hΓ 0 0).mul (hK 0 b)).add ((hΓ 0 1).mul (hK 1 b))).add (hDer 0 b))).add
    ((hAdj a 1).mul ((((hΓ 1 0).mul (hK 0 b)).add ((hΓ 1 1).mul (hK 1 b))).add (hDer 1 b)))

run_cmd recordBoundary "ACTUAL_KILLING_FORM_REAL_CLM_SMOOTH_AND_LIE"

private theorem gauge_equivariance_algebra (k t A A' D : Mat)
    (ht : t ∈ SU) (hA : A' * t = t * A) :
    (t * k).conjTranspose * (A' * (t * k) + t * D) = k.conjTranspose * (A * k + D) := by
  rw [Matrix.conjTranspose_mul,← mul_assoc A' t k,hA,mul_assoc t A k,← mul_add,
    mul_assoc k.conjTranspose,← mul_assoc t.conjTranspose t,unitaryLeft ht,one_mul]

private theorem gauge_invert_algebra (k A D : Mat) (hk : k ∈ SU) :
    k * (k.conjTranspose * (A*k + D)) * k.conjTranspose - D*k.conjTranspose = A := by
  rw [← mul_assoc k k.conjTranspose,unitaryRight hk,one_mul,add_mul,
    mul_assoc A,unitaryRight hk,mul_one,add_sub_cancel_right]

private theorem overlap_algebra (k h g A B D Dh : Mat)
    (hk : k*h = 1) (hDiff : Dh*k + h*D = 0) :
    (Dh*g+h*(g*A-B*g))*k + (h*g)*D =
       (h*g*k)*(h*(A*k+D)) - (h*(B*k+D))*(h*g*k) := by
  have hDh : Dh = -(h*D*h) := by
    calc
      Dh = (Dh*k)*h := by rw [mul_assoc,hk,mul_one]
      _ = -(h*D*h) := by rw [eq_neg_of_add_eq_zero_left hDiff,neg_mul]
  have hOne : (h*g*k)*(h*(A*k+D)) = h*g*(A*k+D) := by
    calc
      _ = h*g*(k*h)*(A*k+D) := by noncomm_ring
      _ = _ := by rw [hk,mul_one]
  have hTwo : (h*(B*k+D))*(h*g*k) = h*B*g*k + h*D*h*g*k := by
    calc
      _ = h*B*(k*h)*g*k + h*D*h*g*k := by noncomm_ring
      _ = _ := by rw [hk,mul_one]
  rw [hDh,hOne,hTwo]
  noncomm_ring

private theorem gauge_change_derivative {k g : Sphere → Mat} {p : Sphere}
    (hk : EntriesSmooth k p) (hg : EntriesSmooth g p)
    (hUnitary : ∀ᶠ x in 𝓝 p, k x ∈ SU)
    (v : Vec p) (A B : Mat)
    (hΓ : matrixDerivative g p v = g p * A - B * g p) :
    matrixDerivative (fun x => (k x).conjTranspose * g x * k x) p v =
      ((k p).conjTranspose * g p * k p) * ((k p).conjTranspose * (A * k p + matrixDerivative k p v)) -
        ((k p).conjTranspose * (B * k p + matrixDerivative k p v)) * ((k p).conjTranspose * g p * k p) := by
  have hs := entries_adjoint hk
  have hGerm : (fun x => (k x).conjTranspose * k x) =ᶠ[𝓝 p] fun _ => (1 : Mat) :=
    hUnitary.mono (fun _ hx => unitaryLeft hx)
  have hZero := (matrixDerivativeCongr hGerm v).trans (matrixDerivativeConstant 1 p v)
  rw [matrixDerivativeProduct (entries_diff hs) (entries_diff hk)] at hZero
  rw [matrixDerivativeProduct (entries_diff (entries_product hs hg)) (entries_diff hk),
    matrixDerivativeProduct (entries_diff hs) (entries_diff hg),hΓ]
  exact overlap_algebra _ _ _ _ _ _ _ (unitaryRight hUnitary.self_of_nhds) hZero

run_cmd recordBoundary "LITERAL_UPSTAIRS_DIFFERENTIATED_OVERLAP_WITH_ORIGINAL_SIGN"


set_option linter.unusedTactic false in
theorem the_original_killing_atlas_supplies_its_actual_regular_connection :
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
          ∀ i j p, p ∈ (V i ∩ V j) ∩ O → ∀ v : Vec p,
            Matrix.of (fun a b : Fin 2 =>
              (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g0 i j x a b) p v)) =
              g0 i j p * B i p v - B j p v * g0 i j p := by
  intro E A hA S₀ F₀ E4₀ K₀ Vec₀ Sect₀ Smooth₀ hC hHerm hDet ν ell hPos hLt θ R rotate
    lift hLiftDet hTransport Γ push E2₀ Axis τ emb radial scale d hSpec E5₀ normalRead radius
    normal basePart T z5₀ z4₀ power₀ Q base Sector one next L hLDet hLSmooth hLOne hLStep
  obtain ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown⟩ :=
    OriginalKillingAtlasBuildsItsActualCoarseBundle.the_original_killing_atlas_builds_its_actual_coarse_bundle
      E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec L hLDet hLSmooth hLOne hLStep
  let g : Sphere → Sphere → Sphere → Mat :=
    fun i j p => Matrix.of (fun a b : Fin 2 => inner ℂ (s j a p) (s i b p))
  let V : Sphere → Set Sphere := fun i => q '' U i
  let k : Sphere → Mat := gauge ell
  let a : Sphere → (p : Sphere) → Vec p →L[ℝ] Mat := fun i => form A (s i) k
  have hUpper (i : Sphere) : IsOpen (U i) := (hU i).1
  have hUnit (i : Sphere) : UnitaryFrame E (U i) (s i) := (hU i).2.2.2.2.1
  have hSmooth (i : Sphere) : SmoothFrame E (U i) (s i) := (hU i).2.2.2.1
  have hSat (i : Sphere) (p : Sphere) (hp : p ∈ U i) (x : Sphere) (h : q p = q x) :
      x ∈ U i := (hU i).2.2.1 p hp x h
  obtain ⟨hRegOpen,hRegular,_hChartRead,hQSmooth,_hInverses⟩ :=
    OriginalSphereAngularQuotientHasNativeRegularLocalInverses.the_original_sphere_angular_quotient_has_native_regular_local_inverses
      ν ell hPos hLt q hQVals
  have hQAt (p : Sphere) (hp : p ∈ regular) : MDifferentiableAt (𝓡 4) (𝓡 4) q p :=
    ((hQSmooth p hp).contMDiffAt (hRegOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  obtain ⟨hLocalGamma,hLocalOverlap,_⟩ :=
    OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
      E A hA hC
  obtain ⟨hKill,hGaugeR⟩ := gauge_phase ν ell hPos hLt
  have hK (p : Sphere) : k p ∈ SU := hKill _
  have hGauge (p : Sphere) (hp : p ∈ regular) : k (R p) = τ * k p := hGaugeR p hp
  have hKAt (p : Sphere) (hp : p ∈ regular) : EntriesSmooth k p := gauge_smooth ell p hp
  have hOp (i : Sphere) : IsOpen (U i ∩ regular) := (hUpper i).inter hRegOpen
  have haSmooth (i : Sphere) :
      ∀ α β : Fin 2, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
        (fun t : Tangent => a i t.proj t.snd α β) ((fun t : Tangent => t.proj) ⁻¹' (U i ∩ regular)) :=
    form_smooth A (s i) k _ (hOp i) (fun p hp => hKAt p hp.2) (fun α β =>
      (hLocalGamma (U i) (s i) (hUpper i) (hSmooth i) α β).mono
        (preimage_mono inter_subset_left))
  have haLie (i p : Sphere) (hp : p ∈ U i ∩ regular) (v : Vec p) :
      (a i p v).conjTranspose = -(a i p v) ∧ Matrix.trace (a i p v) = 0 := by
    have hΓ := original_coeff_lie E A hHerm hDet (U i) (s i) (hUpper i) (hSmooth i) (hUnit i) p hp.1 v
    change (form A (s i) k p v).conjTranspose = -(form A (s i) k p v) ∧ Matrix.trace (form A (s i) k p v) = 0
    simpa only [form_value] using
      gauge_lie ell hKill hRegOpen p hp.2 v (coeff A (s i) p v) hΓ.1 hΓ.2
  run_tac liftM (recordBoundary "SAME_B890_BUNDLE_AND_NATIVE_GAUGE_CORRECTED_FORMS")
  let Rn : ℕ → Sphere → Sphere := fun j => RoundS4CyclicGeometry.sphereRotate ((j : ℝ) * θ)
  have hν : 1 < ν := by omega
  have hRone : Rn 1 = R := by
    change RoundS4CyclicGeometry.sphereRotate (((1 : ℕ) : ℝ) * θ) = RoundS4CyclicGeometry.sphereRotate θ
    rw [Nat.cast_one,one_mul]
  have hOrbit (j : ℕ) (hj : j < ν) (p : Sphere) : q p = q (Rn j p) :=
    (hFiber p (Rn j p)).mpr ⟨j,hj,rfl⟩
  have hRot (j : ℕ) (hj : j < ν) (i p : Sphere) (hp : p ∈ U i ∩ regular) :
      Rn j p ∈ U i ∩ regular := by
    exact ⟨hSat i p hp.1 _ (hOrbit j hj p),
      (hRegular (Rn j p)).mp (hOrbit j hj p ▸ (hRegular p).mpr hp.2)⟩
  have hRSmooth : ContMDiff (𝓡 4) (𝓡 4) ∞ R := RoundS4CyclicGeometry.sphereRotate_smooth θ
  have hOrbitR (p : Sphere) : q p = q (R p) := by
    have h := hOrbit 1 hν p
    rw [hRone] at h
    exact h
  have hGen (i p : Sphere) (hp : p ∈ U i ∩ regular) (v : Vec p) :
      a i (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = a i p v := by
    have hp' : R p ∈ U i := hSat i p hp.1 _ (hOrbitR p)
    have hpReg : R p ∈ regular := (hRegular (R p)).mp (hOrbitR p ▸ (hRegular p).mpr hp.2)
    let w := mfderiv (𝓡 4) (𝓡 4) R p v
    let deck : Sphere → Mat := fun x =>
      Matrix.of (fun b c : Fin 2 => inner ℂ (s i b (R x)) (lift x (s i c x)))
    have hDeck (x : Sphere) (hx : x ∈ U i) : deck x = τ := (hU i).2.2.2.2.2 x hx
    have hDeckGerm : deck =ᶠ[𝓝 p] fun _ => τ := by
      filter_upwards [(hUpper i).mem_nhds hp.1] with x hx
      exact hDeck x hx
    have hdDeck := (matrixDerivativeCongr hDeckGerm v).trans (matrixDerivativeConstant τ p v)
    have hNative :=
      (OriginalNativeDeckTransportIntertwinesItsFrameConnection.the_original_native_deck_transport_intertwines_its_frame_connection
        E A hA hC θ lift hLiftDet hTransport (U i) (s i) (hUpper i) (hSmooth i) (hUnit i)).2 p ⟨hp.1,hp'⟩
    have hτ : τ ∈ SU := hDeck p hp.1 ▸ (show deck p ∈ SU from hNative.1)
    have hΓ : coeff A (s i) (R p) w * τ = τ * coeff A (s i) p v := by
      have h : coeff A (s i) (R p) w * deck p + matrixDerivative deck p v =
          deck p * coeff A (s i) p v := hNative.2 v
      rw [hDeck p hp.1,hdDeck,add_zero] at h
      exact h
    have hKGerm : k ∘ R =ᶠ[𝓝 p] fun x => τ * k x := by
      filter_upwards [hRegOpen.mem_nhds hp.2] with x hx
      exact hGauge x hx
    have hdK : matrixDerivative k (R p) w = τ * matrixDerivative k p v := by
      calc
        _ = matrixDerivative (k ∘ R) p v :=
          (derivative_comp (hKAt (R p) hpReg) (hRSmooth.mdifferentiableAt (by simp)) v).symm
        _ = matrixDerivative (fun x => τ * k x) p v := matrixDerivativeCongr hKGerm v
        _ = _ := by
          have hc : ∀ a b : Fin 2, ScalarDiff (fun _ => τ a b) p := fun _ _ => mdifferentiableAt_const
          rw [matrixDerivativeProduct (f := fun _ => τ) (g := k) hc (entries_diff (hKAt p hp.2)),
            matrixDerivativeConstant τ,zero_mul,zero_add]
    change form A (s i) k (R p) w = form A (s i) k p v
    rw [form_value,form_value,hdK,hGauge p hp.2]
    exact gauge_equivariance_algebra _ _ _ _ _ hτ hΓ
  have hInvariant (i p : Sphere) (hp : p ∈ U i ∩ regular) (j : ℕ) (hj : j < ν) (v : Vec p) :
      a i (Rn j p) (mfderiv (𝓡 4) (𝓡 4) (Rn j) p v) = a i p v := by
    induction j with
    | zero =>
      have hz : Rn 0 = id := by
        funext x
        change RoundS4CyclicGeometry.sphereRotate (((0 : ℕ) : ℝ) * θ) x = x
        rw [Nat.cast_zero,zero_mul,RoundS4CyclicGeometry.sphereRotate_zero]
      rw [hz,mfderiv_id]
      rfl
    | succ j ih =>
      have hComp : Rn (j+1) = R ∘ Rn j := by
        funext x
        change RoundS4CyclicGeometry.sphereRotate ((↑(j+1) : ℝ) * θ) x =
          RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate ((j : ℝ) * θ) x)
        rw [RoundS4CyclicGeometry.sphereRotate_add,Nat.cast_add,Nat.cast_one]
        congr 1
        ring
      have hRnAt : MDifferentiableAt (𝓡 4) (𝓡 4) (Rn j) p :=
        (RoundS4CyclicGeometry.sphereRotate_smooth ((j : ℝ) * θ)).mdifferentiableAt (by simp)
      rw [hComp,mfderiv_comp_apply p (hRSmooth.mdifferentiableAt (by simp)) hRnAt]
      exact (hGen i (Rn j p) (hRot j (by omega) i p hp) _).trans (ih (by omega))
  run_tac liftM (recordBoundary "B873_CONSTANT_NATIVE_DECK_AND_CHAIN_RULE_GIVE_INVARIANCE")
  have hExactImage (i : Sphere) : q '' (U i ∩ regular) = V i ∩ regular := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp.1,rfl⟩,(hRegular p).mpr hp.2⟩
    · rintro ⟨⟨p,hp,rfl⟩,hy⟩
      exact ⟨p,⟨hp,(hRegular p).mp hy⟩,rfl⟩
  have hDescend (i : Sphere) :=
    OriginalAngularQuotientDescendsTheSameInvariantOneForm.the_original_angular_quotient_descends_the_same_invariant_one_form
      ν ell hPos hLt q hOpenQ hQVals hFiber (U i) (hUpper i) (hSat i) (a i) (haSmooth i) (hInvariant i)
  choose B hBOpen hBSmooth hBPull hBTangent hBUnique using hDescend
  have hCoarseSmooth (i : Sphere) (α β : Fin 2) : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : Tangent => B i t.proj t.snd α β) ((fun t : Tangent => t.proj) ⁻¹' (V i ∩ regular)) := by
    rw [← hExactImage i]
    exact hBSmooth i α β
  have hCoarseLie (i y : Sphere) (hy : y ∈ V i ∩ regular) (v : Vec y) :
      (B i y v).conjTranspose = -(B i y v) ∧ Matrix.trace (B i y v) = 0 := by
    have hy' : y ∈ q '' (U i ∩ regular) := (hExactImage i).symm ▸ hy
    obtain ⟨p,w,hp,hEq,hv⟩ := hBTangent i y hy' v
    subst y
    rw [hv,hBPull i p hp w]
    exact haLie i p hp w
  have hPull (i p : Sphere) (hp : p ∈ U i ∩ regular) (v : Vec p) :
      B i (q p) (mfderiv (𝓡 4) (𝓡 4) q p v) =
        (k p).conjTranspose * (coeff A (s i) p v * k p + matrixDerivative k p v) :=
    (hBPull i p hp v).trans (form_value A (s i) k p v)
  have hInverse (i p : Sphere) (hp : p ∈ U i ∩ regular) (v : Vec p) :
      coeff A (s i) p v = k p * B i (q p) (mfderiv (𝓡 4) (𝓡 4) q p v) * (k p).conjTranspose -
        matrixDerivative k p v * (k p).conjTranspose := by
    rw [hPull i p hp v,gauge_invert_algebra _ _ _ (hK p)]
  run_tac liftM (recordBoundary "SAME_B897_DESCENDED_FORMS_AND_TWO_LITERAL_PULLBACKS")
  have hOverlap (i j y : Sphere) (hy : y ∈ (V i ∩ V j) ∩ regular) (v : Vec y) :
      matrixDerivative (g0 i j) y v = g0 i j y * B i y v - B j y v * g0 i j y := by
    have hy' : y ∈ q '' (U i ∩ regular) := (hExactImage i).symm ▸ ⟨hy.1.1,hy.2⟩
    obtain ⟨p,w,hp,hEq,hv⟩ := hBTangent i y hy' v
    have hpj : p ∈ U j := by
      obtain ⟨r,hr,hrq⟩ := hy.1.2
      exact hSat j r hr p (hrq.trans hEq.symm)
    subst y
    let w' := mfderiv (𝓡 4) (𝓡 4) q p w
    have hVal (x : Sphere) (hx : x ∈ U i ∩ U j) :
        g0 i j (q x) = (k x).conjTranspose * g i j x * k x := hG0Formula i j x hx
    have hDownGerm : (g0 i j) ∘ q =ᶠ[𝓝 p] fun x => (k x).conjTranspose * g i j x * k x := by
      filter_upwards [((hUpper i).inter (hUpper j)).mem_nhds ⟨hp.1,hpj⟩] with x hx
      exact hVal x hx
    have hDown : EntriesSmooth (g0 i j) (q p) :=
      fun α β => (hG0Smooth i j α β).contMDiffAt
        (((hOpenQ _ (hUpper i)).inter (hOpenQ _ (hUpper j))).mem_nhds hy.1)
    have hUp : EntriesSmooth (g i j) p :=
      fun α β => (hGSmooth i j α β).contMDiffAt (((hUpper i).inter (hUpper j)).mem_nhds ⟨hp.1,hpj⟩)
    have hNative := (hLocalOverlap (U i) (U j) (s i) (s j) (hUpper i) (hUpper j)
      (hSmooth i) (hSmooth j) (hUnit i) (hUnit j)).2.2 p ⟨hp.1,hpj⟩
    have hUpLaw : coeff A (s j) p w =
        g i j p * coeff A (s i) p w * (g i j p).conjTranspose -
          matrixDerivative (g i j) p w * (g i j p).conjTranspose := by
      have hh := hNative.2.2.2.2 w
      rw [hNative.2.1] at hh
      exact hh
    have hDiff : matrixDerivative (g i j) p w = g i j p * coeff A (s i) p w - coeff A (s j) p w * g i j p := by
      have hh := congrArg (fun m : Mat => m * g i j p) hUpLaw
      have hUn : (g i j p).conjTranspose * g i j p = 1 := unitaryLeft (hGSU i j p ⟨hp.1,hpj⟩)
      change coeff A (s j) p w * g i j p =
        (g i j p * coeff A (s i) p w * (g i j p).conjTranspose -
          matrixDerivative (g i j) p w * (g i j p).conjTranspose) * g i j p at hh
      simp only [sub_mul,mul_assoc,hUn,mul_one] at hh
      rw [hh]
      abel
    have hDeriv := gauge_change_derivative (k := k) (g := g i j)
      (hKAt p hp.2) hUp (Filter.Eventually.of_forall hK) w
      (coeff A (s i) p w) (coeff A (s j) p w) hDiff
    rw [hv]
    calc
      matrixDerivative (g0 i j) (q p) w' = matrixDerivative ((g0 i j) ∘ q) p w :=
        (derivative_comp hDown (hQAt p hp.2) w).symm
      _ = matrixDerivative (fun x => (k x).conjTranspose * g i j x * k x) p w :=
        matrixDerivativeCongr hDownGerm w
      _ = g0 i j (q p) * B i (q p) w' - B j (q p) w' * g0 i j (q p) := by
        rw [hVal p ⟨hp.1,hpj⟩,hPull i p hp w,hPull j p ⟨hpj,hp.2⟩ w]
        exact hDeriv
  exact ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,
    B,hCoarseSmooth,hCoarseLie,hPull,hInverse,hOverlap⟩

run_cmd recordBoundary "EXACT_ORIGINAL_REGULAR_CONNECTION_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalKillingAtlasSuppliesItsActualRegularConnection
