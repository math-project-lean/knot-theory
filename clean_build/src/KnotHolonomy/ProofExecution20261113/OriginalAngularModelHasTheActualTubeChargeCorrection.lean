import KnotHolonomy.ProofExecution20261113.OriginalDiagNormalModelHasItsExactRelativeChernDensity
import KnotHolonomy.ProofExecution20261113.OriginalAngularFormKeepsItsExactTubeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalAngularModelHasItsActualRelativeStokesInputs
import KnotHolonomy.ProofExecution20261113.OriginalTubeChartHasItsPositiveOrientedJacobian
import KnotHolonomy.ProofExecution20261113.OriginalSmoothTubeModelCorrectionIntegratesOverTheActualAxis
import KnotHolonomy.ProofExecution20261113.OriginalReferenceWedgeReadsItsExactNativeAtlasCoefficients

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function MeasureTheory
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 11000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularModelHasTheActualTubeChargeCorrection

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B916:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d847428c772b_B916_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B916" then
    IO.FS.withFile "B916_RESIDENT_BOUNDARIES.log" .append fun out => do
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
private abbrev basis := S4StereographicMetric.basis
private abbrev OneForm := Fin 4 → E4 → Mat
private abbrev BundleForm := Sphere → (p : Sphere) → Vec p →L[ℝ] Mat

private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def z5 (p : Sphere) : ℂ := ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I
private def reg4 : Set E4 := {x | z4 x ≠ 0}
private def regS : Set Sphere := {p | z5 p ≠ 0}
private def rad (x : E4) : ℝ := ‖z4 x‖
private def emb (y : E2) : E4 := !₂[y 0,y 1,0,0]
private def base (x : E4) : E2 := !₂[x 0,x 1]
private def normal (z : ℝ × ℝ) : E5 :=
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) + z.2 • EuclideanSpace.single 4 (1 : ℝ)
private def readNormal (p : E5) : ℝ × ℝ := (p 3,p 4)
private def norm2 (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1^2 + z.2^2)
private def H : Mat := Matrix.diagonal ![Complex.I,-Complex.I]
private abbrev push (N : E4 → Sphere) (x v : E4) : Vec (N x) :=
  mfderiv 𝓘(ℝ,E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
private abbrev read (A : BundleForm) (N : E4 → Sphere) (i : Sphere) : OneForm :=
  fun j x => A i (N x) (push N x (basis j))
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


private theorem normal_continuous : Continuous z4 := by
  have h (i : Fin 4) : Continuous (fun p : E4 => p i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  exact (Complex.continuous_ofReal.comp (h 2)).add
    ((Complex.continuous_ofReal.comp (h 3)).mul continuous_const)

private theorem regular_open : IsOpen reg4 := isOpen_ne_fun normal_continuous continuous_const

private theorem regular_of_tube {N : E4 → Sphere} {x : E4} (hπ : rad x < Real.pi / 2)
    (hz : z5 (N x) = (Real.sinc (rad x) : ℂ) * z4 x) :
    N x ∈ regS ↔ x ∈ reg4 := by
  change z5 (N x) ≠ 0 ↔ z4 x ≠ 0
  rw [hz]
  exact mul_ne_zero_iff_left (Complex.ofReal_ne_zero.mpr (sinc_positive _ (norm_nonneg _) hπ).ne')

private theorem base_emb (y : E2) : base (emb y) = y := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> rfl

private def phases (ell : ℕ) (z : ℂ) : Fin 2 → ℂ := ![z ^ (-(ell : ℤ)), z ^ ell]

private theorem phases_distinct {ν ell : ℕ} {z : ℂ} (hpos : 0 < 2 * ell)
    (hlt : 2 * ell < ν) (hz : IsPrimitiveRoot z ν) :
    phases ell z 0 ≠ phases ell z 1 := by
  intro he
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp ((hz.norm'_eq_one (by omega)).trans_ne one_ne_zero)
  have he' : (z ^ ell)⁻¹ = z ^ ell := by
    simpa [phases, zpow_neg, zpow_natCast] using he
  have hp : z ^ (2 * ell) = 1 := calc
    _ = z ^ ell * z ^ ell := by rw [two_mul, pow_add]
    _ = (z ^ ell)⁻¹ * z ^ ell := congrArg (fun a : ℂ => a * z ^ ell) he'.symm
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero ell hz₀)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos ((hz.pow_eq_one_iff_dvd _).mp hp))

private theorem zero_off_diagonal {M : Mat} {lambda : Fin 2 → ℂ}
    (hc : M * Matrix.diagonal lambda = Matrix.diagonal lambda * M)
    {i j : Fin 2} (hne : lambda i ≠ lambda j) : M i j = 0 := by
  have he := congrArg (fun B : Mat => B i j) hc
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have hz : (lambda j - lambda i) * M i j = 0 := calc
    _ = M i j * lambda j - lambda i * M i j := by ring
    _ = 0 := sub_eq_zero.mpr he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne.symm)


private abbrev Plane := ℝ × ℝ
private def pairAxis : Plane →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y.1,y.2]
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro r x; ext i; fin_cases i <;> rfl }

private def baseL : E4 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := base
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro r x; ext i; fin_cases i <;> rfl }

private def put (y : E2) (z : Plane) : E4 := !₂[y 0,y 1,z.1,z.2]
private def normRead (x : E4) : Plane := (x 2,x 3)
private def tanRead (x : E4) : Plane := (x 0,x 1)
private def b₂ (j : Fin 2) : E2 := EuclideanSpace.single j (1 : ℝ)
private def epsilonAxis : E2 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := emb
      map_add' := by intro x y; ext i; fin_cases i <;> simp [emb,PiLp.add_apply]
      map_smul' := by intro r x; ext i; fin_cases i <;> simp [emb,PiLp.smul_apply] }

private theorem base_put (y : E2) (z : Plane) : base (put y z) = y := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> rfl

private theorem normRead_put (y : E2) (z : Plane) : normRead (put y z) = z :=
  Prod.ext rfl rfl

private theorem pairAxis_tanRead (x : E4) : pairAxis (tanRead x) = base x := rfl
private theorem tanRead_continuous : Continuous tanRead := by
  exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1)

private theorem pairAxis_axisPair (y : E2) : pairAxis (y 0,y 1) = y := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> rfl

private theorem pairAxis_basis₀ : pairAxis (1,0) = b₂ 0 := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> norm_num [pairAxis,b₂,PiLp.single_apply]

private theorem pairAxis_basis₁ : pairAxis (0,1) = b₂ 1 := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> norm_num [pairAxis,b₂,PiLp.single_apply]

private theorem base_basis₀ : baseL (basis 0) = b₂ 0 := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> norm_num [baseL,base,basis,S4StereographicMetric.basis,b₂,PiLp.single_apply]

private theorem base_basis₁ : baseL (basis 1) = b₂ 1 := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> norm_num [baseL,base,basis,S4StereographicMetric.basis,b₂,PiLp.single_apply]

private theorem base_basis₂ : baseL (basis 2) = 0 := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> norm_num [baseL,base,basis,S4StereographicMetric.basis,PiLp.single_apply]

private theorem base_basis₃ : baseL (basis 3) = 0 := by
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> norm_num [baseL,base,basis,S4StereographicMetric.basis,PiLp.single_apply]

private theorem z4_ne_iff (x : E4) : z4 x ≠ 0 ↔ normRead x ≠ 0 := by
  have he : z4 x = 0 ↔ normRead x = 0 := by
    constructor
    · intro h
      apply Prod.ext
      · simpa [z4,Complex.mul_re,normRead] using congrArg Complex.re h
      · simpa [z4,Complex.mul_im,normRead] using congrArg Complex.im h
    · intro h
      have h2 : x 2 = 0 := congrArg Prod.fst h
      have h3 : x 3 = 0 := congrArg Prod.snd h
      simp [z4,h2,h3]
  exact not_congr he

private theorem ambient_z_cont : Continuous z5 := by
  have h (i : Fin 5) : Continuous (fun p : Sphere => (p : E5) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i).comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp (h 3)).add
    ((Complex.continuous_ofReal.comp (h 4)).mul continuous_const)

private theorem sin_strict {a b : ℝ} (ha : 0 ≤ a) (hb : b < Real.pi/2) (hab : a < b) :
    Real.sin a < Real.sin b := by
  apply Real.strictMonoOn_sin _ _ hab
  · exact ⟨by linarith [Real.pi_pos], (hab.trans hb).le⟩
  · exact ⟨by linarith [Real.pi_pos],hb.le⟩

private theorem sin_injective_order {a b : ℝ} (hb : 0 ≤ b)
    (haπ : a < Real.pi/2) (h : Real.sin a < Real.sin b) : a < b := by
  by_contra! hc
  rcases hc.eq_or_lt with hEq | hLt
  · exact (ne_of_lt h) (congrArg Real.sin hEq.symm)
  · exact (not_lt_of_gt (sin_strict hb haπ hLt)) h

private theorem deriv_cut_zero {cut : ℝ → ℝ} {c r : ℝ} (hcut : ∀ t ≥ c, cut t = 0) (hr : c < r) :
    deriv cut r = 0 := by
  have hg : cut =ᶠ[𝓝 r] (fun _ : ℝ => 0) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) (fun _ h => hcut _ (le_of_lt h))
  rw [hg.deriv_eq,deriv_const]

private def curv (C : OneForm) (i j : Fin 4) (x : E4) : Mat :=
  fderiv ℝ (C j) x (basis i) - fderiv ℝ (C i) x (basis j) + C i x * C j x - C j x * C i x

private def wedge (C : OneForm) (x : E4) : ℂ := (2 : ℂ) * Matrix.trace
  (curv C 0 1 x * curv C 2 3 x - curv C 0 2 x * curv C 1 3 x + curv C 0 3 x * curv C 1 2 x)

private theorem wedge_germ {C C' : OneForm} {x : E4} (h : ∀ j, (C j) =ᶠ[𝓝 x] (C' j)) :
    wedge C x = wedge C' x := by
  have hc (i j : Fin 4) : curv C i j x = curv C' i j x := by
    simp only [curv,(h i).eq_of_nhds,(h j).eq_of_nhds,(h i).fderiv_eq,(h j).fderiv_eq]
  simp only [wedge,hc]

private theorem wedge_on {U : Set E4} {C C' : OneForm} {x : E4}
    (hU : IsOpen U) (hx : x ∈ U) (h : ∀ j, EqOn (C j) (C' j) U) :
    wedge C x = wedge C' x :=
  wedge_germ (fun j => Filter.eventually_of_mem (hU.mem_nhds hx) (h j))

private theorem diagonal_as_smul {M : Mat} (h01 : M 0 1 = 0) (h10 : M 1 0 = 0)
    (hSkew : M.conjTranspose = -M) (hTrace : Matrix.trace M = 0) : M = (M 0 0).im • H := by
  have hs := congrArg (fun m : Mat => (m 0 0).re) hSkew
  have hRe : (M 0 0).re = 0 := by
    simp only [Matrix.conjTranspose_apply,Matrix.neg_apply,Complex.star_def,Complex.conj_re,Complex.neg_re] at hs
    linarith
  have h00 : M 0 0 = ((M 0 0).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hRe]
  have h11 : M 1 1 = -(M 0 0) := by
    simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] at hTrace
    exact (eq_neg_iff_add_eq_zero).mpr (by simpa [add_comm] using hTrace)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H,h01,h10,Matrix.diagonal,Algebra.smul_def]
  · simpa [Complex.real_smul] using h00
  · rw [h11,h00]
    simp

private theorem smooth_tangent_read₂ {D : Set E2} (hD : IsOpen D)
    (N : E2 → Sphere) (hN : ContMDiffOn 𝓘(ℝ,E2) (𝓡 4) ∞ N D) (w : E2) :
    ContMDiffOn 𝓘(ℝ,E2) (𝓡 4).tangent ∞
      (fun x => (⟨N x,mfderiv 𝓘(ℝ,E2) (𝓡 4) N x w⟩ : TS)) D := by
  let E₂T := TangentBundle 𝓘(ℝ,E2) E2
  let seed : E2 → E₂T := fun x => ⟨x,w⟩
  have hSeed : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2).tangent ∞ seed := by
    intro x
    change ContMDiffAt 𝓘(ℝ,E2) (𝓘(ℝ,E2).prod 𝓘(ℝ,E2)) ∞
      (fun y => (⟨y,w⟩ : E₂T)) x
    refine (Bundle.contMDiffAt_section (IB := 𝓘(ℝ,E2))
      (E := TangentSpace (𝓘(ℝ,E2))) (s := fun _ : E2 => w) x).mpr ?_
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (I := 𝓘(ℝ,E2)) (x := x) (c := w))
  have ht := hN.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hD.uniqueMDiffOn
  have hc := ht.comp hSeed.contMDiffOn (fun _ hx => hx)
  refine hc.congr (fun x hx => ?_)
  change (⟨N x,mfderiv 𝓘(ℝ,E2) (𝓡 4) N x w⟩ : TS) =
    ⟨N x,mfderivWithin 𝓘(ℝ,E2) (𝓡 4) N D x w⟩
  rw [mfderivWithin_of_mem_nhds (hD.mem_nhds hx)]

private theorem chain_axis {N : E4 → Sphere} {a : E2 → Sphere} {f : Sphere → Sphere} {x : E4}
    (hN : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) N x)
    (ha : MDifferentiableAt 𝓘(ℝ,E2) (𝓡 4) a (base x))
    (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f (N x))
    (he : f ∘ N =ᶠ[𝓝 x] a ∘ baseL) (v : E4) :
    (mfderiv (𝓡 4) (𝓡 4) f (N x) (push N x v) : E4) =
      (mfderiv 𝓘(ℝ,E2) (𝓡 4) a (base x) (baseL v) : E4) := by
  let v' := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have h1 := mfderiv_comp_apply x hf hN v'
  have h2 := DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := 𝓡 4)) v'
  have h3 := mfderiv_comp_apply x ha (baseL.differentiableAt.mdifferentiableAt (x := x)) v'
  have hBase : fderiv ℝ base x = baseL := baseL.fderiv
  rw [mfderiv_eq_fderiv,hBase] at h3
  exact h1.symm.trans (h2.trans h3)

private theorem chain_fixed {a : E2 → Sphere} {f : Sphere → Sphere} {y : E2}
    (ha : MDifferentiableAt 𝓘(ℝ,E2) (𝓡 4) a y) (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f (a y))
    (he : f ∘ a =ᶠ[𝓝 y] a) (v : E2) :
    (mfderiv (𝓡 4) (𝓡 4) f (a y) (mfderiv 𝓘(ℝ,E2) (𝓡 4) a y v) : E4) =
      (mfderiv 𝓘(ℝ,E2) (𝓡 4) a y v : E4) :=
  (mfderiv_comp_apply y hf ha v).symm.trans
    (DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℝ,E2)) (I' := 𝓡 4)) v)

private theorem axis_im_derivative (f : E2 → ℂ) (y : Plane) (v : Plane)
    (h : DifferentiableAt ℝ f (pairAxis y)) :
    fderiv ℝ (fun a : Plane => (f (pairAxis a)).im) y v =
      (fderiv ℝ f (pairAxis y) (pairAxis v)).im := by
  have hf := h.hasFDerivAt.comp y pairAxis.hasFDerivAt
  have hComp : HasFDerivAt (fun a : Plane => (f (pairAxis a)).im)
      (Complex.imCLM.comp ((fderiv ℝ f (pairAxis y)).comp pairAxis)) y :=
    Complex.imCLM.hasFDerivAt.comp y hf
  exact DFunLike.congr_fun hComp.fderiv v

private theorem scale_cancel (n : ℂ) (a b k l w : ℝ) (f g : ℂ) (ha : 0 < a)
    (h : n * ((a*b) • f - (a*b) • g) = ((k * (a*l) * w : ℝ) : ℂ)) :
    b • (n * (f-g)) = ((k*l*w : ℝ) : ℂ) := by
  have ha₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  apply mul_left_cancel₀ ha₀
  calc
    (a : ℂ) * (b • (n * (f-g))) = n * ((a*b) • f - (a*b) • g) := by
      simp only [Complex.real_smul,Complex.ofReal_mul]
      ring
    _ = (a : ℂ) * ((k*l*w : ℝ) : ℂ) := by
      rw [h]
      simp only [Complex.ofReal_mul]
      ring

run_cmd recordBoundary "TUBE_GERMS_AXIS_TANGENTS_AND_ORIENTED_DENSITY_CANCELLATION"

set_option linter.unusedTactic false in
theorem the_original_angular_model_has_the_actual_tube_charge_correction :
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
                    ∀ line : Axis → ℝ, Integrable line area →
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
                        ((2 * angularWeight * m : ℝ) : ℂ) := by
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
    hPreferred,hFar,hMSmooth,hMLie,hMOverlap,
    Tg,fB,fM,hZeroT,hZeroDensity,hFSmoothB,hFSmoothM,hSignedSmooth,hBound,hTransition,hDivergence,hStereo,hPhysical⟩ :=
    OriginalAngularModelHasItsActualRelativeStokesInputs.the_original_angular_model_has_its_actual_relative_stokes_inputs
      E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec L hLDet hLSmooth hLOne hLStep
  run_tac liftM (recordBoundary "PRESERVED_SAME_B910_BUNDLE_MODEL_AND_DENSITIES")
  let N : Bool → E4 → Sphere := fun c x => tube (axisChart c (base x), normRead x)
  let D : Set E4 := {x | norm2 (normRead x) < ε}
  let V : Sphere → Set Sphere := fun i => q '' U i
  let β : Sphere → (p : Sphere) → Vec p → Mat := fun i p v => Matrix.of (fun j k : Fin 2 => a₀ i j k p v)
  let βlin : BundleForm := fun i p =>
    ContinuousLinearMap.pi (fun j : Fin 2 => ContinuousLinearMap.pi (fun k : Fin 2 => a₀ i j k p))
  let wℓ : ℝ := (ell : ℝ) / (ν : ℝ)
  let M : BundleForm := fun i p => βlin i p - wℓ • D₀ i p
  let projectAxis : Sphere → Sphere := extendAxis retract
  let weight := S4StereographicMetric.conformalDensity
  let σ := S4StereographicMetric.sphereMap
  let normFactor : ℂ := 1 / (8 * (Real.pi : ℂ)^2)
  let _ : MeasurableSpace Sphere := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace Sphere := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  have hVOpen (i : Sphere) : IsOpen (V i) := hOpenQ (U i) (hU i).1
  have hVCover (p : Sphere) : ∃ i : Sphere, p ∈ V i := by
    obtain ⟨r,hr⟩ := hSurj p
    exact ⟨r,r,(hU r).2.1,hr⟩
  have hTrivData (i : Sphere) : MemTrivializationAtlas (e i) ∧ (e i).IsLinear ℂ := (hTriv i).2
  obtain ⟨_hFrame, referenceWedge,fRef,hReferenceWedge,hReferenceVolume,
      hReferenceSmooth,hReferenceInt,hRefStereo,hRefPhysical⟩ :=
    OriginalReferenceWedgeReadsItsExactNativeAtlasCoefficients.the_original_reference_wedge_reads_its_exact_native_atlas_coefficients
      E₀ B₀ hB₀Smooth hB₀Leibniz e a₀ hTrivData
      (fun i p hp v w => hUnitDet i p ((hTriv i).1 ▸ hp) v w)
      (fun i s₀ p hp => hB₀Read i s₀ p ((hTriv i).1 ▸ hp))
  have hNativeNormal (c : Bool) (x : E4) :
      z5 (N c x) = (Real.sinc (rad x) : ℂ) * z4 x :=
    local_normal (hTubeVals (axisChart c (base x)) (normRead x))
  have hSmallAmbient (x : E4) (hx : x ∈ D) : rad x < Real.pi / 2 := by
    have hlt : norm2 (x 2,x 3) < ε := hx
    rw [local_radius] at hlt
    exact hlt.trans hεHalf
  have hSphereRad (p : Sphere) : norm2 ((p : E5) 3,(p : E5) 4) = ‖z5 p‖ := by
    rw [Complex.norm_def]
    simp [norm2,z5,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  have hOOpen : IsOpen regS := isOpen_ne_fun ambient_z_cont continuous_const
  have hMMeasurable : Measurable fM := by
    classical
    have he : regS.piecewise fM (fun _ : Sphere => (0 : ℂ)) = fM := by
      funext p
      by_cases hp : p ∈ regS
      · exact Set.piecewise_eq_of_mem _ _ _ hp
      · rw [Set.piecewise_eq_of_notMem _ _ _ hp]
        exact (hZeroDensity p hp).2.symm
    rw [← he]
    have hc : ContinuousOn fM regS := hFSmoothM.continuousOn
    have hz : ContinuousOn (fun _ : Sphere => (0 : ℂ)) regSᶜ := continuousOn_const
    exact hc.measurable_piecewise hz hOOpen.measurableSet
  obtain ⟨aCut,cCut,cut,haCut,hCutOrder,hCutHalf,_hSinA,hSinC,hCutSmooth,_hCutBound,
    hCutOne,hCutZero,hCutInner,hEtaRead⟩ :=
    OriginalAngularFormKeepsItsExactTubeCutoff.the_original_angular_form_keeps_its_exact_tube_cutoff
      ε₀ χ hε₀ hε₀₁ hχ hχBound hχOne hχSupport
  have hCutε : cCut < ε := sin_injective_order hε.le hCutHalf (by
    rw [hSinC]
    linarith)
  run_tac liftM (recordBoundary "SAME_B914_CURVATURE_DENSITY_AND_B903_CUTOFF")
  obtain ⟨_,_,hRegStereo,hReadStereo,_,_⟩ :=
    OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{0}
  have hModelFar (p : Sphere) (hp : ε₀/2 < ‖z5 p‖) : fM p = fRef p := by
    have hReg : p ∈ regS := by
      change z5 p ≠ 0
      intro h
      rw [h,norm_zero] at hp
      linarith
    obtain ⟨i,hi⟩ := hVCover p
    let J : E4 := RoundS4CyclicGeometry.chartZeroOPH p
    have hStereoP : σ false J = p := (hReadStereo false p hReg).2.2.1
    let G : Set E4 := σ false ⁻¹' {r : Sphere | ε₀/2 < ‖z5 r‖}
    have hG : IsOpen G := (isOpen_lt continuous_const ambient_z_cont.norm).preimage
      (S4StereographicMetric.sphereMap_smooth false ∞).continuous
    have hJ : J ∈ G := by
      change ε₀/2 < ‖z5 (σ false J)‖
      rw [hStereoP]
      exact hp
    have hEq : ∀ j, EqOn (read M (σ false) i j) (read βlin (σ false) i j) G := by
      intro j x hx
      exact hFar i (σ false x) hx _
    have hJReg : J ∈ reg4 := by
      rw [← show σ false ⁻¹' regS = reg4 from hRegStereo false]
      change σ false J ∈ regS
      rwa [hStereoP]
    have hJV : σ false J ∈ V i := by rwa [hStereoP]
    have hJE : σ false J ∈ (e i).baseSet := by
      rw [(hTriv i).1]
      exact hJV
    have hMVal : wedge (read M (σ false) i) J = weight J • fM (σ false J) :=
      (hStereo false i J hJReg hJV).2
    have hRefVal : wedge (read βlin (σ false) i) J = weight J • fRef (σ false J) :=
      (hRefStereo false i).2.2 J hJE
    have hEqVal := hMVal.symm.trans ((wedge_on hG hJ hEq).trans hRefVal)
    rw [hStereoP] at hEqVal
    rw [Complex.real_smul,Complex.real_smul] at hEqVal
    have hWeight : 0 < weight J := by
      unfold weight S4StereographicMetric.conformalDensity
      exact pow_pos (S4StereographicMetric.conformalFactor_positive J) _
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hWeight.ne') hEqVal
  let tubeSet : Set Sphere := {p | ‖z5 p‖ < Real.sin ε}
  have hOffTube (p : Sphere) (hp : p ∉ tubeSet) : fM p = fRef p :=
    hModelFar p ((by linarith : ε₀ / 2 < ε₀).trans_le (hεLe.trans (le_of_not_gt hp)))
  obtain ⟨axisParam,hAPRead,_hAPCont,_hAPInj,hAPRange,_hAmbientSmooth,_hGram,hJac⟩ :=
    OriginalTubeChartHasItsPositiveOrientedJacobian.the_original_tube_chart_has_its_positive_oriented_jacobian
      tube hTubeVals
  have hParamAxis (y : E2) : axisParam y = axisChart false y :=
    Subtype.ext ((hAPRead y).trans (hAxisChartVals false y).symm)
  have hRange : Set.range (axisChart false) = {p : ↥Axis | (p : Sphere) ≠ S4RoundVolume.southPole} := by
    have h : axisParam = axisChart false := funext hParamAxis
    rwa [← h]
  obtain ⟨_hDOpen,_hChartDiff,_hChartInj,_hChartLeft,_hChartImage,_hPreimage,hJacValues⟩ :=
    hJac ε hε hεHalf
  let tubeChart := RoundS4CyclicGeometry.chartZeroOPH ∘ N false
  have hOrientation (x : E4) (hx : x ∈ D) :
      (fderiv ℝ tubeChart x).det * weight (tubeChart x) =
        (S4StereographicMetric.conformalFactor (emb (base x)))^2 *
          ((Real.cos (rad x))^2 * Real.sinc (rad x)) := by
    have hh : axisParam = axisChart false := funext hParamAxis
    have hv := (hJacValues x hx).2.2.2.2
    rw [hh] at hv
    change (S4StereographicMetric.conformalFactor (tubeChart x))^4 * (fderiv ℝ tubeChart x).det =
      ((Real.cos (norm2 (x 2,x 3)))^2 * (S4StereographicMetric.conformalFactor (emb (base x)))^2) *
        Real.sinc (norm2 (x 2,x 3)) at hv
    rw [local_radius] at hv
    change (fderiv ℝ tubeChart x).det * (S4StereographicMetric.conformalFactor (tubeChart x))^4 = _
    rw [mul_comm _ ((S4StereographicMetric.conformalFactor (tubeChart x))^4),hv]
    ring
  run_tac liftM (recordBoundary "SAME_AXIS_CHART_RANGE_AND_B912_SIGNED_JACOBIAN")
  let axisRead : E2 → Sphere := fun y => axisChart false y
  have hAxisSmooth : ContMDiff 𝓘(ℝ,E2) (𝓡 4) ∞ axisRead := by
    have h := (S4StereographicMetric.sphereMap_smooth false ∞).comp
      (epsilonAxis.contDiff.contMDiff : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E4) ∞ epsilonAxis)
    exact h.congr (fun y => hAxisChartVals false y)
  have hAxisLift (c : Bool) (y : E2) : N c (emb y) = (axisChart c y : Sphere) := by
    have hn : normRead (emb y) = 0 := Prod.ext rfl rfl
    change tube (axisChart c (base (emb y)),normRead (emb y)) = _
    rw [base_emb,hn]
    apply Subtype.ext
    simpa [norm2,normal] using hTubeVals (axisChart c y) 0
  have hAxisFixed (y : E2) : R (axisRead y) = axisRead y :=
    RoundS4CyclicGeometry.axis_fixed θ _ (axisChart false y).property
  have hAxisRotDerivative (y v : E2) :
      (mfderiv (𝓡 4) (𝓡 4) R (axisRead y) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead y v) : E4) =
      (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead y v : E4) :=
    chain_fixed (hAxisSmooth.mdifferentiableAt (by simp))
      ((RoundS4CyclicGeometry.sphereRotate_smooth θ).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall hAxisFixed) v
  have hDeck :=
    OriginalNativeDeckTransportIntertwinesItsFrameConnection.the_original_native_deck_transport_intertwines_its_frame_connection
      E A hA hC θ lift hLiftDet hTransport
  have hPhases := phases_distinct hPos hLt (Complex.isPrimitiveRoot_exp ν (Nat.ne_of_gt (hPos.trans hLt)))
  have hDiag (i : Sphere) (y : E2) (hy : axisRead y ∈ U i) (v : E2) :
      let G := Γ (s i) (axisRead y) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead y v)
      G 0 1 = 0 ∧ G 1 0 = 0 := by
    let Dframe : Sphere → Mat := fun p => Matrix.of (fun a b : Fin 2 => inner ℂ (s i a (R p)) (lift p (s i b p)))
    let w : E4 := mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead y v
    have hDG : ∀ a b : Fin 2,
        (fun p : Sphere => Dframe p a b) =ᶠ[𝓝 (axisRead y)] (fun _ : Sphere => τ a b) := by
      intro a b
      filter_upwards [(hU i).1.mem_nhds hy] with p hp
      exact congrArg (fun K : Mat => K a b) ((hU i).2.2.2.2.2 p hp)
    have hDer : Matrix.of (fun a b : Fin 2 => mvfderiv (𝓡 4) (fun p => Dframe p a b) (axisRead y) w) = (0 : Mat) := by
      ext a b
      change (mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun p => Dframe p a b) (axisRead y) w : ℂ) = 0
      rw [(hDG a b).mfderiv_eq,mfderiv_const]
      rw [ContinuousLinearMap.comp_zero]; rfl
    have hyRot : R (axisRead y) ∈ U i := by rwa [hAxisFixed y]
    have he := (hDeck (U i) (s i) (hU i).1 (hU i).2.2.2.1 (hU i).2.2.2.2.1).2
      (axisRead y) ⟨hy,hyRot⟩
    have hh := he.2 w
    change Γ (s i) (R (axisRead y)) (mfderiv (𝓡 4) (𝓡 4) R (axisRead y) w : E4) *
        Dframe (axisRead y) + Matrix.of (fun a b : Fin 2 => mvfderiv (𝓡 4) (fun p => Dframe p a b) (axisRead y) w) =
      Dframe (axisRead y) * Γ (s i) (axisRead y) w at hh
    have hDt : Dframe (axisRead y) = τ := (hU i).2.2.2.2.2 _ hy
    have hRotW : (mfderiv (𝓡 4) (𝓡 4) R (axisRead y) w : E4) = w := hAxisRotDerivative y v
    rw [hRotW,hDt,hDer,add_zero] at hh
    have hc : Γ (s i) (axisRead y) w * τ = τ * Γ (s i) (axisRead y) w :=
      (congrArg (fun p : Sphere => Γ (s i) p w * τ) (hAxisFixed y).symm).trans hh
    have hcomm : Γ (s i) (axisRead y) w * Matrix.diagonal (phases ell (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ)))) =
        Matrix.diagonal (phases ell (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ)))) * Γ (s i) (axisRead y) w := hc
    exact ⟨zero_off_diagonal hcomm hPhases,zero_off_diagonal hcomm hPhases.symm⟩
  let axisCoeff (i : Sphere) (j : Fin 2) (y : E2) : ℂ :=
    Γ (s i) (axisRead y) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead y (b₂ j)) 0 0
  have hAxisCoeff (i : Sphere) (j : Fin 2) :
      ContDiffOn ℝ ∞ (axisCoeff i j) (axisRead ⁻¹' U i) := by
    have hΓSmooth := (OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
      E A hA hC).1 (U i) (s i) (hU i).1 (hU i).2.2.2.1 0 0
    exact (hΓSmooth.comp (smooth_tangent_read₂ ((hU i).1.preimage hAxisSmooth.continuous)
      axisRead hAxisSmooth.contMDiffOn (b₂ j)) (fun _ hy => hy)).contDiffOn
  have hProjAt (p : Sphere) (hp : p ∈ T) : MDifferentiableAt (𝓡 4) (𝓡 4) projectAxis p :=
    (((extendAxis_smooth retract hProjSmooth) p hp).contMDiffAt (hT.mem_nhds hp)).mdifferentiableAt (by simp)
  have hProjN (x : E4) (hx : x ∈ D) : N false x ∈ T ∧ projectAxis (N false x) = axisRead (base x) := by
    obtain ⟨ht,hp⟩ := ((hCoordinates false).2.2.2.1 x hx).2.2.2.2
    exact ⟨ht, (extendAxis_apply retract ht).trans (hp.trans (hAxisLift false (base x)))⟩
  have hProjDerivative (x : E4) (hx : x ∈ D) (v : E4) :
      (mfderiv (𝓡 4) (𝓡 4) projectAxis (N false x) (push (N false) x v) : E4) =
      (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x) (baseL v) : E4) :=
    chain_axis ((hCoordinates false).1.mdifferentiableAt (by simp))
      (hAxisSmooth.mdifferentiableAt (by simp)) (hProjAt _ (hProjN x hx).1)
      (Filter.eventually_of_mem (hD.mem_nhds hx) (fun y hy => (hProjN y hy).2)) v
  have hNCont := (hCoordinates false).1
  let Small : Set E4 := D ∩ (N false ⁻¹' W ∩ {x | ‖z5 (N false x)‖ < ε₀})
  have hSmallO : IsOpen Small := hD.inter ((hWOpen.preimage hNCont.continuous).inter
    (isOpen_lt (ambient_z_cont.comp hNCont.continuous).norm continuous_const))
  let Uaxis (i : Sphere) := pairAxis ⁻¹' (axisRead ⁻¹' U i)
  let Ω (z : Plane) := deriv cut (norm2 z) / norm2 z
  let eta₀ (z : Plane) := -z.2 * cut (norm2 z) / (norm2 z)^2
  let eta₁ (z : Plane) := z.1 * cut (norm2 z) / (norm2 z)^2
  let Jnorm (z : Plane) := (Real.cos (norm2 z))^2 * Real.sinc (norm2 z)
  let eye := fun (i : Sphere) (j : Fin 2) (y : Plane) => (axisCoeff i j (pairAxis y)).im
  let Cref (i : Sphere) : OneForm := fun j x =>
    (![eye i 0 (tanRead x),eye i 1 (tanRead x),(0 : ℝ),0] j) • H
  let Cmod (i : Sphere) : OneForm := fun j x =>
    (![eye i 0 (tanRead x),eye i 1 (tanRead x),-wℓ * eta₀ (normRead x),-wℓ * eta₁ (normRead x)] j) • H
  let Local (i : Sphere) : Set E4 := (Small ∩ reg4) ∩ (N false ⁻¹' V i ∩ tanRead ⁻¹' Uaxis i)
  have hLineOpen (i : Sphere) : IsOpen (Uaxis i) := ((hU i).1.preimage hAxisSmooth.continuous).preimage pairAxis.continuous
  have hLocalOpen (i : Sphere) : IsOpen (Local i) := (hSmallO.inter regular_open).inter
    ((hVOpen i).preimage hNCont.continuous |>.inter ((hLineOpen i).preimage tanRead_continuous))
  have hLocalMaps (i : Sphere) : MapsTo (N false) (Local i) (V i ∩ regS) := by
    intro x hx
    exact ⟨hx.2.1,(regular_of_tube (hSmallAmbient x hx.1.1.1) (hNativeNormal false x)).mpr hx.1.2⟩
  have hEyeSmooth (i : Sphere) (j : Fin 2) : ContDiffOn ℝ ∞ (eye i j) (Uaxis i) :=
    Complex.imCLM.contDiff.comp_contDiffOn ((hAxisCoeff i j).comp pairAxis.contDiff.contDiffOn (fun _ hy => hy))
  run_tac liftM (recordBoundary "ACTUAL_AXIS_CONNECTION_SIGNED_DIAGONAL_AND_NATIVE_TANGENT_READ")
  have hReadRef (i : Sphere) (hi : i ∈ Axis) (j : Fin 4) :
      EqOn (read βlin (N false) i j) (Cref i j) (Local i) := by
    intro x hx
    have hxD : x ∈ D := hx.1.1.1
    have hxW : N false x ∈ W := hx.1.1.2.1
    have hxV : N false x ∈ V i := hx.2.1
    have hy : axisRead (base x) ∈ U i := by
      simpa only [Uaxis,Set.mem_preimage,pairAxis_tanRead] using hx.2.2
    have hβ : β i (N false x) (push (N false) x (basis j)) =
        Γ (s i) (axisRead (base x)) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x) (baseL (basis j))) := by
      have he := hBetaAxis i hi (N false x) ⟨hxW,hxV⟩ (push (N false) x (basis j))
      change β i (N false x) (push (N false) x (basis j)) =
        Γ (s i) (projectAxis (N false x)) (mfderiv (𝓡 4) (𝓡 4) projectAxis (N false x) (push (N false) x (basis j)) : E4) at he
      rw [hProjDerivative x hxD,(hProjN x hxD).2] at he
      exact he
    change β i (N false x) (push (N false) x (basis j)) = _
    have hForm := hDiag i (base x) hy (baseL (basis j))
    have hLie := hBetaLie i (N false x) hxV (push (N false) x (basis j))
    have h01 : β i (N false x) (push (N false) x (basis j)) 0 1 = 0 :=
      (congrArg (fun M : Mat => M 0 1) hβ).trans hForm.1
    have h10 : β i (N false x) (push (N false) x (basis j)) 1 0 = 0 :=
      (congrArg (fun M : Mat => M 1 0) hβ).trans hForm.2
    have hRead (k : Fin 2) :
        (Γ (s i) (axisRead (base x)) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x) (b₂ k)) 0 0).im = eye i k (tanRead x) := by
      rw [show eye i k (tanRead x) = (axisCoeff i k (base x)).im from
        congrArg (fun y : E2 => (axisCoeff i k y).im) (pairAxis_tanRead x)]
    have hGammaZero : Γ (s i) (axisRead (base x))
        (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x) (0 : E2)) = 0 := by
      have hz : (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x)) (0 : E2) = 0 :=
        (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x)).map_zero
      rw [hz]
      ext l m
      change inner ℂ (s i l (axisRead (base x))) (A (s i m) (axisRead (base x)) 0) = 0
      rw [map_zero,inner_zero_right]
    calc
      _ = (β i (N false x) (push (N false) x (basis j)) 0 0).im • H :=
        diagonal_as_smul h01 h10 hLie.1 hLie.2
      _ = (Γ (s i) (axisRead (base x)) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x) (baseL (basis j))) 0 0).im • H :=
        congrArg (fun M : Mat => (M 0 0).im • H) hβ
      _ = Cref i j x := by
        fin_cases j
        · change (Γ (s i) (axisRead (base x)) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x)
              (baseL (basis 0))) 0 0).im • H = eye i 0 (tanRead x) • H
          rw [base_basis₀,hRead 0]
        · change (Γ (s i) (axisRead (base x)) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x)
              (baseL (basis 1))) 0 0).im • H = eye i 1 (tanRead x) • H
          rw [base_basis₁,hRead 1]
        · change (Γ (s i) (axisRead (base x)) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x)
              (baseL (basis 2))) 0 0).im • H = (0 : ℝ) • H
          rw [base_basis₂,hGammaZero]; rfl
        · change (Γ (s i) (axisRead (base x)) (mfderiv 𝓘(ℝ,E2) (𝓡 4) axisRead (base x)
              (baseL (basis 3))) 0 0).im • H = (0 : ℝ) • H
          rw [base_basis₃,hGammaZero]; rfl
  let Tpunct : Set E4 := D ∩ reg4
  have hChartEta := hEtaRead (N false) Tpunct η hNCont (hD.inter regular_open)
    (fun x hx => ⟨hx.2,hSmallAmbient x hx.1,hNativeNormal false x⟩) hη
  have hReadMod (i : Sphere) (hi : i ∈ Axis) (j : Fin 4) :
      EqOn (read M (N false) i j) (Cmod i j) (Local i) := by
    intro x hx
    have hEta : η (N false x) (push (N false) x (basis j)) =
        cut (rad x) * (((-x 3) * (basis j) 2 + x 2 * (basis j) 3) / (x 2^2 + x 3^2)) :=
      (hChartEta x ⟨hx.1.1.1,hx.1.2⟩).2 (basis j)
    have hDen : (rad x)^2 = x 2^2 + x 3^2 := by rw [rad,Complex.sq_norm,normSq_z4]
    have hRadius : norm2 (normRead x) = rad x := local_radius x
    have he0 : eta₀ (normRead x) = (-x 3) * cut (rad x) / (x 2^2 + x 3^2) := by
      unfold eta₀
      rw [hRadius,hDen]
      rfl
    have he1 : eta₁ (normRead x) = x 2 * cut (rad x) / (x 2^2 + x 3^2) := by
      unfold eta₁
      rw [hRadius,hDen]
      rfl
    have hEta' : η (N false x) (push (N false) x (basis j)) =
        (![0,0,eta₀ (normRead x),eta₁ (normRead x)] : Fin 4 → ℝ) j := by
      rw [hEta]
      fin_cases j <;> simp [basis,S4StereographicMetric.basis,he0,he1,add_comm] <;> ring
    have hm : M i (N false x) (push (N false) x (basis j)) =
        β i (N false x) (push (N false) x (basis j)) -
          (wℓ * η (N false x) (push (N false) x (basis j))) • H :=
      (hPreferred i hi (N false x) hx.2.1 (push (N false) x (basis j))).2
    have hr := hReadRef i hi j hx
    change β i (N false x) (push (N false) x (basis j)) = Cref i j x at hr
    change M i (N false x) (push (N false) x (basis j)) = _
    rw [hm,hr,hEta']
    fin_cases j <;> simp [Cref,Cmod]
  run_tac liftM (recordBoundary "B835_EXACT_COEFFICIENT_GERMS_ON_ACTUAL_PREFERRED_CHARTS")
  have hPointwise (line : ↥Axis → ℝ) (hLine : ∀ i, i ∈ Axis → ∀ y : E2,
      axisRead y ∈ U i →
      (fderiv ℝ (axisCoeff i 1) y (b₂ 0) - fderiv ℝ (axisCoeff i 0) y (b₂ 1)).im =
        (S4StereographicMetric.conformalFactor (emb y))^2 * line (axisChart false y)) :
      ∀ (y : ↥Axis) (z : Plane), (y : Sphere) ≠ S4RoundVolume.southPole →
        norm2 z < ε → z ≠ 0 →
        Jnorm z • (normFactor * (fM (tube (y,z)) - fRef (tube (y,z)))) =
          (((wℓ / (2 * Real.pi^2)) * line y * Ω z : ℝ) : ℂ) := by
    intro y zz hy hzz hzNe
    have hyRange : y ∈ Set.range (axisChart false) := by
      rw [hRange]
      exact hy
    obtain ⟨v,rfl⟩ := hyRange
    let x : E4 := put v zz
    have hxBase : base x = v := base_put v zz
    have hxNorm : normRead x = zz := normRead_put v zz
    have hx : x ∈ D := by
      change norm2 (normRead x) < ε
      rwa [hxNorm]
    have hp : N false x = tube (axisChart false v,zz) := by
      change tube (axisChart false (base x),normRead x) = _
      rw [hxBase,hxNorm]
    have hxReg : x ∈ reg4 := (z4_ne_iff x).mpr (hxNorm.symm ▸ hzNe)
    by_cases hNear : ‖z5 (N false x)‖ < ε₀
    · obtain ⟨hxW,hV⟩ := hCoverSmall (show ‖z5 (N false x)‖ < ε₀ from hNear)
      obtain ⟨i,hiI,hVi⟩ := Set.mem_iUnion₂.mp hV
      have hi : i ∈ Axis := hI i hiI
      obtain ⟨ht,htU,_,_,_⟩ := hAxisDown i i hi hi (N false x) ⟨hVi,hVi⟩
      have hFoot : retract ⟨N false x,ht⟩ = axisRead (base x) :=
        (extendAxis_apply retract ht).symm.trans (hProjN x hx).2
      have hFootU : axisRead (base x) ∈ U i := by
        rw [← hFoot]
        exact htU.1
      have hxLine : tanRead x ∈ Uaxis i := by
        simpa only [Uaxis,Set.mem_preimage,pairAxis_tanRead] using hFootU
      have hxLoc : x ∈ Local i := ⟨⟨⟨hx,hxW,hNear⟩,hxReg⟩,hVi,hxLine⟩
      have hRefDom : MapsTo (N false) (Local i) ((e i).baseSet ∩ regS) := by
        rw [(hTriv i).1]
        exact hLocalMaps i
      have hMV : wedge (read M (N false) i) x =
          ((fderiv ℝ tubeChart x).det * weight (tubeChart x)) • fM (N false x) :=
        (hPhysical (Local i) (N false) i false (hLocalOpen i) hNCont.contMDiffOn (hLocalMaps i) x hxLoc).2
      have hRV : wedge (read βlin (N false) i) x =
          ((fderiv ℝ tubeChart x).det * weight (tubeChart x)) • fRef (N false x) :=
        hRefPhysical (Local i) (N false) i false (hLocalOpen i) hNCont.contMDiffOn hRefDom x hxLoc
      have hB835 :=
        OriginalDiagNormalModelHasItsExactRelativeChernDensity.the_original_diagonal_normal_model_has_its_exact_relative_chern_density
          (Uaxis i) (eye i 0) (eye i 1) aCut cCut cut wℓ (hLineOpen i) (hEyeSmooth i 0) (hEyeSmooth i 1)
          haCut hCutOrder hCutSmooth hCutOne hCutZero
      have hValue : normFactor * (wedge (Cmod i) x - wedge (Cref i) x) =
          (((wℓ / (2 * Real.pi^2)) * (fderiv ℝ (eye i 1) (tanRead x) (1,0) -
            fderiv ℝ (eye i 0) (tanRead x) (0,1)) * Ω (normRead x) : ℝ) : ℂ) :=
        ((hB835.2.1 x hxLine).2 ((z4_ne_iff x).mp hxReg)).2
      have hl0 : DifferentiableAt ℝ (axisCoeff i 0) (pairAxis (tanRead x)) := by
        rw [pairAxis_tanRead]
        exact ((hAxisCoeff i 0).contDiffAt (((hU i).1.preimage hAxisSmooth.continuous).mem_nhds hFootU)).differentiableAt (by simp)
      have hl1 : DifferentiableAt ℝ (axisCoeff i 1) (pairAxis (tanRead x)) := by
        rw [pairAxis_tanRead]
        exact ((hAxisCoeff i 1).contDiffAt (((hU i).1.preimage hAxisSmooth.continuous).mem_nhds hFootU)).differentiableAt (by simp)
      have hCurl : fderiv ℝ (eye i 1) (tanRead x) (1,0) -
          fderiv ℝ (eye i 0) (tanRead x) (0,1) =
          (S4StereographicMetric.conformalFactor (emb v))^2 * line (axisChart false v) := by
        rw [axis_im_derivative (axisCoeff i 1) _ _ hl1, axis_im_derivative (axisCoeff i 0) _ _ hl0,
          pairAxis_tanRead,pairAxis_basis₀,pairAxis_basis₁, ← Complex.sub_im, hxBase]
        exact hLine i hi v (hxBase ▸ hFootU)
      rw [← wedge_on (hLocalOpen i) hxLoc (hReadMod i hi),
          ← wedge_on (hLocalOpen i) hxLoc (hReadRef i hi), hMV, hRV, hOrientation x hx,
          hCurl, hxNorm, hxBase, hp] at hValue
      have hj : (Real.cos (rad x))^2 * Real.sinc (rad x) = Jnorm zz := by
        rw [← local_radius x, show (x 2,x 3) = zz from hxNorm]
      rw [hj] at hValue
      exact scale_cancel normFactor _ _ _ _ _ _ _
        (pow_pos (S4StereographicMetric.conformalFactor_positive (emb v)) _) hValue
    · have hRad : ‖z5 (N false x)‖ = Real.sin (rad x) := (hChartEta x ⟨hx,hxReg⟩).1
      have hCutRad : cCut < rad x := sin_injective_order (norm_nonneg _) hCutHalf (by rw [← hRad,hSinC]; linarith)
      have hFarVal : fM (N false x) = fRef (N false x) := hModelFar _ (by linarith)
      have hΩ : Ω zz = 0 := by
        have hr : cCut < norm2 zz := by
          rw [← hxNorm,show norm2 (normRead x) = rad x from local_radius x]
          exact hCutRad
        exact show deriv cut (norm2 zz) / norm2 zz = 0 by rw [deriv_cut_zero hCutZero hr,zero_div]
      rw [hp] at hFarVal
      rw [hFarVal,hΩ]
      simp
  run_tac liftM (recordBoundary "NORMALIZED_B835_CORRECTION_IN_THE_ACTUAL_B912_TUBE")
  refine ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεHalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hProjSmooth,hProjVals,hProjQ,hTubeVals,hAxisChartVals,hCoordinates,hU,hAxisU,hOffAxis,
    hGSmooth,hGSU,hGId,hGMul,hGDeck,hPhase,hAxisUp,
    g0,E₀,e,hG0Smooth,hG0Formula,hG0Axis,hTriv,hUnitDet,hRead,hG0Id,hG0Mul,hG0SU,hAxisV,hAxisDown,
    B,hBSmooth,hBLie,hBPull,hBInverse,hBOverlap,
    W,B₀,a₀,hWOpen,hWAxis,hB₀Smooth,hB₀Read,hB₀Leibniz,hB₀Metric,
    hBetaSmooth,hBetaLie,hBetaOverlap,hBetaAxis,hLocalAxis,
    I,ε₀,χ,η,D₀,hI,hε₀,hε₀₁,hεLe,hCoverSmall,hχ,hχBound,hχOne,hχSupport,hη,hηZero,
    hPreferred,hFar,hMSmooth,hMLie,hMOverlap,
    Tg,fB,fM,hZeroT,hZeroDensity,hFSmoothB,hFSmoothM,hSignedSmooth,hBound,hTransition,hDivergence,hStereo,hPhysical,
    hB₀Smooth,hB₀Leibniz,referenceWedge,fRef,aCut,cCut,cut,hReferenceWedge,hReferenceVolume,
    hReferenceSmooth,hReferenceInt,hMMeasurable,haCut,hCutOrder,hCutε,hCutSmooth,hCutOne,hCutZero,
    hCutInner,hOffTube, ?_⟩
  intro line hLineInt hLine
  have hPoint := hPointwise line hLine
  have hOff (p : Sphere) (hp : p ∉ {p : Sphere | norm2 ((p : E5) 3,(p : E5) 4) < Real.sin ε}) : fM p = fRef p := by
    apply hOffTube p
    change ¬ norm2 ((p : E5) 3,(p : E5) 4) < Real.sin ε at hp
    rw [hSphereRad p] at hp
    exact hp
  have hIntegrated :=
    OriginalSmoothTubeModelCorrectionIntegratesOverTheActualAxis.the_original_smooth_tube_model_correction_integrates_over_the_actual_axis
      tube (axisChart false) hTubeVals (hAxisChartVals false) ε aCut cCut cut wℓ
      hε hεHalf haCut hCutOrder hCutε hCutSmooth hCutOne hCutZero line fRef fM
      hLineInt hReferenceInt hMMeasurable hOff hPoint
  exact ⟨hPoint,hIntegrated⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAngularModelHasTheActualTubeChargeCorrection
