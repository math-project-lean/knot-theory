import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian
import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientHasNativeRegularLocalInverses
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionReadbackInActualPhysicalCharts
import KnotHolonomy.ProofExecution20261113.OriginalLocalKillingCurvatureDataGiveTheActualCoverIntegral
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicWedgeDensityReadsInEveryNativeFrame

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 MeasureTheory
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeKillingReadbackGivesTheCoverChargeIntegral

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B911:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a8a7a0c8a3b8_B911_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B911" then
    IO.FS.withFile "B911_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S := S4StereographicMetric.S4
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → E4 → K
private abbrev weight := S4StereographicMetric.conformalDensity

private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def z5 (x : E5) : ℂ := (x 3 : ℂ) + (x 4 : ℂ) * Complex.I
private def unitNormal (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
private def normalMap (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * unitNormal z ^ n
private def angular (n : ℕ) (x : E4) : E4 :=
  !₂[x 0, x 1, (normalMap n (z4 x)).re, (normalMap n (z4 x)).im]
private def regular : Set E4 := {x | z4 x ≠ 0}

private def killing (ell : ℕ) (x : E4) : K :=
  if z4 x = 0 then 1 else
    Matrix.diagonal ![unitNormal (z4 x) ^ (-(ell : ℤ)), unitNormal (z4 x) ^ ell]

private theorem z4_smooth : ContDiff ℝ ∞ z4 := by
  have hp (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => x i) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : E4 →L[ℝ] ℝ).contDiff
  exact (Complex.ofRealCLM.contDiff.comp (hp 2)).add
    ((Complex.ofRealCLM.contDiff.comp (hp 3)).mul contDiff_const)

private theorem regular_open : IsOpen regular :=
  isOpen_ne_fun z4_smooth.continuous continuous_const

private theorem unit_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ unitNormal z := by
  have hR : ContDiffAt ℝ ∞ (fun t : ℂ => (‖t‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℂ hz)
  unfold unitNormal
  simp only [div_eq_mul_inv]
  exact (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z)).mul
    (hR.fun_inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))

private theorem killing_smooth (ell : ℕ) : ContDiffOn ℝ ∞ (killing ell) regular := by
  intro x hx
  have hz : z4 x ≠ 0 := hx
  have hu : unitNormal (z4 x) ≠ 0 :=
    div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have hPos : ContDiffAt ℝ ∞ (fun y : E4 => unitNormal (z4 y) ^ ell) x :=
    ((unit_smooth hz).comp x z4_smooth.contDiffAt).pow ell
  have hNeg : ContDiffAt ℝ ∞ (fun y : E4 => (unitNormal (z4 y) ^ ell)⁻¹) x :=
    hPos.fun_inv (pow_ne_zero ell hu)
  let diag : E4 → K := fun y =>
    Matrix.diagonal ![(unitNormal (z4 y) ^ ell)⁻¹, unitNormal (z4 y) ^ ell]
  have hDiag : ContDiffAt ℝ ∞ diag x := by
    refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · simpa [diag, Matrix.diagonal_apply] using hNeg
    · simpa [diag, Matrix.diagonal_apply] using
        (contDiffAt_const (c := (0 : ℂ)) (x := x) (𝕜 := ℝ) (n := ∞))
    · simpa [diag, Matrix.diagonal_apply] using
        (contDiffAt_const (c := (0 : ℂ)) (x := x) (𝕜 := ℝ) (n := ∞))
    · simpa [diag, Matrix.diagonal_apply] using hPos
  apply ContDiffAt.contDiffWithinAt
  apply hDiag.congr_of_eventuallyEq
  filter_upwards [regular_open.mem_nhds hx] with y hy
  have hy' : z4 y ≠ 0 := hy
  simp [killing, diag, hy', zpow_neg]

private abbrev X := E4
private abbrev S4 := S
private abbrev Mat := K
private abbrev b := S4StereographicMetric.basis
private abbrev σ := S4StereographicMetric.sphereMap
private abbrev τ := S4StereographicMetric.nativeTangent

private abbrev dir (i : Fin 4) (f : X → Mat) (x : X) : Mat := fderiv ℝ f x (b i)
private abbrev skewDerivative (A : OneForm) (i j : Fin 4) (x : X) : Mat :=
  dir i (A j) x - dir j (A i) x
private abbrev curvature (A : OneForm) (i j : Fin 4) (x : X) : Mat :=
  skewDerivative A i j x + A i x * A j x - A j x * A i x
private abbrev wedgeDensity (A : OneForm) (x : X) : ℂ := (2 : ℂ) * Matrix.trace
  (curvature A 0 1 x * curvature A 2 3 x - curvature A 0 2 x * curvature A 1 3 x +
    curvature A 0 3 x * curvature A 1 2 x)

private def matrixEntry (i j : Fin 2) : Mat →L[ℝ] ℂ :=
  (show Mat →ₗ[ℝ] ℂ from
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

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


private abbrev zS (p : S) : ℂ := z5 (p : E5)
private abbrev regularS : Set S := {p | zS p ≠ 0}

private abbrev ρ (c : Bool) : OpenPartialHomeomorph S X :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem normal4_re (x : X) : (z4 x).re = x 2 := by simp [z4, Complex.mul_re]
private theorem normal4_im (x : X) : (z4 x).im = x 3 := by simp [z4, Complex.mul_im]
private theorem normal5_re (x : E5) : (z5 x).re = x 3 := by simp [z5, Complex.mul_re]
private theorem normal5_im (x : E5) : (z5 x).im = x 4 := by simp [z5, Complex.mul_im]

private abbrev CoverValues (ν : ℕ) (q : ContinuousMap S S) : Prop :=
  ∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧
    (q p : E5) 1 = (p : E5) 1 ∧ (q p : E5) 2 = (p : E5) 2 ∧ zS (q p) = normalMap ν (zS p)

private theorem chart_commutes (ν ell : ℕ) (hEll : 0 < 2 * ell) (hLt : 2 * ell < ν)
    (q : ContinuousMap S S) (hq : CoverValues ν q) :
    ∀ c x, q (σ c x) = σ c (angular ν x) := by
  obtain ⟨Q4,Q5,_q3,q4,_ho4,_hs4,_ho5,_hs5,hQ4,hQ5,_hS,_hR,_h3,hq4,
      _h3o,_h3s,_h4o,_h4s,hComm,_⟩ :=
    OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts.the_original_sphere_angular_quotient_commutes_with_its_two_native_charts
      ν ell hEll hLt
  have hFour (x : X) : Q4 x = angular ν x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change Q4 x 0 = x 0
      exact (hQ4 x).1
    · change Q4 x 1 = x 1
      exact (hQ4 x).2.1
    · change Q4 x 2 = (normalMap ν (z4 x)).re
      have he : z4 (Q4 x) = normalMap ν (z4 x) := (hQ4 x).2.2.1
      simpa only [normal4_re] using congrArg Complex.re he
    · change Q4 x 3 = (normalMap ν (z4 x)).im
      have he : z4 (Q4 x) = normalMap ν (z4 x) := (hQ4 x).2.2.1
      simpa only [normal4_im] using congrArg Complex.im he
  have hSphere (p : S) : q p = q4 p := by
    apply Subtype.ext
    refine (show (q p : E5) = Q5 (p : E5) from ?_).trans (hq4 p).symm
    have hp := hq p
    have hP := hQ5 (p : E5)
    have he : z5 (q p : E5) = z5 (Q5 (p : E5)) := hp.2.2.2.trans hP.2.2.2.1.symm
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hp.1.trans hP.1.symm
    · exact hp.2.1.trans hP.2.1.symm
    · exact hp.2.2.1.trans hP.2.2.1.symm
    · change (q p : E5) 3 = Q5 (p : E5) 3
      simpa only [normal5_re] using congrArg Complex.re he
    · change (q p : E5) 4 = Q5 (p : E5) 4
      simpa only [normal5_im] using congrArg Complex.im he
  intro c x
  exact (hSphere (σ c x)).trans ((hComm c x).trans (congrArg (σ c) (hFour x)))

private structure CoverGeometry (q : ContinuousMap S S) : Prop where
  sphereOpen : IsOpen regularS
  mapsRegular : ∀ p : S, q p ∈ regularS ↔ p ∈ regularS
  chartRead : ∀ c p, p ∈ regularS →
    p ∈ (ρ c).source ∧ ρ c p ∈ regular ∧ σ c (ρ c p) = p ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ (ρ c) p
  smooth : ContMDiffOn (𝓡 4) (𝓡 4) ∞ q regularS

private theorem actualGeometry (ν ell : ℕ) (hEll : 0 < 2 * ell) (hLt : 2 * ell < ν)
    (q : ContinuousMap S S) (hq : CoverValues ν q) : CoverGeometry q := by
  have h :=
    OriginalSphereAngularQuotientHasNativeRegularLocalInverses.the_original_sphere_angular_quotient_has_native_regular_local_inverses
      ν ell hEll hLt q hq
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

private theorem sigma_preimage (c : Bool) : σ c ⁻¹' regularS = regular :=
  (OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{0}).2.2.1 c

private theorem sigma_regular (c : Bool) (x : X) :
    σ c x ∈ regularS ↔ x ∈ regular := Set.ext_iff.mp (sigma_preimage c) x

private theorem smoothStereo (c : Bool) (D : Set X) :
    ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ (σ c) D :=
  (S4StereographicMetric.sphereMap_smooth c ∞).contMDiffOn

private theorem quotient_image_regular (ν : ℕ) {q : ContinuousMap S S} (G : CoverGeometry q)
    (h : ∀ c x, q (σ c x) = σ c (angular ν x)) (c : Bool) (x : X) (hx : x ∈ regular) :
    angular ν x ∈ regular := by
  apply (sigma_regular c _).mp
  rw [← h c x]
  exact (G.mapsRegular _).2 ((sigma_regular c x).2 hx)

private theorem sphere_normal (c : Bool) (x : X) :
    zS (σ c x) = (S4StereographicMetric.conformalFactor x : ℂ) * z4 x := by
  cases c <;>
    change ((2 * x 2 / S4StereographicMetric.denominator x : ℝ) : ℂ) +
      ((2 * x 3 / S4StereographicMetric.denominator x : ℝ) : ℂ) * Complex.I =
      ((2 / S4StereographicMetric.denominator x : ℝ) : ℂ) *
        ((x 2 : ℂ) + (x 3 : ℂ) * Complex.I)
  all_goals push_cast; ring

private theorem unit_positive_scale (t : ℝ) (ht : 0 < t) (z : ℂ) :
    unitNormal ((t : ℂ) * z) = unitNormal z := by
  unfold unitNormal
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.ofReal_mul]
  exact mul_div_mul_left z (‖z‖ : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))

private abbrev nativeKilling (ell : ℕ) (p : S) : Mat :=
  if zS p = 0 then 1 else
    Matrix.diagonal ![unitNormal (zS p) ^ (-(ell : ℤ)), unitNormal (zS p) ^ ell]

private abbrev dk (ell : ℕ) (p : S) (v : TangentSpace (𝓡 4) p) : Mat :=
  Matrix.of (fun a c : Fin 2 =>
    (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun y => nativeKilling ell y a c) p v))

private theorem killing_in_chart (ell : ℕ) (c : Bool) (x : X) (hx : x ∈ regular) :
    nativeKilling ell (σ c x) = killing ell x := by
  have hp : zS (σ c x) ≠ 0 := (sigma_regular c x).2 hx
  have hr : z4 x ≠ 0 := hx
  have he : unitNormal (zS (σ c x)) = unitNormal (z4 x) := by
    rw [sphere_normal]
    exact unit_positive_scale _ (S4StereographicMetric.conformalFactor_positive x) _
  simp only [nativeKilling, killing, hp, hr, ite_false, he]

private theorem killing_native_smooth {q : ContinuousMap S S} (G : CoverGeometry q) (ell : ℕ)
    (a b' : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => nativeKilling ell p a b') regularS := by
  intro p hp
  have hRead := G.chartRead false p hp
  have hG := ((matrixEntry a b').contDiff.comp_contDiffOn (killing_smooth ell)).contDiffAt
    (regular_open.mem_nhds hRead.2.1)
  have hComp := hG.contMDiffAt.comp p hRead.2.2.2
  apply ContMDiffAt.contMDiffWithinAt
  apply hComp.congr_of_eventuallyEq
  filter_upwards [G.sphereOpen.mem_nhds hp] with z hz
  have h := G.chartRead false z hz
  have he : nativeKilling ell z = killing ell (ρ false z) := calc
    nativeKilling ell z = nativeKilling ell (σ false (ρ false z)) :=
      congrArg (nativeKilling ell) h.2.2.1.symm
    _ = _ := killing_in_chart ell false _ h.2.1
  exact congrArg (matrixEntry a b') he

private theorem killing_chart_deriv {q : ContinuousMap S S} (G : CoverGeometry q) (ell : ℕ)
    (c : Bool) (x : X) (hx : x ∈ regular) (i : Fin 4) :
    dir i (killing ell) x = dk ell (σ c x) (τ c x (b i)) := by
  have hN : MDifferentiableAt 𝓘(ℝ,X) (𝓡 4) (σ c) x :=
    (S4StereographicMetric.sphereMap_smooth c ∞).contMDiffAt.mdifferentiableAt (by simp)
  have hK (r s : Fin 2) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun p => nativeKilling ell p r s) (σ c x) :=
    ((killing_native_smooth G ell r s).contMDiffAt
      (G.sphereOpen.mem_nhds ((sigma_regular c x).2 hx))).mdifferentiableAt (by simp)
  have he : killing ell =ᶠ[𝓝 x] nativeKilling ell ∘ σ c := by
    filter_upwards [regular_open.mem_nhds hx] with y hy
    exact (killing_in_chart ell c y hy).symm
  have hGDiff : DifferentiableAt ℝ (killing ell) x :=
    ((killing_smooth ell).contDiffAt (regular_open.mem_nhds hx)).differentiableAt (by simp)
  have hSmooth : DifferentiableAt ℝ (nativeKilling ell ∘ σ c) x :=
    hGDiff.congr_of_eventuallyEq he.symm
  calc
    dir i (killing ell) x = dir i (nativeKilling ell ∘ σ c) x :=
      congrArg (fun L : X →L[ℝ] Mat => L (b i)) he.fderiv_eq
    _ = _ := matrix_derivative_read hN hK hSmooth (b i)

run_cmd recordBoundary "ORIGINAL_DEGREE_MAP_KILLING_PHASE_AND_PHYSICAL_DERIVATIVE"



private abbrev CovectorFamily := (p : S) → TangentSpace (𝓡 4) p →L[ℝ] Mat

private abbrev nativeRead (C : CovectorFamily) (N : X → S) : OneForm :=
  fun j x => C (N x) (mfderiv 𝓘(ℝ,X) (𝓡 4) N x (b j))

private abbrev stereoRead (C : CovectorFamily) (c : Bool) : OneForm :=
  fun j x => C (σ c x) (τ c x (b j))

private abbrev pull (Q : X → X) (C : OneForm) (i : Fin 4) (x : X) : Mat :=
  ∑ j : Fin 4, (fderiv ℝ Q x (b i)) j • C j (Q x)

private abbrev SmoothEvaluations (W : Set S) (C : CovectorFamily) : Prop := ∀ a c : Fin 2,
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : TangentBundle (𝓡 4) S => C t.proj t.snd a c)
      ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' (W ∩ regularS))

private structure CoefficientRead (W : Set S) (C : CovectorFamily) : Prop where
  chart : ∀ c i, ContDiffOn ℝ ∞ (stereoRead C c i) (σ c ⁻¹' (W ∩ regularS))
  comp : ∀ (D V : Set X) (N P : X → S) (Q : X → X), IsOpen D → IsOpen V →
    ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ N D → ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ P V →
    ContDiffOn ℝ ∞ Q D → MapsTo Q D V → EqOn N (P ∘ Q) D →
    ∀ x ∈ D, ∀ i, nativeRead C N i x = pull Q (nativeRead C P) i x

private theorem coefficientRead (W : Set S) (hW : IsOpen W) (C : CovectorFamily)
    (hC : SmoothEvaluations W C) : CoefficientRead W C := by
  let U : Unit → Set S := fun _ => W
  let g : Unit → Unit → S → Mat := fun _ _ _ => 1
  let B : Unit → CovectorFamily := fun _ => C
  have hSmooth (i j : Unit) (a c : Fin 2) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => g i j p a c) (U i ∩ U j) :=
    contMDiffOn_const
  have hInv (i j : Unit) (p : S) (_ : p ∈ U i ∩ U j) :
      g i j p * g j i p = 1 ∧ g j i p * g i j p = 1 := by simp [g]
  have hLaw (i j : Unit) (p : S) (_ : p ∈ (U i ∩ U j) ∩ regularS)
      (v : TangentSpace (𝓡 4) p) :
      Matrix.of (fun a c : Fin 2 =>
        (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun y => g i j y a c) p v)) =
        g i j p * B i p v - B j p v * g i j p := by
    apply Matrix.ext
    intro a c
    simp [g, B]
    rfl
  have hP :=
    (OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{0}).2.2.2.2.2
      Unit U g B (fun _ => hW) (fun _ => hC) hSmooth hInv hLaw
  constructor
  · intro c i
    let V := σ c ⁻¹' (W ∩ regularS)
    have hV : IsOpen V :=
      (hW.inter (OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{0}).2.1).preimage
        (S4StereographicMetric.sphereMap_smooth c ∞).continuous
    exact hP.1 V (σ c) () hV (smoothStereo c V) (fun _ hx => hx) i
  · intro D V N P Q hD hV hN hPsm hQ hMap hEq
    exact hP.2.2 D V N P Q () hD hV hN hPsm hQ hMap hEq

private theorem cover_pull_read {q : ContinuousMap S S} (G : CoverGeometry q)
    (ν : ℕ) (hComm : ∀ c x, q (σ c x) = σ c (angular ν x))
    (hQ : ContDiffOn ℝ ∞ (angular ν) regular)
    {W : Set S} {C : CovectorFamily} (R : CoefficientRead W C)
    (c : Bool) {D : Set X} (hD : IsOpen D) (hDreg : D ⊆ regular)
    (hV : IsOpen (σ c ⁻¹' (W ∩ regularS))) (hMap : MapsTo (angular ν) D (σ c ⁻¹' (W ∩ regularS)))
    (x : X) (hx : x ∈ D) (i : Fin 4) :
    C (q (σ c x)) (mfderiv (𝓡 4) (𝓡 4) q (σ c x) (τ c x (b i))) =
      pull (angular ν) (stereoRead C c) i x := by
  let N : X → S := q ∘ σ c
  let V := σ c ⁻¹' (W ∩ regularS)
  have hN : ContMDiffOn 𝓘(ℝ,X) (𝓡 4) ∞ N D :=
    G.smooth.comp (smoothStereo c D) (fun y hy => (sigma_regular c y).2 (hDreg hy))
  have he : EqOn N (σ c ∘ angular ν) D := fun y _ => hComm c y
  have hB := R.comp D V N (σ c) (angular ν)
    hD hV hN (smoothStereo c V) (hQ.mono hDreg) hMap he x hx i
  have hqA : MDifferentiableAt (𝓡 4) (𝓡 4) q (σ c x) :=
    (G.smooth.contMDiffAt (G.sphereOpen.mem_nhds ((sigma_regular c x).2 (hDreg hx)))).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ,X) (𝓡 4) (σ c) x :=
    (S4StereographicMetric.sphereMap_smooth c ∞).contMDiffAt.mdifferentiableAt (by simp)
  have hChain := mfderiv_comp_apply x hqA hs (b i)
  exact (congrArg (C (q (σ c x))) hChain).symm.trans hB

private theorem down_measurable {down : S → ℂ} (hOpen : IsOpen regularS)
    (hSmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ down regularS)
    (hZero : ∀ p, p ∉ regularS → down p = 0) :
    let _ : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
    Measurable down := by
  let _ : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S := S4RoundVolume.borelSpace
  refine measurable_of_restrict_of_restrict_compl hOpen.measurableSet
    ((continuousOn_iff_continuous_domRestrict.mp hSmooth.continuousOn).measurable) ?_
  have he : (regularSᶜ).domRestrict down = fun _ => (0 : ℂ) :=
    funext fun p => hZero p p.2
  rw [he]
  exact measurable_const

run_cmd recordBoundary "ORIGINAL_NATIVE_COVARIANT_CHAIN_AND_LOWER_MEASURABILITY"


theorem the_original_native_Killing_readback_gives_the_cover_charge_integral :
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
let E5 := S4StereographicMetric.E5;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun p : S4 => ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I;
let O₄ : Set E4 := {x : E4 | z4 x ≠ 0};
let O : Set S4 := {p : S4 | z5 p ≠ 0};
let normal := fun (ν : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν;
let Q := fun (ν : ℕ) (x : E4) =>
  (!₂[x 0,x 1,(normal ν (z4 x)).re,(normal ν (z4 x)).im] : E4);
let read := fun (C : (p : S4) → V p →L[ℝ] Mat) (c : Bool)
    (i : Fin 4) (x : E4) => C (σ c x) (S4StereographicMetric.nativeTangent c x (b i));
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let Kill := fun z : ℂ =>
    if z = 0 then (1 : Mat) else
      Matrix.diagonal ![(z / (‖z‖ : ℂ)) ^ (-(ell : ℤ)),(z / (‖z‖ : ℂ)) ^ ell];
  let k := fun p : S4 => Kill (z5 p);
  let dk := fun (p : S4) (v : V p) => Matrix.of (fun a c : Fin 2 =>
    (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun y => k y a c) p v));
  ∀ (q : ContinuousMap S4 S4) (U : S4 → Set S4) (s : S4 → Frame)
    (B : S4 → (p : S4) → V p →L[ℝ] Mat) (down : S4 → ℂ),
    let W := fun i => q '' U i;
    (∀ p : S4, (q p : E5) 0 = (p : E5) 0 ∧
      (q p : E5) 1 = (p : E5) 1 ∧ (q p : E5) 2 = (p : E5) 2 ∧
      z5 (q p) = normal ν (z5 p)) →
    IsOpenMap q →
    (∀ p ∈ O, ∃ i, p ∈ U i) →
    (∀ i, IsOpen (U i) ∧ Smooth (U i) (s i) ∧ Unitary (U i) (s i)) →
    (∀ i a c, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun t : TangentBundle (𝓡 4) S4 => B i t.proj t.snd a c)
      ((fun t : TangentBundle (𝓡 4) S4 => t.proj) ⁻¹' (W i ∩ O))) →
    (∀ i p, p ∈ U i ∩ O → ∀ v : V p,
      Γ (s i) p v =
        k p * B i (q p) (mfderiv (𝓡 4) (𝓡 4) q p v) * (k p).conjTranspose -
          dk p v * (k p).conjTranspose) →
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ down O →
    (∀ p, p ∉ O → down p = 0) →
    (∀ c i x, x ∈ O₄ → σ c x ∈ W i →
      value (read (B i) c) x = S4StereographicMetric.conformalDensity x • down (σ c x)) →
    (∀ c x, q (σ c x) = σ c (Q ν x)) ∧
    MeasureTheory.Integrable density μ ∧ MeasureTheory.Integrable down μ ∧
    (∀ p ∈ O, density p = (ν : ℂ) * down (q p)) ∧
    (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, density p ∂μ) =
      (ν : ℂ) * ((1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, down p ∂μ)) := by
  intro E A hA hC Sphere Vec Kcurv wedge wedgeForm density hWedge hDensity E4' Mat' basis σmap μ
    Frame Smooth Unitary Γ d F value E5' z4Expr z5Expr O₄ O normal Q readExpr
    ν ell hEll hLt Kill k dkExpr q U s B down W hCoverValues hOpenMap hCover hU hB hNative
    hDownSmooth hDownZero hDownRead
  let _ : MeasurableSpace Sphere := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace Sphere := S4RoundVolume.borelSpace
  have hComm := chart_commutes ν ell hEll hLt q hCoverValues
  have geo := actualGeometry ν ell hEll hLt q hCoverValues
  have hQ : ContDiffOn ℝ ∞ (angular ν) regular :=
    (OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian.1 ν).1
  have hUp :=
    OriginalIntrinsicWedgeDensityReadsInEveryNativeFrame.the_original_intrinsic_wedge_density_reads_in_every_native_frame.{u}
      E A hA hC wedgeForm density hWedge hDensity
  have hInt : Integrable density μ := hUp.2.1
  have hW (i : S) : IsOpen (W i) := hOpenMap (U i) (hU i).1
  have hReads (i : S) : CoefficientRead (W i) (B i) :=
    coefficientRead (W i) (hW i) (B i) (hB i)
  have hMeas : AEStronglyMeasurable down μ :=
    (down_measurable geo.sphereOpen hDownSmooth hDownZero).aestronglyMeasurable
  obtain ⟨q', _hOpen', _hSurj', hComm', hTransfer⟩ :=
    OriginalLocalKillingCurvatureDataGiveTheActualCoverIntegral.the_original_local_Killing_curvature_data_give_the_actual_cover_integral
      ν ell hEll hLt
  have hSame (p : S) (hp : p ∈ regularS) : q' p = q p := by
    let x := ρ false p
    have hpx : σ false x = p := (geo.chartRead false p hp).2.2.1
    calc
      q' p = q' (σ false x) := congrArg q' hpx.symm
      _ = σ false (angular ν x) := hComm' false x
      _ = q (σ false x) := (hComm false x).symm
      _ = q p := congrArg q hpx
  have hOut := hTransfer density down hMeas (by
    intro c x hx
    have hxS : σ c x ∈ regularS := (sigma_regular c x).2 hx
    obtain ⟨i, hi⟩ := hCover (σ c x) hxS
    let D := σ c ⁻¹' (U i ∩ regularS)
    let V := σ c ⁻¹' (W i ∩ regularS)
    let CUp : OneForm := fun l y => Γ (s i) (σ c y) (τ c y (b l))
    let CDown := stereoRead (B i) c
    have hD : IsOpen D := ((hU i).1.inter geo.sphereOpen).preimage
      (S4StereographicMetric.sphereMap_smooth c ∞).continuous
    have hV : IsOpen V := ((hW i).inter geo.sphereOpen).preimage
      (S4StereographicMetric.sphereMap_smooth c ∞).continuous
    have hxD : x ∈ D := ⟨hi,hxS⟩
    have hDreg : D ⊆ regular := fun y hy => (sigma_regular c y).mp hy.2
    have hVreg : V ⊆ regular := fun y hy => (sigma_regular c y).mp hy.2
    have hQMap : MapsTo (angular ν) D V := by
      intro y hy
      change σ c (angular ν y) ∈ W i ∩ regularS
      rw [← hComm c y]
      exact ⟨⟨σ c y,hy.1,rfl⟩, (geo.mapsRegular (σ c y)).2 hy.2⟩
    refine ⟨D,V,CUp,CDown,hD,hV,hxD,hDreg,hVreg,hQMap,(hReads i).chart c,?_,?_,?_⟩
    · intro y hy l
      have hyR : y ∈ regular := hDreg hy
      have hPull := cover_pull_read geo ν hComm hQ (hReads i) c hD hDreg hV hQMap y hy l
      have hDerivative := killing_chart_deriv geo ell c y hyR l
      have hK := killing_in_chart ell c y hyR
      have hNat := hNative i (σ c y) hy (τ c y (b l))
      change CUp l y =
        nativeKilling ell (σ c y) *
          (B i (q (σ c y)) (mfderiv (𝓡 4) (𝓡 4) q (σ c y) (τ c y (b l)))) *
            (nativeKilling ell (σ c y)).conjTranspose -
          dk ell (σ c y) (τ c y (b l)) * (nativeKilling ell (σ c y)).conjTranspose at hNat
      rw [hK, hPull, ← hDerivative] at hNat
      exact hNat
    · intro y hy
      have hu := hUp.2.2 (U i) (s i) c (hU i).1 (hU i).2.1 (hU i).2.2
      exact hu.2.2 y hy.1
    · intro y hy
      exact hDownRead c i y (hVreg hy) hy.1)
  refine ⟨hComm,hInt,hOut.2.1.mp hInt,?_,hOut.2.2⟩
  intro p hp
  exact (hOut.1 p hp).trans (congrArg (fun y : S => (ν : ℂ) * down y) (hSame p hp))


run_cmd recordBoundary "EXACT_NATIVE_KILLING_COVER_INTEGRAL"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNativeKillingReadbackGivesTheCoverChargeIntegral
