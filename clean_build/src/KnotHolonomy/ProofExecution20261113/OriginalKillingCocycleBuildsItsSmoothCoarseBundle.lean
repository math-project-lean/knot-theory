import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch
import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalSmoothSU2TransitionsBuildTheirNativeSphereBundle
import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisTubeHasItsSmoothRetraction
import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientHasNativeRegularLocalInverses

noncomputable section
open Set Bundle Manifold KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013 Filter Function
open scoped Manifold ContDiff _root_.Topology InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalKillingCocycleBuildsItsSmoothCoarseBundle

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B854:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_534c2197f133_B854_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B854" then
    IO.FS.withFile "B854_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev E5 := RoundS4CyclicGeometry.E5
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def normal5 (x : E5) : ℂ := (x 3 : ℂ) + (x 4 : ℂ) * Complex.I

private def unitCoord (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private def killEntries (ell : ℕ) (z : ℂ) : Fin 2 → ℂ :=
  ![unitCoord z ^ (-(ell : ℤ)),unitCoord z ^ ell]

private def killing (ell : ℕ) (z : ℂ) : Mat :=
  if z = 0 then 1 else Matrix.diagonal (killEntries ell z)

private def conjugate (K M : Mat) : Mat := K.conjTranspose * M * K

private theorem axis_iff_normal_zero (x : Sphere) :
    x ∈ RoundS4CyclicGeometry.axis ↔ normal5 (x : E5) = 0 := by
  change ((x : E5) 3 = 0 ∧ (x : E5) 4 = 0) ↔ normal5 (x : E5) = 0
  rw [Complex.ext_iff]
  simp [normal5,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]

private theorem normal5_rotation (θ : ℝ) (x : E5) :
    normal5 (RoundS4CyclicGeometry.ambientRotate θ x) =
      Complex.exp ((θ : ℂ) * Complex.I) * normal5 x := by
  change ((Real.cos θ * x 3 - Real.sin θ * x 4 : ℝ) : ℂ) +
    ((Real.sin θ * x 3 + Real.cos θ * x 4 : ℝ) : ℂ) * Complex.I =
      Complex.exp ((θ : ℂ) * Complex.I) * ((x 3 : ℂ) + (x 4 : ℂ) * Complex.I)
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  push_cast
  linear_combination -(Complex.sin (θ : ℂ) * (x 4 : ℂ)) * Complex.I_sq

private theorem original_power_angle (ν r : ℕ) :
    Complex.exp (((r : ℝ) * (2 * Real.pi / (ν : ℝ)) : ℝ) * Complex.I) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ)) ^ r := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem sphere_rotate_normal (ν r : ℕ) (x : Sphere) :
    normal5 (RoundS4CyclicGeometry.sphereRotate ((r : ℝ) * (2 * Real.pi / (ν : ℝ))) x : E5) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ)) ^ r * normal5 (x : E5) := by
  change normal5 (RoundS4CyclicGeometry.ambientRotate ((r : ℝ) * (2 * Real.pi / (ν : ℝ))) (x : E5)) = _
  rw [normal5_rotation, original_power_angle]

private theorem su2_star_mul (K : Mat) (hK : K ∈ SU2) : Kᴴ * K = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hK).1

private theorem su2_mul_star (K : Mat) (hK : K ∈ SU2) : K * Kᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hK).1

private theorem su2_adjoint (K : Mat) (hK : K ∈ SU2) : Kᴴ ∈ SU2 :=
  ((⟨K,hK⟩ : SU2)⁻¹).property

private theorem conjugate_su2 (K M : Mat) (hK : K ∈ SU2) (hM : M ∈ SU2) : conjugate K M ∈ SU2 :=
  SU2.mul_mem (SU2.mul_mem (su2_adjoint K hK) hM) hK

private theorem conjugate_one (K : Mat) (hK : K ∈ SU2) : conjugate K 1 = 1 := by
  rw [conjugate,mul_one,su2_star_mul K hK]

private theorem conjugate_mul (K P Q : Mat) (hK : K ∈ SU2) :
    conjugate K P * conjugate K Q = conjugate K (P * Q) := by
  calc
    _ = Kᴴ * P * (K * Kᴴ) * Q * K := by simp only [conjugate,mul_assoc]
    _ = _ := by rw [su2_mul_star K hK, mul_one,conjugate,mul_assoc Kᴴ P Q]

private theorem conjugate_rotated (U K P : Mat) (hU : U ∈ SU2) :
    conjugate (U * K) (U * P * Uᴴ) = conjugate K P := by
  calc
    _ = Kᴴ * (Uᴴ * U) * P * (Uᴴ * U) * K := by simp only [conjugate,Matrix.conjTranspose_mul,mul_assoc]
    _ = _ := by rw [su2_star_mul U hU,mul_one,mul_one,conjugate]

private theorem killing_one (ell : ℕ) : killing ell 1 = 1 := by
  have h : (![ (1 : ℂ),1] : Fin 2 → ℂ) = 1 := by
    funext i
    fin_cases i <;> rfl
  simp [killing,killEntries,unitCoord,h]

private theorem killing_powers {ell : ℕ} {ζ : ℂ} {τ : Mat} (hζ : ζ ≠ 0)
    (hStep : ∀ z, z ≠ 0 → killing ell (ζ * z) = τ * killing ell z)
    {z : ℂ} (hz : z ≠ 0) (r : ℕ) :
    killing ell (ζ ^ r * z) = τ ^ r * killing ell z := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ' ζ,mul_assoc,hStep _ (mul_ne_zero (pow_ne_zero _ hζ) hz),ih,pow_succ' τ,mul_assoc]

private theorem killing_preserves_diagonal (ell : ℕ) (z : ℂ) (hUnit : killing ell z ∈ SU2)
    (t : Fin 2 → ℂ) : conjugate (killing ell z) (Matrix.diagonal t) = Matrix.diagonal t := by
  have hC : Matrix.diagonal t * killing ell z = killing ell z * Matrix.diagonal t := by
    by_cases hz : z = 0
    · simp [killing,hz]
    · rw [killing,ite_eq_right hz]
      exact (Matrix.commute_diagonal t (killEntries ell z)).eq
  rw [conjugate,mul_assoc,hC,← mul_assoc,su2_star_mul _ hUnit,one_mul]

run_cmd recordBoundary "EXACT_KILLING_CONJUGATION_AND_ROTATION_ORBIT"

private def normalCLM : E5 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 3) + (EuclideanSpace.proj 4).smulRight Complex.I

private theorem normal_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p : Sphere => normal5 (p : E5)) :=
  normalCLM.contDiff.comp_contMDiff contMDiff_coe_sphere

private theorem killing_smoothAt (ell : ℕ) {z : ℂ} (hz : z ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun w => killing ell w i j) z := by
  have hAbs : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℂ hz)
  have hAbsNe : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hInvAbs := (contDiffAt_inv ℝ hAbsNe).comp z hAbs
  have hUnit : ContDiffAt ℝ ∞ unitCoord z := by
    change ContDiffAt ℝ ∞ (fun w : ℂ => w / (‖w‖ : ℂ)) z
    simp only [div_eq_mul_inv]
    exact contDiffAt_id.mul hInvAbs
  have hPow := hUnit.pow ell
  have hNe : unitCoord z ^ ell ≠ 0 := pow_ne_zero _ (div_ne_zero hz hAbsNe)
  have hNeg := (contDiffAt_inv ℝ hNe).comp z hPow
  have hEvent : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 := isOpen_compl_singleton.mem_nhds hz
  by_cases hij : i = j
  · subst j
    fin_cases i
    · apply hNeg.congr_of_eventuallyEq
      filter_upwards [hEvent] with w hw
      simp [killing,killEntries,hw,zpow_neg]
    · apply hPow.congr_of_eventuallyEq
      filter_upwards [hEvent] with w hw
      simp [killing,killEntries,hw]
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hEvent] with w hw
    rw [killing,ite_eq_right hw]
    exact Matrix.diagonal_apply_ne _ hij

private theorem complex_mul_smoothAt {f g : Sphere → ℂ} {p : Sphere}
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f p) (hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ g p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => f x * g x) p :=
  (show ContDiff ℝ ∞ (fun w : ℂ × ℂ => w.1 * w.2) from contDiff_mul).comp_contMDiffAt (hf.prodMk_space hg)

private abbrev EntrySmoothAt (f : Sphere → Mat) (p : Sphere) : Prop :=
  ∀ i j, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => f q i j) p

private theorem entries_mul {f g : Sphere → Mat} {p : Sphere} (hf : EntrySmoothAt f p)
    (hg : EntrySmoothAt g p) : EntrySmoothAt (fun x => f x * g x) p := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact (complex_mul_smoothAt (hf i 0) (hg 0 j)).add (complex_mul_smoothAt (hf i 1) (hg 1 j))

private theorem entries_adjoint {f : Sphere → Mat} {p : Sphere} (hf : EntrySmoothAt f p) :
    EntrySmoothAt (fun x => (f x)ᴴ) p := by
  intro i j
  exact (Complex.conjCLE.toContinuousLinearMap.contMDiffAt).comp p (hf j i)

private theorem entries_conjugate {K g : Sphere → Mat} {p : Sphere}
    (hK : EntrySmoothAt K p) (hg : EntrySmoothAt g p) :
    EntrySmoothAt (fun x => conjugate (K x) (g x)) p :=
  entries_mul (entries_mul (entries_adjoint hK) hg) hK

private theorem entries_diagonal {f : Fin 2 → Sphere → ℂ} {p : Sphere}
    (hf : ∀ a, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (f a) p) :
    EntrySmoothAt (fun q => Matrix.diagonal (fun a => f a q)) p := by
  intro a b
  by_cases h : a = b
  · subst b
    simpa only [Matrix.diagonal_apply_eq] using hf a
  · have he : (fun q : Sphere => Matrix.diagonal (fun k => f k q) a b) = fun _ => (0 : ℂ) :=
      funext fun q => Matrix.diagonal_apply_ne (fun k => f k q) h
    rw [he]
    exact contMDiffAt_const

private def extendAxisProjection (T : TopologicalSpace.Opens Sphere) (axisProj : T → Sphere)
    (p : T) (x : Sphere) : Sphere := by
  classical
  exact if h : x ∈ T then axisProj ⟨x,h⟩ else axisProj p

private theorem extendAxis_value (T : TopologicalSpace.Opens Sphere) (axisProj : T → Sphere)
    (p : T) (x : T) : extendAxisProjection T axisProj p x = axisProj x := by
  simp [extendAxisProjection,x.property]

private theorem extendAxis_smoothAt (T : TopologicalSpace.Opens Sphere) (axisProj : T → Sphere)
    (h : ContMDiff (𝓡 4) (𝓡 4) ∞ axisProj) (p : T) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (extendAxisProjection T axisProj p) p.val := by
  apply (contMDiffAt_subtype_iff (U := T) (x := p)).mp
  rw [show (fun x : T => extendAxisProjection T axisProj p x) = axisProj from
    funext (extendAxis_value T axisProj p)]
  exact h p

run_cmd recordBoundary "ACTUAL_SMOOTH_KILLING_ENTRIES_AND_OPEN_AXIS_CHART"

set_option linter.unusedTactic false in
theorem the_original_Killing_cocycle_builds_its_smooth_coarse_bundle :
let E5 := RoundS4CyclicGeometry.E5;
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
let basePart := fun (p : S) => (p : E5) -
  ((p : E5) 3 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
   (p : E5) 4 • (EuclideanSpace.single 4 (1 : ℝ) : E5));
let T : Set S := {p | basePart p ≠ 0};
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let α := 2 * Real.pi / (ν : ℝ);
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let τ : K := Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  let Kill := fun z : ℂ =>
    if z = 0 then (1 : K) else Matrix.diagonal ![unit z ^ (-(ell : ℤ)), unit z ^ ell];
  ∃ (q : ContinuousMap S S) (hT : IsOpen T),
    let tube : TopologicalSpace.Opens S := ⟨T,hT⟩;
    ∃ axisProj : tube → S,
      IsOpenMap q ∧ Surjective q ∧
      (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
        (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = (‖z5 (p : E5)‖ : ℂ) * unit (z5 (p : E5)) ^ ν) ∧
      (∀ x : S, z5 (x : E5) = 0 → q x = x) ∧
      (∀ x y : S, q x = q y ↔ ∃ r : ℕ, r < ν ∧
        y = RoundS4CyclicGeometry.sphereRotate ((r : ℝ) * α) x) ∧
      ContMDiff (𝓡 4) (𝓡 4) ∞ axisProj ∧
      (∀ p : tube, axisProj p ∈ RoundS4CyclicGeometry.axis ∧
        (axisProj p : E5) = ‖basePart p.val‖⁻¹ • basePart p.val) ∧
      ∀ (ι : Type u) (U : ι → Set S) (g : ι → ι → S → K),
        (∀ i, IsOpen (U i)) → (∀ x : S, ∃ i, x ∈ U i) →
        (∀ i x y, x ∈ U i → q x = q y → y ∈ U i) →
        (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j)) →
        (∀ i j x, x ∈ U i ∩ U j → g i j x ∈ G) →
        (∀ i x, x ∈ U i → g i i x = 1) →
        (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k x * g i j x = g i k x) →
        (∀ (i j : ι) (x : S), x ∈ U i ∩ U j → ∀ r : ℕ, r < ν →
          g i j (RoundS4CyclicGeometry.sphereRotate ((r : ℝ) * α) x) =
            τ ^ r * g i j x * (τ ^ r).conjTranspose) →
        let V : ι → Set S := fun i => q '' U i;
        (∀ i j (y : S), y ∈ V i ∩ V j → y ∈ RoundS4CyclicGeometry.axis →
          ∃ (W Z : Set S) (hW : W ⊆ T) (t : Fin 2 → S → ℂ),
            IsOpen W ∧ y ∈ W ∧ IsOpen Z ∧
            (∀ (p : S) (hp : p ∈ W), axisProj ⟨p,hW hp⟩ ∈ Z) ∧
            (∀ a : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (t a) Z) ∧
            (∀ x ∈ U i ∩ U j, q x ∈ W → ∃ hx : x ∈ T,
              g i j x = Matrix.diagonal (fun a => t a (axisProj ⟨x,hx⟩)))) →
        ∃ (g0 : ι → ι → S → K) (E : ASDSectors.NativeSU2Bundle.{0} S)
          (e : ι → Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E.Fiber → S)),
          (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g0 i j p a b) (V i ∩ V j)) ∧
          (∀ i j x, x ∈ U i ∩ U j →
            g0 i j (q x) = (Kill (z5 (x : E5))).conjTranspose * g i j x * Kill (z5 (x : E5))) ∧
          (∀ i j x, x ∈ U i ∩ U j → x ∈ RoundS4CyclicGeometry.axis → g0 i j x = g i j x) ∧
          (∀ i, (e i).baseSet = V i ∧ MemTrivializationAtlas (e i) ∧ (e i).IsLinear ℂ) ∧
          (∀ i p, p ∈ V i → ∀ v w : F,
            inner ℂ ((e i).symm p v) ((e i).symm p w) = inner ℂ v w ∧
            E.determinant p ![(e i).symm p v, (e i).symm p w] = v 0 * w 1 - v 1 * w 0) ∧
          (∀ i j (p : S), p ∈ V i ∩ V j → ∀ v : F,
            ((e j) (⟨p, (e i).symm p v⟩ : Bundle.TotalSpace F E.Fiber)).2 =
              Matrix.toEuclideanLin (g0 i j p) v) := by
  intro E5 S F K G z5 unit basePart T ν ell hPos hLt α ζ τ Kill
  obtain ⟨_,Q5,_,q,_,_,_,_,_,hQ5,_,_,_,hQ5Val,_,_,hOpen,hSurj,_,_,hFix,_,hFib⟩ :=
    OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts.the_original_sphere_angular_quotient_commutes_with_its_two_native_charts
      ν ell hPos hLt
  have hCoords (p : S) :
      (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
        (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = (‖z5 (p : E5)‖ : ℂ) * unit (z5 (p : E5)) ^ ν := by
    rw [hQ5Val]
    have h := hQ5 (p : E5)
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  obtain ⟨hT,axisProj,hProj,hProjVal,_,hInvProj,_⟩ :=
    OriginalFixedAxisTubeHasItsSmoothRetraction.the_original_fixed_axis_tube_has_its_smooth_retraction
  refine ⟨q,hT,?_⟩
  intro tube
  refine ⟨axisProj,hOpen,hSurj,hCoords,hFix,hFib,hProj,hProjVal,?_⟩
  intro ι U g hU hCover hSat h_g hSU hSelf hComp hRot V hDiag
  have hPr (p : tube) : q p.val ∈ T ∧ ∀ hp : q p.val ∈ T,
      axisProj ⟨q p.val,hp⟩ = axisProj p :=
    hInvProj q (fun x => ⟨(hCoords x).1,(hCoords x).2.1,(hCoords x).2.2.1⟩) p
  obtain ⟨_,_,_,_,_,_,hKill,_⟩ :=
    OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch.the_original_radius_preserving_killing_gauge_descends_its_actual_clutch
      ν ell hPos hLt ℝ
  have hKillSU (z : ℂ) : killing ell z ∈ SU2 := (hKill z).1
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have hStep (z : ℂ) (hz : z ≠ 0) : killing ell (ζ * z) = τ * killing ell z := (hKill z).2 hz
  have hKPower (r : ℕ) : τ ^ r ∈ SU2 := by
    have hk : killing ell (ζ ^ r * 1) = τ ^ r := by
      rw [killing_powers hζ hStep one_ne_zero r, killing_one,mul_one]
    exact hk ▸ hKillSU (ζ ^ r * 1)
  have hConj (i j : ι) (x y : S) (hx : x ∈ U i ∩ U j) (hxy : q x = q y) :
      conjugate (killing ell (z5 (y : E5))) (g i j y) =
        conjugate (killing ell (z5 (x : E5))) (g i j x) := by
    obtain ⟨r,hr,rfl⟩ := (hFib x y).mp hxy
    by_cases hz : z5 (x : E5) = 0
    · rw [RoundS4CyclicGeometry.axis_fixed _ _ ((axis_iff_normal_zero x).mpr hz)]
    · have hN : z5 (RoundS4CyclicGeometry.sphereRotate ((r : ℝ) * α) x : E5) = ζ ^ r * z5 (x : E5) :=
        sphere_rotate_normal ν r x
      rw [hN]
      change conjugate (killing ell (ζ ^ r * z5 (x : E5))) _ = _
      rw [killing_powers hζ hStep hz r, hRot i j x hx r hr]
      exact conjugate_rotated _ _ _ (hKPower r)
  let pick (y : S) : S := Classical.choose (hSurj y)
  have hPick (y : S) : q (pick y) = y := Classical.choose_spec (hSurj y)
  let g0 (i j : ι) (y : S) : K := conjugate (killing ell (z5 (pick y : E5))) (g i j (pick y))
  have hVOpen (i : ι) : IsOpen (V i) := hOpen (U i) (hU i)
  have hVCover (p : S) : ∃ i, p ∈ V i := by
    obtain ⟨i,hi⟩ := hCover (pick p)
    exact ⟨i,⟨pick p,hi,hPick p⟩⟩
  have hPre (i : ι) (p : S) (hp : p ∈ V i) : pick p ∈ U i := by
    obtain ⟨x,hx,hQx⟩ := hp
    exact hSat i x (pick p) hx (hQx.trans (hPick p).symm)
  have hDesc (i j : ι) (x : S) (hx : x ∈ U i ∩ U j) :
      g0 i j (q x) = conjugate (killing ell (z5 (x : E5))) (g i j x) :=
    hConj i j x (pick (q x)) hx (hPick (q x)).symm
  have hSU0 (i j : ι) (p : S) (hp : p ∈ V i ∩ V j) : g0 i j p ∈ G :=
    conjugate_su2 _ _ (hKillSU _) (hSU i j (pick p) ⟨hPre i p hp.1,hPre j p hp.2⟩)
  have hSelf0 (i : ι) (p : S) (hp : p ∈ V i) : g0 i i p = 1 := by
    change conjugate (killing ell (z5 (pick p : E5))) (g i i (pick p)) = 1
    rw [hSelf i (pick p) (hPre i p hp),conjugate_one _ (hKillSU _)]
  have hComp0 (i j k : ι) (p : S) (hi : p ∈ V i) (hj : p ∈ V j) (hk : p ∈ V k) :
      g0 j k p * g0 i j p = g0 i k p := by
    change conjugate (killing ell (z5 (pick p : E5))) (g j k (pick p)) *
      conjugate (killing ell (z5 (pick p : E5))) (g i j (pick p)) = _
    rw [conjugate_mul _ _ _ (hKillSU _),hComp i j k (pick p) (hPre i p hi) (hPre j p hj) (hPre k p hk)]
  have hAxis (i j : ι) (x : S) (hx : x ∈ U i ∩ U j) (hax : x ∈ RoundS4CyclicGeometry.axis) :
      g0 i j x = g i j x := by
    have hz : z5 (x : E5) = 0 := (axis_iff_normal_zero x).mp hax
    calc
      _ = g0 i j (q x) := congrArg (g0 i j) (hFix x hz).symm
      _ = _ := by rw [hDesc i j x hx,hz]; simp [conjugate,killing]
  run_tac do liftM (recordBoundary "SAME_QUOTIENT_SATURATED_SU2_COCYCLE_DESCENDS")
  have hRegular := OriginalSphereAngularQuotientHasNativeRegularLocalInverses.the_original_sphere_angular_quotient_has_native_regular_local_inverses
    ν ell hPos hLt q hCoords
  have hSmooth0 (i j : ι) (a b : Fin 2) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g0 i j p a b) (V i ∩ V j) := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hZero : z5 (y : E5) = 0
    · obtain ⟨W,Z,hW,t,hWO,hyW,hZO,hTZ,ht,hPull⟩ :=
        hDiag i j y hy ((axis_iff_normal_zero y).mpr hZero)
      let yT : tube := ⟨y,hW hyW⟩
      let projNear : S → S := extendAxisProjection tube axisProj yT
      have hProjNear : ContMDiffAt (𝓡 4) (𝓡 4) ∞ projNear y :=
        extendAxis_smoothAt tube axisProj hProj yT
      have hyZ : projNear y ∈ Z := by
        change extendAxisProjection tube axisProj yT yT ∈ Z
        rw [extendAxis_value]
        exact hTZ y hyW
      have hDiagSm : EntrySmoothAt (fun p => Matrix.diagonal (fun k => t k (projNear p))) y :=
        entries_diagonal (fun k => ((ht k (projNear y) hyZ).contMDiffAt (hZO.mem_nhds hyZ)).comp y hProjNear)
      apply (hDiagSm a b).congr_of_eventuallyEq
      filter_upwards [hWO.mem_nhds hyW, ((hVOpen i).inter (hVOpen j)).mem_nhds hy] with p hpW hpV
      let x := pick p
      have hx : x ∈ U i ∩ U j := ⟨hPre i p hpV.1,hPre j p hpV.2⟩
      have hqW : q x ∈ W := by
        change q (pick p) ∈ W
        rw [hPick]
        exact hpW
      obtain ⟨hxT,hUp⟩ := hPull x hx hqW
      have hBoth : (⟨p,hW hpW⟩ : tube) = ⟨q x,(hPr ⟨x,hxT⟩).1⟩ :=
        Subtype.ext (hPick p).symm
      have hSame : projNear p = axisProj ⟨x,hxT⟩ := by
        change extendAxisProjection tube axisProj yT (⟨p,hW hpW⟩ : tube) = _
        rw [extendAxis_value,hBoth]
        exact (hPr ⟨x,hxT⟩).2 _
      have hDown : g0 i j p = Matrix.diagonal (fun k => t k (projNear p)) := by
        change conjugate (killing ell (z5 (x : E5))) (g i j x) = _
        rw [hUp,killing_preserves_diagonal ell _ (hKillSU _),hSame]
      exact congrArg (fun M : K => M a b) hDown
    · let x := pick y
      have hx : x ∈ U i ∩ U j := ⟨hPre i y hy.1,hPre j y hy.2⟩
      have hqxy : q x = y := hPick y
      have hxReg : z5 (x : E5) ≠ 0 :=
        (hRegular.2.1 x).mp (by change z5 (q x : E5) ≠ 0; rw [hqxy]; exact hZero)
      obtain ⟨r4,_,_,hRx,hRSm,hRq,_⟩ := hRegular.2.2.2.2 x hxReg false
      let r (p : S) : S := S4StereographicMetric.sphereMap false (r4 (RoundS4CyclicGeometry.chartZeroOPH p))
      have hry : r y = x := (congrArg r hqxy.symm).trans hRx
      have hr : ContMDiffAt (𝓡 4) (𝓡 4) ∞ r y := hqxy ▸ hRSm
      have hqr : ∀ᶠ p in 𝓝 y, q (r p) = p := hqxy ▸ hRq
      have hrOpen : ∀ᶠ p in 𝓝 y, r p ∈ U i ∩ U j :=
        hr.continuousAt.preimage_mem_nhds (((hU i).inter (hU j)).mem_nhds (by rwa [hry]))
      have hz : z5 (r y : E5) ≠ 0 := by rw [hry]; exact hxReg
      have hNormal : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => z5 (r p : E5)) y :=
        normal_smooth.contMDiffAt.comp y hr
      have hKSmooth : EntrySmoothAt (fun p => killing ell (z5 (r p : E5))) y := by
        intro k l
        exact (killing_smoothAt ell hz k l).contMDiffAt.comp y hNormal
      have hgSmooth : EntrySmoothAt (fun p => g i j (r p)) y := by
        intro k l
        have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g i j p k l) (r y) := by
          rw [hry]
          exact (h_g i j k l x hx).contMDiffAt (((hU i).inter (hU j)).mem_nhds hx)
        exact hf.comp y hr
      apply (entries_conjugate hKSmooth hgSmooth a b).congr_of_eventuallyEq
      filter_upwards [hqr,hrOpen] with p hpq hp
      have h := hDesc i j (r p) hp
      rw [hpq] at h
      exact congrArg (fun M : K => M a b) h
  run_tac do liftM (recordBoundary "ACTUAL_REGULAR_LIFT_AND_AXIS_RETRACTION_GIVE_SMOOTH_DESCENT")
  obtain ⟨E,e,hCharts,hMetric,hTransition⟩ :=
    OriginalSmoothSU2TransitionsBuildTheirNativeSphereBundle.the_original_smooth_SU2_transitions_build_their_native_sphere_bundle
      ι V g0 hVOpen hVCover hSmooth0 hSU0 hSelf0 hComp0
  exact ⟨g0,E,e,hSmooth0,hDesc,hAxis,hCharts,hMetric,hTransition⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalKillingCocycleBuildsItsSmoothCoarseBundle
