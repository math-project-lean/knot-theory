import KnotHolonomy.ProofExecution20261113.S4OriginalDeterminantMakesTheFundamentalCurvatureTraceless
import KnotHolonomy.ProofExecution20261113.OriginalNativeDeckTransportIntertwinesItsFrameConnection
import KnotHolonomy.ProofExecution20261113.OriginalAxisDeckEigenbasisReadsInTheSamePhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalFundamentalUnitaryColumnsGiveItsDeterminantOneFrame
import KnotHolonomy.ProofExecution20261113.OriginalOffAxisOrbitHasItsDisjointSaturatedChartBalls

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFreeOrbitFrameHasTheSamePrescribedDeckMatrix

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B882:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0b0d1419cf79_B882_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B882" then
    IO.FS.withFile "B882_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev S4 := S4StereographicMetric.S4
private abbrev C2 := ASDSectors.SU2Model
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Section (E : ASDSectors.NativeSU2Bundle.{u} S4) := (p : S4) → E.Fiber p
private abbrev Frame (E : ASDSectors.NativeSU2Bundle.{u} S4) := Fin 2 → Section E

private def smoothOn {E : ASDSectors.NativeSU2Bundle.{u} S4} (O : Set S4) (s : Section E) : Prop :=
  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞ (fun p => Bundle.TotalSpace.mk' C2 p (s p)) O

private def smooth {E : ASDSectors.NativeSU2Bundle.{u} S4} (s : Section E) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞ (fun p => Bundle.TotalSpace.mk' C2 p (s p))

private def smoothAtSection (E : ASDSectors.NativeSU2Bundle.{u} S4) (s : Section E) (p : S4) : Prop :=
  ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞ (fun q => Bundle.TotalSpace.mk' C2 q (s q)) p

private def frameAt {E : ASDSectors.NativeSU2Bundle.{u} S4} (p : S4)
    (s : Fin 2 → E.Fiber p) : Prop :=
  Orthonormal ℂ s ∧ E.determinant p s = 1 ∧
    ∀ v : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i) v • s i) = v

private def angle (ν : ℕ) : ℝ := 2 * Real.pi / (ν : ℝ)

private def orbit (ν : ℕ) (j : Fin ν) (p : S4) : S4 :=
  RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * angle ν) p

private def inverseOrbit (ν : ℕ) (j : Fin ν) (p : S4) : S4 :=
  RoundS4CyclicGeometry.sphereRotate (-((j.val : ℝ) * angle ν)) p

private theorem inverse_left (ν : ℕ) (j : Fin ν) (p : S4) : inverseOrbit ν j (orbit ν j p) = p := by
  rw [inverseOrbit, orbit, RoundS4CyclicGeometry.sphereRotate_add, neg_add_cancel,
    RoundS4CyclicGeometry.sphereRotate_zero]

private theorem inverse_right (ν : ℕ) (j : Fin ν) (p : S4) : orbit ν j (inverseOrbit ν j p) = p := by
  rw [orbit, inverseOrbit, RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel,
    RoundS4CyclicGeometry.sphereRotate_zero]

private theorem orbit_image_open (ν : ℕ) (j : Fin ν) (B : Set S4) (hB : IsOpen B) :
    IsOpen (orbit ν j '' B) := by
  have hV : orbit ν j '' B = inverseOrbit ν j ⁻¹' B := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change inverseOrbit ν j (orbit ν j p) ∈ B
      rwa [inverse_left]
    · intro hq
      exact ⟨inverseOrbit ν j q, hq, inverse_right ν j q⟩
  rw [hV]
  exact hB.preimage (RoundS4CyclicGeometry.sphereRotate_smooth _).continuous

private def successor (ν : ℕ) (hν : 1 < ν) (j : Fin ν) : Fin ν :=
  ⟨(j.val + 1) % ν, Nat.mod_lt _ (lt_trans Nat.zero_lt_one hν)⟩

private def phases (ell : ℕ) (z : ℂ) : Fin 2 → ℂ := ![z ^ (-(ell : ℤ)), z ^ ell]

private def weight (a : ℂ) (j : ℕ) : ℂ := (a ^ j)⁻¹

private theorem phase_norm (ell : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (i : Fin 2) :
    ‖phases ell z i‖ = 1 := by
  fin_cases i <;> simp [phases, norm_pow, hz]

private theorem phase_product (ell : ℕ) {z : ℂ} (hz : z ≠ 0) :
    phases ell z 0 * phases ell z 1 = 1 := by
  simpa [phases, zpow_neg, zpow_natCast] using inv_mul_cancel₀ (pow_ne_zero ell hz)

private theorem phase_period (ν ell : ℕ) {z : ℂ} (hz : z ^ ν = 1) (i : Fin 2) :
    phases ell z i ^ ν = 1 := by
  have h : (z ^ ell) ^ ν = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
  fin_cases i
  · change (z ^ (-(ell : ℤ))) ^ ν = 1
    rw [zpow_neg, zpow_natCast, inv_pow, h, inv_one]
  · exact h

private theorem weight_norm {a : ℂ} (hn : ‖a‖ = 1) (j : ℕ) : ‖weight a j‖ = 1 := by
  rw [weight, norm_inv, norm_pow, hn, one_pow, inv_one]

private theorem weight_product {a b : ℂ} (h : a * b = 1) (j : ℕ) :
    weight a j * weight b j = 1 := by
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at h
    exact zero_ne_one h
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at h
    exact zero_ne_one h
  have hp : a ^ j * b ^ j = 1 := by rw [← mul_pow, h, one_pow]
  unfold weight
  field_simp [pow_ne_zero j ha, pow_ne_zero j hb]
  exact hp.symm

private theorem weight_step (ν : ℕ) (hν : 1 < ν) {a : ℂ} (ha : a ≠ 0) (hp : a ^ ν = 1)
    (j : Fin ν) : weight a j.val = a * weight a (successor ν hν j).val := by
  let n := j.val + 1
  have hMod : a ^ n = a ^ (n % ν) := calc
    _ = a ^ (n % ν + ν * (n / ν)) := congrArg (fun k : ℕ => a ^ k) (Nat.mod_add_div n ν).symm
    _ = _ := by rw [pow_add, pow_mul, hp, one_pow, mul_one]
  change (a ^ j.val)⁻¹ = a * (a ^ (n % ν))⁻¹
  rw [← hMod]
  change (a ^ j.val)⁻¹ = a * (a ^ (j.val + 1))⁻¹
  rw [pow_succ]
  field_simp [ha, pow_ne_zero j.val ha]

run_cmd recordBoundary "EXACT_ORIGINAL_INVERSE_ROTATION_AND_PHASE_RETURN"


private theorem smoothAt_of_fibre_germ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    {s t : Section E} {p : S4} (hs : smoothAtSection E s p)
    (h : ∀ᶠ q in 𝓝 p, s q = t q) : smoothAtSection E t p := by
  apply hs.congr_of_eventuallyEq
  filter_upwards [h] with q hq
  exact congrArg (Bundle.TotalSpace.mk' C2 q) hq.symm

private theorem global_section_germ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (O : Set S4) (hO : IsOpen O) (s : Section E)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun q => Bundle.TotalSpace.mk' C2 q (s q)) O)
    (p : S4) (hp : p ∈ O) :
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

private theorem cast_section {B : Type} {V : B → Type u} (s : ∀ p, V p)
    {p q : B} (h : p = q) : cast (congrArg V h) (s p) = s q := by
  cases h
  rfl

private theorem cast_lift_section {B : Type} {V : B → Type u} {R : B → B}
    (L : ∀ p, V p → V (R p)) (s : ∀ p, V p) {p q : B}
    (h : p = q) (hr : R p = R q) :
    cast (congrArg V hr) (L p (s p)) = L q (s q) := by
  subst p
  rfl

private theorem transported_frame_values (E : ASDSectors.NativeSU2Bundle.{u} S4)
    {R : S4 → S4} (L : ∀ p : S4, E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (hDet : ∀ (p : S4) (v w : E.Fiber p),
      E.determinant (R p) ![L p v,L p w] = E.determinant p ![v,w])
    (p : S4) (s : Fin 2 → E.Fiber p) (t : Fin 2 → E.Fiber (R p))
    (hEq : ∀ i, t i = L p (s i))
    (hs : Orthonormal ℂ s ∧ E.determinant p s = 1 ∧
      ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i) z • s i) = z) :
    Orthonormal ℂ t ∧ E.determinant (R p) t = 1 ∧
      ∀ z : E.Fiber (R p), (∑ i : Fin 2, inner ℂ (t i) z • t i) = z := by
  refine ⟨?_,?_,?_⟩
  · have h : t = (L p) ∘ s := funext hEq
    rw [h]
    exact hs.1.comp_linearIsometryEquiv (L p)
  · have ht : t = ![L p (s 0),L p (s 1)] := by
      funext i
      fin_cases i <;> exact hEq _
    have hs' : (![s 0,s 1] : Fin 2 → E.Fiber p) = s := by
      funext i
      fin_cases i <;> rfl
    rw [ht,hDet,hs']
    exact hs.2.1
  · intro z
    have hInner (i : Fin 2) : inner ℂ (t i) z = inner ℂ (s i) ((L p).symm z) := by
      rw [hEq]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (L p).inner_map_map (s i) ((L p).symm z)
    calc
      _ = ∑ i : Fin 2, inner ℂ (s i) ((L p).symm z) • L p (s i) := by
        exact Finset.sum_congr rfl (fun i _ => congrArg₂ (· • ·) (hInner i) (hEq i))
      _ = L p (∑ i : Fin 2, inner ℂ (s i) ((L p).symm z) • s i) := by
        simp only [map_sum,map_smul]
      _ = z := by rw [hs.2.2,LinearIsometryEquiv.apply_symm_apply]


private theorem complex_smul_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (c : ℂ) (s : Section E) (p : S4) (hs : smoothAtSection E s p) :
    smoothAtSection E (fun q => c • s q) p := by
  change ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
    (fun q => TotalSpace.mk' C2 q (s q)) p at hs
  change ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
    (fun q => TotalSpace.mk' C2 q (c • s q)) p
  rw [Bundle.contMDiffAt_section] at hs ⊢
  let e := trivializationAt C2 E.Fiber p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt C2 E.Fiber p
  have hConst : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun _ : S4 => c) p := contMDiffAt_const
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, C2) ∞ (fun q => c • (e ⟨q, s q⟩).2) p :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := C2)).contMDiff.contMDiffAt.comp p
      (hConst.prodMk_space hs)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.linear ℂ hq).2 c (s q)

private theorem determinant_scaled (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (v w : E.Fiber p) (c d : ℂ) :
    E.determinant p ![c • v, d • w] = c * d * E.determinant p ![v, w] := by
  have h₀ (z : E.Fiber p) : Function.update ![v, d • w] (0 : Fin 2) z = ![z, d • w] := by
    funext i
    fin_cases i <;> simp
  have h₁ (z : E.Fiber p) : Function.update ![v, w] (1 : Fin 2) z = ![v, z] := by
    funext i
    fin_cases i <;> simp
  have hLeft : E.determinant p ![c • v, d • w] = c * E.determinant p ![v, d • w] := by
    simpa only [h₀, smul_eq_mul] using (E.determinant p).map_update_smul ![v, d • w] 0 c v
  have hRight : E.determinant p ![v, d • w] = d * E.determinant p ![v, w] := by
    simpa only [h₁, smul_eq_mul] using (E.determinant p).map_update_smul ![v, w] 1 d w
  rw [hLeft, hRight, mul_assoc]

private theorem frame_scaled (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (f : Fin 2 → E.Fiber p) (hf : frameAt p f)
    (c : Fin 2 → ℂ) (hc : ∀ i, ‖c i‖ = 1) (hProd : c 0 * c 1 = 1) :
    frameAt p (fun i => c i • f i) := by
  obtain ⟨hOrtho, hDet, hSpan⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro i
      rw [norm_smul, hc i, hOrtho.norm_eq_one i, one_mul]
    · intro i j hij
      rw [inner_smul_left, inner_smul_right, hOrtho.inner_eq_zero hij, mul_zero, mul_zero]
  · have hcols : (fun i : Fin 2 => c i • f i) = ![c 0 • f 0, c 1 • f 1] := by
      funext i
      fin_cases i <;> rfl
    have hfcols : (![f 0, f 1] : Fin 2 → E.Fiber p) = f := by
      funext i
      fin_cases i <;> rfl
    rw [hcols, determinant_scaled, hProd, one_mul, hfcols, hDet]
  · intro v
    have hU (i : Fin 2) : (starRingEnd ℂ) (c i) * c i = 1 := by
      rw [Complex.conj_mul', hc i]
      norm_num
    calc
      _ = ∑ i : Fin 2, inner ℂ (f i) v • f i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [inner_smul_left, smul_smul, mul_right_comm, hU i, one_mul]
      _ = _ := hSpan v

private abbrev DeckLift (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ) :=
  (j : Fin ν) → (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (orbit ν j p)

private def sheet (ν : ℕ) (B : Set S4) (j : Fin ν) : Set S4 := orbit ν j '' B

private def sheetUnion (ν : ℕ) (B : Set S4) : Set S4 := ⋃ j : Fin ν, sheet ν B j

private def extendFrame (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ)
    (phase : Fin 2 → ℂ) (L : DeckLift E ν) (B : Set S4) (s₀ : Frame E) : Frame E := by
  classical
  exact fun i q => if hq : q ∈ sheetUnion ν B then
    let j : Fin ν := Classical.choose (mem_iUnion.mp hq)
    let p := inverseOrbit ν j q
    cast (congrArg E.Fiber (inverse_right ν j q))
      (weight (phase i) j.val • L j p (s₀ i p))
    else 0

private theorem extendFrame_value (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ)
    (phase : Fin 2 → ℂ) (L : DeckLift E ν) (B : Set S4) (s₀ : Frame E)
    (hDisj : ∀ i j : Fin ν, i ≠ j → Disjoint (sheet ν B i) (sheet ν B j))
    (j : Fin ν) (p : S4) (hp : p ∈ B) (i : Fin 2) :
    extendFrame E ν phase L B s₀ i (orbit ν j p) =
      weight (phase i) j.val • L j p (s₀ i p) := by
  classical
  have hj : orbit ν j p ∈ sheet ν B j := ⟨p, hp, rfl⟩
  have hUnion : orbit ν j p ∈ sheetUnion ν B := mem_iUnion.mpr ⟨j, hj⟩
  let k : Fin ν := Classical.choose (mem_iUnion.mp hUnion)
  have hk : orbit ν j p ∈ sheet ν B k := Classical.choose_spec (mem_iUnion.mp hUnion)
  have hkj : k = j := by
    by_contra hne
    exact (Set.disjoint_left.mp (hDisj k j hne)) hk hj
  unfold extendFrame
  rw [dite_eq_left hUnion]
  change cast (congrArg E.Fiber (inverse_right ν k (orbit ν j p)))
    (weight (phase i) k.val • L k (inverseOrbit ν k (orbit ν j p))
      (s₀ i (inverseOrbit ν k (orbit ν j p)))) = _
  rw [hkj]
  exact cast_lift_section (fun q y => weight (phase i) j.val • L j q y) (s₀ i)
    (inverse_left ν j p) (inverse_right ν j (orbit ν j p))

run_cmd recordBoundary "ACTUAL_SHEET_EXTENSION_VALUES_AND_DETERMINANT_ONE_WEIGHTS"

private theorem extendFrame_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ)
    (phase : Fin 2 → ℂ) (L : DeckLift E ν)
    (hTransport : ∀ j (σ : Section E), smooth σ →
      ∃ σj : Section E, smooth σj ∧ ∀ p, σj (orbit ν j p) = L j p (σ p))
    (B : Set S4) (s₀ : Frame E) (hB : IsOpen B) (hs₀ : ∀ i : Fin 2, smoothOn B (s₀ i))
    (hDisj : ∀ i j : Fin ν, i ≠ j → Disjoint (sheet ν B i) (sheet ν B j))
    (i : Fin 2) :
    smoothOn (sheetUnion ν B) (extendFrame E ν phase L B s₀ i) := by
  intro y hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  obtain ⟨p, hp, rfl⟩ := hj
  obtain ⟨σ, hσ, hGerm⟩ := global_section_germ E B hB (s₀ i) (hs₀ i) p hp
  obtain ⟨σj, hσj, hσjEq⟩ := hTransport j σ hσ
  let c := weight (phase i) j.val
  let f : Section E := fun q => c • σj q
  have hSjAt : smoothAtSection E σj (orbit ν j p) := (show smooth σj from hσj).contMDiffAt
  have hf : smoothAtSection E f (orbit ν j p) := complex_smul_at E c σj _ hSjAt
  have hInvCont : Continuous (inverseOrbit ν j) :=
    (RoundS4CyclicGeometry.sphereRotate_smooth _).continuous
  have hInv : Tendsto (inverseOrbit ν j) (𝓝 (orbit ν j p)) (𝓝 p) := by
    simpa only [inverse_left] using
      (hInvCont.continuousAt (x := orbit ν j p)).tendsto
  have hOpen : IsOpen (sheet ν B j) := orbit_image_open ν j B hB
  have hMem : orbit ν j p ∈ sheet ν B j := ⟨p, hp, rfl⟩
  have hAgree : ∀ᶠ q in 𝓝 (orbit ν j p), f q = extendFrame E ν phase L B s₀ i q := by
    filter_upwards [hInv.eventually hGerm, hOpen.mem_nhds hMem] with q hNear hq
    obtain ⟨p', hp', rfl⟩ := hq
    rw [inverse_left] at hNear
    change c • σj (orbit ν j p') = _
    rw [hσjEq, hNear, extendFrame_value E ν phase L B s₀ hDisj j p' hp' i]
  exact (smoothAt_of_fibre_germ E hf hAgree).contMDiffWithinAt

run_cmd recordBoundary "ACTUAL_CUTOFF_GERM_TRANSPORT_SMOOTH_ON_EACH_SHEET"

private theorem cast_smul_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    {p q : S4} (h : p = q) (c : ℂ) (v : E.Fiber p) :
    cast (congrArg E.Fiber h) (c • v) = c • cast (congrArg E.Fiber h) v := by
  cases h
  rfl

private theorem cast_fibre_injective (E : ASDSectors.NativeSU2Bundle.{u} S4)
    {p q : S4} (h : p = q) : Injective (cast (congrArg E.Fiber h)) := by
  cases h
  exact fun _ _ e => e

private theorem free_frame (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ) (hν : 1 < ν)
    (phase : Fin 2 → ℂ) (hNorm : ∀ i, ‖phase i‖ = 1) (hProd : phase 0 * phase 1 = 1)
    (hPeriod : ∀ i, phase i ^ ν = 1) (L : DeckLift E ν)
    (hDet : ∀ j p (v w : E.Fiber p), E.determinant (orbit ν j p) ![L j p v, L j p w] =
      E.determinant p ![v, w])
    (hTransport : ∀ j (σ : Section E), smooth σ → ∃ σj : Section E, smooth σj ∧
      ∀ p, σj (orbit ν j p) = L j p (σ p))
    (sameBase : ∀ (j : Fin ν) (p : S4), orbit ν ⟨1, hν⟩ (orbit ν j p) = orbit ν (successor ν hν j) p)
    (hCompose : ∀ j p (v : E.Fiber p),
      cast (congrArg E.Fiber (sameBase j p)) (L ⟨1, hν⟩ (orbit ν j p) (L j p v)) =
        L (successor ν hν j) p v)
    (B : Set S4) (s₀ : Frame E) (hB : IsOpen B) (hs₀ : ∀ i : Fin 2, smoothOn B (s₀ i))
    (hUnit₀ : ∀ p ∈ B, frameAt p (fun i : Fin 2 => s₀ i p))
    (hDisj : ∀ i j : Fin ν, i ≠ j → Disjoint (sheet ν B i) (sheet ν B j)) :
    ∃ s : Frame E,
      (∀ i : Fin 2, smoothOn (sheetUnion ν B) (s i)) ∧
      (∀ p ∈ sheetUnion ν B, frameAt p (fun i : Fin 2 => s i p)) ∧
      (∀ (j : Fin ν) (p : S4), p ∈ B → ∀ i : Fin 2,
        s i (orbit ν j p) = weight (phase i) j.val • L j p (s₀ i p)) ∧
      ∀ p ∈ sheetUnion ν B, orbit ν ⟨1, hν⟩ p ∈ sheetUnion ν B ∧
        Matrix.of (fun i j : Fin 2 => inner ℂ (s i (orbit ν ⟨1, hν⟩ p)) (L ⟨1, hν⟩ p (s j p))) =
          Matrix.diagonal phase := by
  let s : Frame E := extendFrame E ν phase L B s₀
  have hValues (j : Fin ν) (p : S4) (hp : p ∈ B) (i : Fin 2) :
      s i (orbit ν j p) = weight (phase i) j.val • L j p (s₀ i p) :=
    extendFrame_value E ν phase L B s₀ hDisj j p hp i
  have hUnit (p : S4) (hp : p ∈ sheetUnion ν B) : frameAt p (fun i : Fin 2 => s i p) := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    obtain ⟨y, hy, rfl⟩ := hj
    let f : Fin 2 → E.Fiber (orbit ν j y) := fun i => L j y (s₀ i y)
    have hf : frameAt (orbit ν j y) f :=
      transported_frame_values E (L j) (hDet j) y (fun i => s₀ i y) f (fun _ => rfl) (hUnit₀ y hy)
    have hSc : frameAt (orbit ν j y) (fun i => weight (phase i) j.val • f i) :=
      frame_scaled E (orbit ν j y) f hf (fun i => weight (phase i) j.val)
        (fun i => weight_norm (hNorm i) j.val) (weight_product hProd j.val)
    have hEqual : (fun i : Fin 2 => s i (orbit ν j y)) =
        (fun i : Fin 2 => weight (phase i) j.val • f i) := funext (hValues j y hy)
    rw [hEqual]
    exact hSc
  refine ⟨s, extendFrame_smooth E ν phase L hTransport B s₀ hB hs₀ hDisj, hUnit, hValues, ?_⟩
  intro p hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  obtain ⟨y, hy, rfl⟩ := hj
  let one : Fin ν := ⟨1, hν⟩
  let next := successor ν hν j
  have hBase : orbit ν one (orbit ν j y) = orbit ν next y := sameBase j y
  have hN : orbit ν one (orbit ν j y) ∈ sheetUnion ν B := by
    rw [hBase]
    exact mem_iUnion.mpr ⟨next, y, hy, rfl⟩
  have hColumn (i : Fin 2) : L one (orbit ν j y) (s i (orbit ν j y)) =
      phase i • s i (orbit ν one (orbit ν j y)) := by
    have hNonzero : phase i ≠ 0 := norm_ne_zero_iff.mp ((hNorm i).trans_ne one_ne_zero)
    apply cast_fibre_injective E hBase
    calc
      _ = weight (phase i) j.val • L next y (s₀ i y) := by
        rw [hValues j y hy i, map_smul, cast_smul_at E hBase, hCompose j y]
      _ = phase i • (weight (phase i) next.val • L next y (s₀ i y)) := by
        rw [smul_smul, ← weight_step ν hν hNonzero (hPeriod i) j]
      _ = _ := by
        rw [cast_smul_at E hBase, cast_section (s i) hBase, hValues next y hy i]
  refine ⟨hN, ?_⟩
  apply Matrix.ext
  intro i k
  change inner ℂ (s i (orbit ν one (orbit ν j y))) (L one (orbit ν j y) (s k (orbit ν j y))) =
    Matrix.diagonal phase i k
  have hInner := orthonormal_iff_ite.mp (hUnit _ hN).1 i k
  rw [hColumn k, inner_smul_right, hInner]
  by_cases hik : i = k
  · subst k
    simp
  · simp [hik]

run_cmd recordBoundary "SAME_ACTUAL_NATIVE_FRAME_DECK_MATRIX_INCLUDING_WRAP"


theorem the_original_free_orbit_frame_has_the_same_prescribed_deck_matrix :
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S),
  let Sect := (p : S) → E.Fiber p;
  let SmoothOn := fun (O : Set S) (s : Sect) =>
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s p)) O;
  let Smooth := fun (s : Sect) =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s p));
  let Frame := Fin 2 → Sect;
  let Unitary := fun (O : Set S) (s : Frame) => ∀ p ∈ O,
    Orthonormal ℂ (fun i : Fin 2 => s i p) ∧ E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ v : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) v • s i p) = v;
  ∀ (ν ell : ℕ) (hν : 1 < ν), 0 < 2 * ell → 2 * ell < ν →
    let θ := 2 * Real.pi / (ν : ℝ);
    let R := fun (j : Fin ν) => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ);
    let one : Fin ν := ⟨1, hν⟩;
    let next := fun (j : Fin ν) => (⟨(j.val + 1) % ν, Nat.mod_lt _ (lt_trans Nat.zero_lt_one hν)⟩ : Fin ν);
    let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
    let phase : Fin 2 → ℂ := ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
    let τ : K := Matrix.diagonal phase;
    ∀ (lift : (j : Fin ν) → (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R j p)),
      (∀ j p (v w : E.Fiber p), E.determinant (R j p) ![lift j p v, lift j p w] =
        E.determinant p ![v, w]) →
      (∀ j (σ : Sect), Smooth σ → ∃ σj : Sect, Smooth σj ∧ ∀ p, σj (R j p) = lift j p (σ p)) →
      ∀ (sameBase : ∀ (j : Fin ν) (p : S), R one (R j p) = R (next j) p),
        (∀ j p (v : E.Fiber p),
          cast (congrArg E.Fiber (sameBase j p)) (lift one (R j p) (lift j p v)) = lift (next j) p v) →
        ∀ (B : Set S) (s₀ : Frame), IsOpen B → (∀ i : Fin 2, SmoothOn B (s₀ i)) → Unitary B s₀ →
          let V := fun j : Fin ν => R j '' B;
          let U := ⋃ j : Fin ν, V j;
          (∀ i j : Fin ν, i ≠ j → Disjoint (V i) (V j)) →
          ∃ s : Frame,
            (∀ i : Fin 2, SmoothOn U (s i)) ∧ Unitary U s ∧
            (∀ (j : Fin ν) (p : S), p ∈ B → ∀ i : Fin 2,
              s i (R j p) = ((phase i) ^ j.val)⁻¹ • lift j p (s₀ i p)) ∧
            ∀ p ∈ U, R one p ∈ U ∧
              Matrix.of (fun i j : Fin 2 => inner ℂ (s i (R one p)) (lift one p (s j p))) = τ := by
  intro S₀ F₀ K₀ E Sect₀ SmoothOn₀ Smooth₀ Frame₀ Unit₀ ν ell hν _hPos _hUpper θ R one next ζ
    phase τ lift hDet hTransport sameBase hCompose B s₀ hB hs₀ hUnit₀ V U hDisj
  have hνpos : 0 < ν := lt_trans Nat.zero_lt_one hν
  have hζ : IsPrimitiveRoot ζ ν := Complex.isPrimitiveRoot_exp ν hνpos.ne'
  have hζnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one hνpos.ne'
  have hζne : ζ ≠ 0 := norm_ne_zero_iff.mp (hζnorm.trans_ne one_ne_zero)
  dsimp only [S₀, F₀, K₀, Sect₀, SmoothOn₀, Smooth₀, Frame₀, Unit₀, θ, R, one, next, τ, V, U]
    at hDet hTransport hCompose hs₀ hUnit₀ hDisj ⊢
  exact free_frame E ν hν (phases ell ζ) (phase_norm ell hζnorm) (phase_product ell hζne)
    (phase_period ν ell hζ.pow_eq_one) lift hDet hTransport sameBase hCompose B s₀ hB hs₀ hUnit₀ hDisj

run_cmd recordBoundary "EXACT_ORIGINAL_FREE_ORBIT_FRAME_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFreeOrbitFrameHasTheSamePrescribedDeckMatrix
