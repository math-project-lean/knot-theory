import KnotHolonomy.ProofExecution20261113.S4JointPhysicalRadialCutoff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open Set Filter Function Manifold KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B662:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3f2e6d38f983_B662_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B662" then
    IO.FS.withFile "B662_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

namespace KnotHolonomy.ProofExecution20261113.S4FiniteCenterHeatCutoffs

run_cmd recordBoundary "BEGIN"

private theorem finite_center_cover {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (U : M → Set M) (hOpen : ∀ q, IsOpen (U q)) (hPoint : ∀ q, q ∈ U q) :
    ∃ (n : ℕ) (centers : Fin n → M), (Set.univ : Set M) ⊆ ⋃ i, U (centers i) := by
  classical
  have hCover : (Set.univ : Set M) ⊆ ⋃ q, U q := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨q, hPoint q⟩
  obtain ⟨s,hFinite⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)).elim_finite_subcover U hOpen hCover
  let centers (i : Fin s.card) : M := (s.equivFin.symm i).val
  refine ⟨s.card,centers,?_⟩
  intro q hq
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (hFinite hq)
  obtain ⟨hbs,hbq⟩ := Set.mem_iUnion.mp hb
  let t : (↑s : Set M) := ⟨b,hbs⟩
  refine Set.mem_iUnion.mpr ⟨s.equivFin t,?_⟩
  change q ∈ U (s.equivFin.symm (s.equivFin t)).val
  simpa only [Equiv.symm_apply_apply] using hbq

private theorem common_positive_radius {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) {R : ℝ} (hR : 0 < R) :
    ∃ a : ℝ, 0 < a ∧ a < R ∧ ∀ i, a < r i := by
  classical
  have hFinite (s : Finset ι) : ∃ a : ℝ, 0 < a ∧ a < R ∧ ∀ i ∈ s, a < r i := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨R / 2, by linarith, by linarith, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s hi ih =>
        obtain ⟨b,hb,hbR,hbs⟩ := ih
        let a := min b (r i / 2)
        refine ⟨a,lt_min hb (by linarith [hr i]),lt_of_le_of_lt (min_le_left _ _) hbR,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hr j])
        · exact lt_of_le_of_lt (min_le_left _ _) (hbs j hj)
  obtain ⟨a,ha,haR,has⟩ := hFinite Finset.univ
  exact ⟨a,ha,haR,fun i => has i (Finset.mem_univ i)⟩

private def radialBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : ℝ) :=
  ⟨(a / 2) ^ 2, a ^ 2, by positivity,
    pow_lt_pow_left₀ (by linarith : a / 2 < a) (by positivity) (by decide : (2 : ℕ) ≠ 0)⟩

private def centralBump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : E) (R : ℝ) (hR : 0 < R) : ContDiffBump y :=
  ⟨R / 3, 2 * R / 3, by linarith, by linarith⟩

private theorem radial_scalar_properties (a : ℝ) (ha : 0 < a) :
    let β := radialBump a ha
    Continuous (fun s : ℝ => β (s ^ 2)) ∧ β 0 = 1 ∧
      (∀ s : ℝ, 0 ≤ β (s ^ 2) ∧ β (s ^ 2) ≤ 1) ∧
      ∀ s : ℝ, a ≤ s → β (s ^ 2) = 0 := by
  intro β
  refine ⟨β.continuous.comp (continuous_id.pow 2),
    β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le),
    fun s => ⟨β.nonneg, β.le_one⟩,?_⟩
  intro s hs
  apply β.zero_of_le_dist
  change a ^ 2 ≤ dist (s ^ 2) 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg s)]
  exact pow_le_pow_left₀ ha.le hs 2

private theorem finite_right_weight_sum {M : Type*} {ι : Type*} [Fintype ι]
    (ρ : ι → M → ℝ) (lift : ι → M → M → ℝ) (radial : M → M → ℝ)
    (hOne : ∀ y, ∑ i, ρ i y = 1)
    (hLift : ∀ i x y, ρ i y ≠ 0 → lift i x y = radial x y) (x y : M) :
    ∑ i, ρ i y * lift i x y = radial x y := by
  calc
    _ = ∑ i, ρ i y * radial x y := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ρ i y = 0
      · simp only [h,zero_mul]
      · rw [hLift i x y h]
    _ = radial x y := by rw [← Finset.sum_mul, hOne y, one_mul]

private theorem sum_one_of_finite_partition {M N H : Type*} [TopologicalSpace M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ N H) (n : ℕ)
    (ρ : SmoothPartitionOfUnity (Fin n) I M Set.univ) (q : M) :
    ∑ i : Fin n, ρ i q = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ q)

run_cmd recordBoundary "FINITE_COVER_AND_COMMON_RADIAL_SCALARS"

private abbrev Joint := E4 × E4

private def chartReader (c : Bool) (x : S4) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH x else RoundS4CyclicGeometry.chartZeroOPH x

private theorem chartReader_left (c : Bool) :
    Function.LeftInverse (chartReader c) (sphereMap c) := by
  have hc := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← hc.1]
    exact RoundS4CyclicGeometry.chartZero_inverse
  · rw [← hc.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_inverse

private theorem chartReader_right_on_range (c : Bool) {q : S4} (hq : q ∈ Set.range (sphereMap c)) :
    sphereMap c (chartReader c q) = q := by
  rcases hq with ⟨y,rfl⟩
  exact congrArg (sphereMap c) (chartReader_left c y)

private theorem isOpen_sphereMap_image (c : Bool) {U : Set E4} (hU : IsOpen U) :
    IsOpen (sphereMap c '' U) := by
  have hc := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · rw [← hc.1, ← show ((RoundS4CyclicGeometry.chartZeroOPH.symm : E4 → S4)) =
        RoundS4CyclicGeometry.chartZero from funext RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]
    exact RoundS4CyclicGeometry.chartZeroOPH.isOpen_image_symm_of_subset_target hU
      (by rw [RoundS4CyclicGeometry.chartZero_target]; exact Set.subset_univ U)
  · rw [← hc.2.1, ← show ((RoundS4CyclicGeometry.chartInfinityOPH.symm : E4 → S4)) =
        RoundS4CyclicGeometry.chartInfinity from funext RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal]
    exact RoundS4CyclicGeometry.chartInfinityOPH.isOpen_image_symm_of_subset_target hU
      (by rw [RoundS4CyclicGeometry.chartInfinity_target]; exact Set.subset_univ U)

private abbrev chartAngle (c : Bool) (w : Joint) : ℝ :=
  InnerProductGeometry.angle (sphereMap c w.2 : E5) (sphereMap c w.1 : E5)

private abbrev normalProduct (y : E4) (r R : ℝ) : Set Joint :=
  Metric.ball (0 : E4) r ×ˢ Metric.ball y R

private abbrev physicalPoint (F : Joint → E4) (z : Joint) : Joint := (F z, z.2)

private abbrev physicalWindow (y : E4) (r R : ℝ) (F : Joint → E4) : Set Joint :=
  physicalPoint F '' normalProduct y r R

private def localCutoffData (c : Bool) (y : E4) (O : Set E4) (r R a : ℝ) (F : Joint → E4)
    (β : ContDiffBump (0 : ℝ)) (ξ : ContDiffBump y) (χ : Joint → ℝ) : Prop :=
  let V := physicalWindow y r R F
  let K := physicalPoint F '' (Metric.closedBall (0 : E4) a ×ˢ Metric.closedBall y ξ.rOut)
  let A := physicalPoint F '' ((Metric.closedBall (0 : E4) a \ Metric.ball (0 : E4) (a / 2)) ×ˢ
    Metric.closedBall y ξ.rOut)
  IsCompact K ∧ K ⊆ V ∧ K ⊆ O ×ˢ O ∧
    IsCompact A ∧ A ⊆ K ∧
    (∀ w ∈ A, (a / 2) ^ 2 ≤ (chartAngle c w) ^ 2) ∧
    ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ K ∧ (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧
    (∀ w ∈ V, χ w = β ((chartAngle c w) ^ 2) * ξ w.2) ∧
    (∀ w, w ∉ V → χ w = 0) ∧
    ∀ w : Joint, w ∉ A →
      (fun x : E4 => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)

private theorem actual_local_cutoff (c : Bool) (y : E4) (O : Set E4) (r R a : ℝ)
    (F : Joint → E4) (Linv : Joint → Joint)
    (hr : 0 < r) (hR : 0 < R) (ha : 0 < a) (har : a < r)
    (hOpen : IsOpen (physicalWindow y r R F))
    (hF : ContDiffOn ℝ ∞ F (normalProduct y r R))
    (hV : physicalWindow y r R F = {w : Joint | w.2 ∈ Metric.ball y R ∧ chartAngle c w < r})
    (hPhase : ∀ z ∈ normalProduct y r R, F z ∈ O ∧ z.2 ∈ O ∧
      (chartAngle c (physicalPoint F z)) ^ 2 / 4 = ‖z.1‖ ^ 2 / 4)
    (hInv : ContDiffOn ℝ ∞ Linv (physicalWindow y r R F))
    (hLeft : ∀ z ∈ normalProduct y r R, Linv (physicalPoint F z) = z)
    (hRight : ∀ w ∈ physicalWindow y r R F,
      Linv w ∈ normalProduct y r R ∧ physicalPoint F (Linv w) = w ∧ (Linv w).2 = w.2) :
    ∃ χ : Joint → ℝ, localCutoffData c y O r R a F (radialBump a ha) (centralBump y R hR) χ := by
  let β := radialBump a ha
  let ξ := centralBump y R hR
  have hβ : β.rOut < r ^ 2 := pow_lt_pow_left₀ har ha.le (by decide : (2 : ℕ) ≠ 0)
  have hξ : ξ.rOut < R := by
    change 2 * R / 3 < R
    linarith
  have hOut : Real.sqrt β.rOut = a := Real.sqrt_sq ha.le
  have hIn : Real.sqrt β.rIn = a / 2 := Real.sqrt_sq (by positivity)
  obtain ⟨_hCont, _hZero, _hUnit, _hOutside, _hAngleSm, _hNorm,
    hK, hKV, hKO, hA, hAK, hBounds, χ, hχ, hSupport, hχunit, hχvalue, hχzero, _hOne, hGerm⟩ :=
    S4JointPhysicalRadialCutoff.same_round_radial_cutoff_has_compact_physical_support_and_annular_germs
      c O y r R hr hR F Linv hOpen hF hV hPhase hInv hLeft hRight β ξ hβ hξ
  refine ⟨χ, ?_⟩
  change localCutoffData c y O r R a F β ξ χ
  dsimp only [localCutoffData]
  refine ⟨by simpa only [hOut] using hK, by simpa only [hOut] using hKV,
    by simpa only [hOut] using hKO, by simpa only [hOut,hIn] using hA,
    by simpa only [hOut,hIn] using hAK, ?_, hχ, by simpa only [hOut] using hSupport,
    hχunit, hχvalue, hχzero, ?_⟩
  · intro w hw
    have h : β.rIn ≤ (chartAngle c w) ^ 2 :=
      (hBounds w (by simpa only [hOut,hIn] using hw)).1
    exact h
  · simpa only [hOut,hIn] using hGerm

run_cmd recordBoundary "ACTUAL_STEREOGRAPHIC_READ_AND_ORIGINAL_B659_BOUNDARY"

private def finiteCutoffClaim : Prop :=
    let Z := E4 × E4
    let p := sphereMap
    let read := fun (c : Bool) (x : S4) =>
      if c then RoundS4CyclicGeometry.chartInfinityOPH x else RoundS4CyclicGeometry.chartZeroOPH x
    let d := fun (x y : S4) => InnerProductGeometry.angle (y : E5) (x : E5)
    let geom := fun (c : Bool) (y₀ : E4) (O : Set E4) (r R : ℝ)
        (F : Z → E4) (Linv : Z → Z) =>
      let Y := Metric.ball y₀ R
      let Ω := Metric.ball (0 : E4) r ×ˢ Y
      let S := fun z : Z => (F z, z.2)
      let V := S '' Ω
      0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧ IsOpen O ∧
      IsOpen V ∧ ContDiffOn ℝ ∞ F Ω ∧
      V = {w : Z | w.2 ∈ Y ∧ d (p c w.1) (p c w.2) < r} ∧
      (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ (d (p c (F z)) (p c z.2)) ^ 2 / 4 = ‖z.1‖ ^ 2 / 4) ∧
      ContDiffOn ℝ ∞ Linv V ∧
      (∀ z ∈ Ω, Linv (S z) = z) ∧
      (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
      ∀ v ∈ Y, ∀ x : S4, d x (p c v) < r → x ∈ Set.range (p c)
    ∀ (keep : Bool → E4 → Set E4 → ℝ → ℝ → (Z → E4) → (Z → Z) → Prop),
    (∀ q : S4, ∃ (c : Bool) (y₀ : E4) (O : Set E4) (r R : ℝ) (F : Z → E4) (Linv : Z → Z),
      p c y₀ = q ∧ geom c y₀ O r R F Linv ∧ keep c y₀ O r R F Linv) →
    ∃ (n : ℕ) (c : Fin n → Bool) (y₀ : Fin n → E4) (O : Fin n → Set E4)
      (r R : Fin n → ℝ) (F : Fin n → Z → E4) (Linv : Fin n → Z → Z),
    (∀ i, geom (c i) (y₀ i) (O i) (r i) (R i) (F i) (Linv i) ∧
      keep (c i) (y₀ i) (O i) (r i) (R i) (F i) (Linv i)) ∧
    ∃ (a : ℝ) (β : ContDiffBump (0 : ℝ))
       (ξ : (i : Fin n) → ContDiffBump (y₀ i))
       (ρ : Fin n → S4 → ℝ) (χ : Fin n → Z → ℝ),
      0 < a ∧ a < Real.pi / 2 ∧ (∀ i, a < r i) ∧
      β.rIn = (a / 2) ^ 2 ∧ β.rOut = a ^ 2 ∧
      (∀ i, (ξ i).rIn = R i / 3 ∧ (ξ i).rOut = 2 * R i / 3) ∧
      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      (∀ i, tsupport (ρ i) ⊆ p (c i) '' Metric.ball (y₀ i) (R i / 3)) ∧
      (∀ i q, 0 ≤ ρ i q ∧ ρ i q ≤ 1) ∧
      (∀ q : S4, ∑ i : Fin n, ρ i q = 1) ∧
      (∀ i x y, y ∈ tsupport (ρ i) → d x y < a →
        x ∈ Set.range (p (c i)) ∧ y ∈ Set.range (p (c i)) ∧ ξ i (read (c i) y) = 1) ∧
      (∀ i,
        let Ω := Metric.ball (0 : E4) (r i) ×ˢ Metric.ball (y₀ i) (R i)
        let S := fun z : Z => (F i z, z.2)
        let V := S '' Ω
        let K := S '' (Metric.closedBall (0 : E4) a ×ˢ Metric.closedBall (y₀ i) ((ξ i).rOut))
        let A := S '' ((Metric.closedBall (0 : E4) a \ Metric.ball (0 : E4) (a / 2)) ×ˢ
          Metric.closedBall (y₀ i) ((ξ i).rOut))
        IsCompact K ∧ K ⊆ V ∧ K ⊆ O i ×ˢ O i ∧
        IsCompact A ∧ A ⊆ K ∧
        (∀ w ∈ A, (a / 2) ^ 2 ≤ (d (p (c i) w.1) (p (c i) w.2)) ^ 2) ∧
        ContDiff ℝ ∞ (χ i) ∧ tsupport (χ i) ⊆ K ∧
        (∀ w : Z, 0 ≤ χ i w ∧ χ i w ≤ 1) ∧
        (∀ w ∈ V, χ i w = β ((d (p (c i) w.1) (p (c i) w.2)) ^ 2) * ξ i w.2) ∧
        (∀ w : Z, w ∉ V → χ i w = 0) ∧
        (∀ w : Z, w ∉ A →
          (fun x : E4 => χ i (x, w.2)) =ᶠ[𝓝 w.1] (fun _ => χ i w))) ∧
      let lift := fun (i : Fin n) (x y : S4) => by
        classical
        exact if x ∈ Set.range (p (c i)) ∧ y ∈ Set.range (p (c i)) then
          χ i (read (c i) x, read (c i) y) else 0
      (∀ x y : S4, (∑ i : Fin n, ρ i y * lift i x y) = β ((d x y) ^ 2)) ∧
      Continuous (fun s : ℝ => β (s ^ 2)) ∧ β 0 = 1 ∧
      (∀ s : ℝ, 0 ≤ β (s ^ 2) ∧ β (s ^ 2) ≤ 1) ∧
      (∀ s : ℝ, a ≤ s → β (s ^ 2) = 0)

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem actual_finite_center_caps_have_one_radial_cutoff_and_a_smooth_right_partition : finiteCutoffClaim := by
  unfold finiteCutoffClaim
  intro Z p read d geom keep supplied
  classical
  choose cAll yAll OAll rAll RAll FAll invAll hAll using supplied
  let W (q : S4) : Set S4 := p (cAll q) '' Metric.ball (yAll q) (RAll q / 3)
  have hRO (q : S4) : 0 < RAll q := (hAll q).2.1.2.2.1
  have hWOpen (q : S4) : IsOpen (W q) :=
    isOpen_sphereMap_image (cAll q) Metric.isOpen_ball
  have hWPoint (q : S4) : q ∈ W q := by
    refine ⟨yAll q, Metric.mem_ball_self ?_, (hAll q).1⟩
    linarith [hRO q]
  obtain ⟨n, centers, hCover⟩ := finite_center_cover W hWOpen hWPoint
  let c (i : Fin n) := cAll (centers i)
  let y (i : Fin n) := yAll (centers i)
  let O (i : Fin n) := OAll (centers i)
  let r (i : Fin n) := rAll (centers i)
  let R (i : Fin n) := RAll (centers i)
  let F (i : Fin n) := FAll (centers i)
  let Linv (i : Fin n) := invAll (centers i)
  have hCarry (i : Fin n) : geom (c i) (y i) (O i) (r i) (R i) (F i) (Linv i) ∧
      keep (c i) (y i) (O i) (r i) (R i) (F i) (Linv i) := (hAll (centers i)).2
  refine ⟨n,c,y,O,r,R,F,Linv,hCarry,?_⟩
  have hr (i : Fin n) : 0 < r i := (hCarry i).1.1
  have hR (i : Fin n) : 0 < R i := hRO (centers i)
  obtain ⟨a,ha,haHalf,har⟩ := common_positive_radius r hr (by positivity : 0 < Real.pi / 2)
  let β := radialBump a ha
  let ξ (i : Fin n) : ContDiffBump (y i) := centralBump (y i) (R i) (hR i)
  let centerImage (i : Fin n) : Set S4 := W (centers i)
  obtain ⟨ρPack,hSub⟩ : ∃ g : SmoothPartitionOfUnity (Fin n) (𝓡 4) S4 Set.univ,
      g.IsSubordinate centerImage :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ centerImage
      (fun i => hWOpen (centers i)) hCover
  let ρ (i : Fin n) (q : S4) : ℝ := ρPack i q
  have hρSmooth (i : Fin n) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i) := (ρPack i).contMDiff
  have hρSupport (i : Fin n) : tsupport (ρ i) ⊆
      p (c i) '' Metric.ball (y i) (R i / 3) := hSub i
  have hρBound (i : Fin n) (q : S4) : 0 ≤ ρ i q ∧ ρ i q ≤ 1 :=
    ⟨ρPack.nonneg i q,ρPack.le_one i q⟩
  have hρOne (q : S4) : ∑ i : Fin n, ρ i q = 1 :=
    sum_one_of_finite_partition (𝓡 4) n ρPack q
  run_tac do liftM (recordBoundary "ACTUAL_FINITE_CENTER_IMAGES_AND_SMOOTH_RIGHT_PARTITION")
  have hLocal (i : Fin n) : ∃ chi : Z → ℝ,
      localCutoffData (c i) (y i) (O i) (r i) (R i) a (F i) β (ξ i) chi := by
    obtain ⟨hri, _hriHalf, hRi, _hO, hV, hF, hVShape, hPhase, hI, hIL, hIR, _hCap⟩ := (hCarry i).1
    exact actual_local_cutoff (c i) (y i) (O i) (r i) (R i) a (F i) (Linv i)
      hri hRi ha (har i) hV hF hVShape hPhase hI hIL hIR
  choose χ hχ using hLocal
  have hVShape (i : Fin n) :
      physicalWindow (y i) (r i) (R i) (F i) =
        {w : Z | w.2 ∈ Metric.ball (y i) (R i) ∧ d (p (c i) w.1) (p (c i) w.2) < r i} := by
    obtain ⟨_,_,_,_,_,_,hShape,_⟩ := (hCarry i).1
    exact hShape
  have hCap (i : Fin n) (v : E4) (hv : v ∈ Metric.ball (y i) (R i))
      (x : S4) (h : d x (p (c i) v) < r i) : x ∈ Set.range (p (c i)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hRange⟩ := (hCarry i).1
    exact hRange v hv x h
  have hχFormula (i : Fin n) :
      (∀ w ∈ physicalWindow (y i) (r i) (R i) (F i),
        χ i w = β ((chartAngle (c i) w) ^ 2) * ξ i w.2) ∧
      ∀ w, w ∉ physicalWindow (y i) (r i) (R i) (F i) → χ i w = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hVal,hZero,_⟩ := hχ i
    exact ⟨hVal,hZero⟩
  have hReadCenter (i : Fin n) (q : S4) (hq : q ∈ tsupport (ρ i)) :
      q ∈ Set.range (p (c i)) ∧ read (c i) q ∈ Metric.ball (y i) (R i / 3) := by
    obtain ⟨v,hv,hvq⟩ := hρSupport i hq
    refine ⟨⟨v,hvq⟩,?_⟩
    have hRead : read (c i) q = v := by
      rw [← hvq]
      exact chartReader_left (c i) v
    rw [hRead]
    exact hv
  have hCenterOuter (i : Fin n) (q : S4) (hq : q ∈ tsupport (ρ i)) :
      read (c i) q ∈ Metric.ball (y i) (R i) :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp (hReadCenter i q hq).2).trans
      (by linarith [hR i]))
  have hCenterOne (i : Fin n) (q : S4) (hq : q ∈ tsupport (ρ i)) :
      ξ i (read (c i) q) = 1 := by
    apply (ξ i).one_of_mem_closedBall
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp (hReadCenter i q hq).2).le
  have hNear (i : Fin n) (x q : S4) (hq : q ∈ tsupport (ρ i)) (hx : d x q < a) :
      x ∈ Set.range (p (c i)) ∧ q ∈ Set.range (p (c i)) ∧ ξ i (read (c i) q) = 1 := by
    have hqRange := (hReadCenter i q hq).1
    have hqValue : p (c i) (read (c i) q) = q := chartReader_right_on_range (c i) hqRange
    have hAngle : d x (p (c i) (read (c i) q)) < r i := by
      rw [hqValue]
      exact hx.trans (har i)
    exact ⟨hCap i (read (c i) q) (hCenterOuter i q hq) x hAngle, hqRange, hCenterOne i q hq⟩
  run_tac do liftM (recordBoundary "EXACT_B659_CUTOFF_ANNULUS_AND_NATIVE_LIFTS")
  let lift (i : Fin n) (x q : S4) : ℝ :=
    if x ∈ Set.range (p (c i)) ∧ q ∈ Set.range (p (c i)) then
      χ i (read (c i) x,read (c i) q) else 0
  have hScalar :
      Continuous (fun s : ℝ => β (s ^ 2)) ∧ β 0 = 1 ∧
      (∀ s : ℝ, 0 ≤ β (s ^ 2) ∧ β (s ^ 2) ≤ 1) ∧
      ∀ s : ℝ, a ≤ s → β (s ^ 2) = 0 :=
    radial_scalar_properties a ha
  have hLift (i : Fin n) (x q : S4) (hWeight : ρ i q ≠ 0) :
      lift i x q = β ((d x q) ^ 2) := by
    have hq : q ∈ tsupport (ρ i) := subset_tsupport (ρ i) hWeight
    by_cases hRange : x ∈ Set.range (p (c i)) ∧ q ∈ Set.range (p (c i))
    · let w : Z := (read (c i) x,read (c i) q)
      have hLiftVal : lift i x q = χ i w := ite_eq_left hRange
      have hX : p (c i) w.1 = x := chartReader_right_on_range (c i) hRange.1
      have hY : p (c i) w.2 = q := chartReader_right_on_range (c i) hRange.2
      have hAngle : chartAngle (c i) w = d x q := by
        change d (p (c i) w.1) (p (c i) w.2) = d x q
        rw [hX,hY]
      by_cases hlt : d x q < a
      · have hw : w ∈ physicalWindow (y i) (r i) (R i) (F i) := by
          rw [hVShape i]
          refine ⟨hCenterOuter i q hq,?_⟩
          change chartAngle (c i) w < r i
          rw [hAngle]
          exact hlt.trans (har i)
        have hξ : ξ i w.2 = 1 := hCenterOne i q hq
        rw [hLiftVal, (hχFormula i).1 w hw, hAngle, hξ, mul_one]
      · have hβzero : β ((d x q) ^ 2) = 0 := hScalar.2.2.2 (d x q) (le_of_not_gt hlt)
        by_cases hw : w ∈ physicalWindow (y i) (r i) (R i) (F i)
        · rw [hLiftVal, (hχFormula i).1 w hw, hAngle,hβzero,zero_mul]
        · rw [hLiftVal, (hχFormula i).2 w hw, hβzero]
    · have hfar : a ≤ d x q := le_of_not_gt fun hlt =>
        hRange ⟨(hNear i x q hq hlt).1,(hNear i x q hq hlt).2.1⟩
      have hLiftZero : lift i x q = 0 := ite_eq_right hRange
      rw [hLiftZero,hScalar.2.2.2 (d x q) hfar]
  have hSum (x q : S4) : ∑ i : Fin n, ρ i q * lift i x q = β ((d x q) ^ 2) :=
    finite_right_weight_sum ρ lift (fun v w => β ((d v w) ^ 2)) hρOne hLift x q
  exact ⟨a,β,ξ,ρ,χ,ha,haHalf,har,rfl,rfl,fun _ => ⟨rfl,rfl⟩,
    hρSmooth,hρSupport,hρBound,hρOne,hNear,hχ,hSum,hScalar⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FiniteCenterHeatCutoffs
