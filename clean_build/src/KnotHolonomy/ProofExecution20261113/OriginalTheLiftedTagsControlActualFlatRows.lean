import KnotHolonomy.ProofExecution20261113.OriginalAllLiftedTagsGiveOneParallelModel
import KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open private Raw Smooth Read readFlat BoundedExact D from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Partition Partition.U Partition.cost spin δ from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private Fam Pair UnitFam Model Jump Split Near Patched polar glue split_jump from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePolarPatchIsFlatAndSplitsTheParallelJump
open private Pins Pins.l Pins.r Pins.y Pins.left Pins.right Pins.cover Pins.label Pins.root
  Pins.a Pins.b Pins.ua Pins.ub Pins.inverse Pins.transport osc from
  KnotHolonomy.ProofExecution20261113.OriginalAllLiftedTagsGiveOneParallelModel
open MeasureTheory
open scoped ENNReal
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows

universe u v w

variable {K : Representative} {I : Type u} {S : Type v} {T : Type w} [Fintype I]
    {P : Partition K I} {B : I → Raw K}

private def readA (ψ : Matrix2 →L[ℝ] ℍ) (A : SmoothConnection K) : Raw K :=
  fun p v => ψ (A.val p v)

private abbrev μ (K : Representative) (ν : ℕ) := patchedConeMeasure K (ν : ℝ)

private def traceMap (ρ : ℍ →L[ℝ] Matrix2) : (Fin 3 → ℍ) →L[ℝ] Triples :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => traceRows (fun i => ρ (x i))
    map_add' := by
      intro x y
      apply PiLp.ext
      intro t
      change (Real.sqrt 2)⁻¹ • ρ (x t.1 + y t.1) t.2.1 t.2.2 =
        (Real.sqrt 2)⁻¹ • ρ (x t.1) t.2.1 t.2.2 + (Real.sqrt 2)⁻¹ • ρ (y t.1) t.2.1 t.2.2
      rw [map_add,Matrix.add_apply,smul_add]
    map_smul' := by
      intro r x
      apply PiLp.ext
      intro t
      change (Real.sqrt 2)⁻¹ • ρ (r • x t.1) t.2.1 t.2.2 =
        r • ((Real.sqrt 2)⁻¹ • ρ (x t.1) t.2.1 t.2.2)
      rw [map_smul,Matrix.smul_apply,smul_comm] }

private def scale (K : Representative) (ν : ℕ) :=
  (eLpNorm (fun _ : Complement K => (1 : ℝ)) 6 (μ K ν)).toReal

private def rel (ν : ℕ) (A Base : SmoothConnection K) :=
  MemLp (fun p => formRows ν A p - formRows ν Base p) 2 (μ K ν)

private def rows (ν : ℕ) (A C : SmoothConnection K) (m : ℝ) :=
  ∃ a : Lp Triples 6 (μ K ν),
    (∀ᵐ p ∂μ K ν, a p = formRows ν A p - formRows ν C p) ∧ ‖a‖ ≤ m

private structure Sample (P : Partition K I) (B : I → Raw K)
    (ψ : Matrix2 →L[ℝ] ℍ) (ν : ℕ) (Base A : SmoothConnection K)
    (g : Fam K I) (M : Lp ℝ 6 (μ K ν)) : Prop where
  unit : UnitFam P g
  relative : rel ν A Base
  residual : ∀ᵐ p ∂μ K ν, ∀ (k : Fin 3) j, p ∈ Partition.U P j →
    ‖δ (B j) (readA ψ A) (g j) p (patchedConeFrame K (ν : ℝ) 1 p k)‖ ≤ M p

private theorem trace_read (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (hρ : ∀ X : Matrix2, X ∈ su2 → ρ (ψ X) = X)
    (ν : ℕ) (A : SmoothConnection K) (p : Complement K) :
    formRows ν A p = traceMap ρ (fun k => readA ψ A p (patchedConeFrame K (ν : ℝ) 1 p k)) := by
  unfold formRows
  change _ = traceRows (fun k => ρ (ψ (A.val p (patchedConeFrame K (ν : ℝ) 1 p k))))
  exact congrArg traceRows (funext fun k => (hρ _ (A.property.1 p _)).symm)

private theorem trace_bound (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (hρ : ∀ X : Matrix2, X ∈ su2 → ρ (ψ X) = X)
    (ν : ℕ) (A C : SmoothConnection K) (p : Complement K) (m : ℝ)
    (h : ∀ k : Fin 3, let v := patchedConeFrame K (ν : ℝ) 1 p k;
      ‖readA ψ C p v - readA ψ A p v‖ ≤ 2 * m) :
    ‖formRows ν A p - formRows ν C p‖ ≤ (2 * ‖traceMap ρ‖) * ‖m‖ := by
  rw [norm_sub_rev,trace_read ρ ψ hρ ν C,trace_read ρ ψ hρ ν A,← map_sub]
  rw [mul_comm (2 : ℝ) ‖traceMap ρ‖,mul_assoc]
  refine ((traceMap ρ).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  exact (h k).trans (mul_le_mul_of_nonneg_left (le_abs_self m) (by norm_num))

private theorem rows_of_bound (ν : ℕ) (hν : 0 < (ν : ℝ)) (Base A C : SmoothConnection K)
    (hA : rel ν A Base) (M : Lp ℝ 6 (μ K ν)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ p ∂μ K ν, ‖formRows ν A p - formRows ν C p‖ ≤ a * ‖b + M p‖) :
    rel ν C Base ∧ rows ν A C (a * (b * scale K ν + ‖M‖)) := by
  let _ : IsFiniteMeasure (μ K ν) := patchedConeMeasure_isFinite K hν
  let x := fun p => formRows ν A p - formRows ν C p
  have hx : Continuous x :=
    (the_same_continuous_smooth_physical_difference_is_bounded_and_square_integrable_from_local_axis_control
      K ν hν A C).1
  have h1 : MemLp (fun _ : Complement K => (1 : ℝ)) 6 (μ K ν) := memLp_const _
  let o := h1.toLp (fun _ => (1 : ℝ))
  let y := b • o + M
  have hle : ∀ᵐ p ∂μ K ν, ‖x p‖ ≤ a * ‖y p‖ := by
    filter_upwards [h,Lp.coeFn_add (b • o) M,Lp.coeFn_smul b o,h1.coeFn_toLp] with p hp hsum hs ho
    change ‖x p‖ ≤ a * ‖(b • o + M) p‖
    change o p = (1 : ℝ) at ho
    rw [hsum,Pi.add_apply,hs,Pi.smul_apply,ho,smul_eq_mul,mul_one]
    exact hp
  have hx6 : MemLp x 6 (μ K ν) :=
    (((Lp.memLp y).norm).const_mul a).mono' hx.aestronglyMeasurable hle
  have hx2 : MemLp x 2 (μ K ν) := hx6.mono_exponent (by norm_num)
  constructor
  · have hr : MemLp (fun p => (formRows ν A p - formRows ν Base p) - x p) 2 (μ K ν) :=
      MemLp.sub hA hx2
    refine hr.ae_eq (Eventually.of_forall fun p => ?_)
    change (formRows ν A p - formRows ν Base p) - (formRows ν A p - formRows ν C p) =
      formRows ν C p - formRows ν Base p
    abel
  · refine ⟨hx6.toLp x,hx6.coeFn_toLp,?_⟩
    have hy : ‖y‖ ≤ b * scale K ν + ‖M‖ := by
      have ho : ‖o‖ = scale K ν := Lp.norm_toLp _ h1
      let _ : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
      refine (norm_add_le (b • o) M).trans ?_
      rw [norm_smul,Real.norm_of_nonneg hb,ho]
    refine le_trans (b := a * ‖y‖) ?_ (mul_le_mul_of_nonneg_left hy ha)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hx6.coeFn_toLp,hle] with p hp hp'
    rw [hp]
    exact hp'

private theorem compare_rows (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) (h : Read ρ ψ)
    (ν : ℕ) (hν : 0 < (ν : ℝ)) (Base A : SmoothConnection K)
    (J : I → FlatConnection K) (hJ : ∀ i, B i = readFlat ψ (J i))
    (g : Fam K I) (M : Lp ℝ 6 (μ K ν)) (hs : Sample P B ψ ν Base A g M)
    (Q : ℝ) (hQ : 0 ≤ Q)
    (hq : ∀ p k, Partition.cost P p (patchedConeFrame K (ν : ℝ) 1 p k) ≤ Q)
    (H : Pair K I) (hH : Model P B H) (hne : Near P H g (1/2))
    (d : ℝ) (hd : 0 ≤ d) (hnear : Near P H g d) :
    ∃ C : FlatConnection K, Patched P B H (polar P H g) (readFlat ψ C) ∧
      rel ν C.val Base ∧ rows ν A C.val ((2 * ‖traceMap ρ‖) * (Q * d * scale K ν + ‖M‖)) := by
  obtain ⟨C,hV,hbound⟩ := glue ρ ψ h J hJ hH hs.unit hne
  rcases h with ⟨_,_,_,_,_,_,_,_,_,hρ,_⟩
  refine ⟨C,hV,rows_of_bound ν hν Base A C.val hs.relative M _ _ (by positivity)
    (mul_nonneg hQ hd) ?_⟩
  filter_upwards [hs.residual] with p hp
  refine trace_bound ρ ψ (fun X hX => (hρ X hX).1) ν A C.val p (Q * d + M p) ?_
  intro k
  let v := patchedConeFrame K (ν : ℝ) 1 p k
  have h0 : (readA ψ A p v).re = 0 := (hρ _ (A.property.1 p v)).2
  exact (hbound (readA ψ A) d hnear p v (M p) h0 (hp k)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (hq p k) hd) le_rfl)
      (by norm_num))

/-- The constants are selected before the actual slice and its local gauges.
    The near sample used to split a jump need not be that slice. -/
private theorem one_actual_flat_comparison [Fintype S]
    (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) (h : Read ρ ψ)
    (ν : ℕ) (hν : 0 < (ν : ℝ)) (Base : SmoothConnection K)
    (J : I → FlatConnection K) (hJ : ∀ i, B i = readFlat ψ (J i))
    (hex : ∀ C : FlatConnection K, rel ν C.val Base → BoundedExact ν C)
    (R : Pins P B S T)
    (Q : ℝ) (hQ : 0 ≤ Q)
    (hq : ∀ p k, Partition.cost P p (patchedConeFrame K (ν : ℝ) 1 p k) ≤ Q)
    (L : ℝ) (hL : 0 < L) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
    ∀ (A : SmoothConnection K) (η : ℝ), 0 < η → η < ε →
      (∃ (g : Fam K I) (M : Lp ℝ 6 (μ K ν)), Sample P B ψ ν Base A g M ∧
        ‖M‖ ≤ L * η ∧ ∀ t, osc R g t ≤ L * η) →
      ∃ C : FlatConnection K, rel ν C.val Base ∧ rows ν A C.val (D * η) := by
  let Adm : Fam K I → Prop := fun g =>
    ∃ A M, Sample P B ψ ν Base A g M
  have hu (g) (hg : Adm g) : UnitFam P g := by
    obtain ⟨_,_,hs⟩ := hg
    exact hs.unit
  have hsolve (H) (hH : Model P B H) (g) (hg : Adm g) (hne : Near P H g (1/2))
      (X) (hX : Jump P B H X) (r : ℝ) (hr : 0 ≤ r)
      (hx : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖X i j p‖ ≤ r) :
      ∃ c, Split P B H X c := by
    obtain ⟨A,M,hs⟩ := hg
    obtain ⟨C,hV,hfin,_⟩ := compare_rows ρ ψ h ν hν Base A J hJ g M hs Q hQ hq
      H hH hne (1/2) (by norm_num) hne
    exact split_jump ρ ψ h ν C (hex C hfin) hH hV hX r Q hr hQ hx hq
  obtain ⟨ε,D,hε,hD,hctl⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalAllLiftedTagsGiveOneParallelModel.lifted_control
      (P := P) (B := B) (Pins.l R) (Pins.r R) (Pins.y R) (Pins.left R) (Pins.right R)
      (Pins.cover R) (Pins.label R) (Pins.root R) (Pins.a R) (Pins.b R) (Pins.ua R)
      (Pins.ub R) (Pins.inverse R) (Pins.transport R) Adm hu hsolve
  let a := 2 * ‖traceMap ρ‖
  let d := a * (Q * (D * L) * scale K ν + L)
  have ha : 0 ≤ a := by unfold a; positivity
  have hs0 : 0 ≤ scale K ν := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨ε/L,d+1,by positivity,by positivity,?_⟩
  rintro A η hη hη' ⟨g,M,hs,hm,hp⟩
  have hf : L * η < ε := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hη'
  obtain ⟨H,hH,hdist,hne⟩ := hctl g ⟨A,M,hs⟩ (L * η) (mul_pos hL hη) hf hp
  obtain ⟨C,_,hfin,x,hx,hbound⟩ := compare_rows ρ ψ h ν hν Base A J hJ g M hs Q hQ hq
    H hH hne (D * (L*η)) (by positivity) hdist
  refine ⟨C,hfin,x,hx,hbound.trans ?_⟩
  calc
    _ ≤ a * (Q * (D * (L * η)) * scale K ν + L * η) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) ha
    _ = d * η := by unfold d; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hη.le

theorem actual_flat_rows :
    ∀ {K : Representative} {I : Type u} [Fintype I] {S : Type v} [Fintype S] {T : Type w}
      {P : Partition K I} {B : I → Raw K}
      (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ ν : ℕ, 0 < (ν : ℝ) → ∀ (Base : SmoothConnection K) (J : I → FlatConnection K),
    (∀ i, B i = readFlat ψ (J i)) →
    let vol := patchedConeMeasure K (ν : ℝ)
    let relativeToBase := fun C : SmoothConnection K =>
      MemLp (fun p => formRows ν C p - formRows ν Base p) 2 vol
    let rowEstimate := fun (A C : SmoothConnection K) (m : ℝ) =>
      ∃ x : Lp Triples 6 vol, (∀ᵐ p ∂vol, x p = formRows ν A p - formRows ν C p) ∧ ‖x‖ ≤ m
    let sampleAt := fun (A : SmoothConnection K) (g : Fam K I) (M : Lp ℝ 6 vol) =>
      UnitFam P g ∧ relativeToBase A ∧
      ∀ᵐ p ∂vol, ∀ (k : Fin 3) j, p ∈ Partition.U P j →
        ‖δ (B j) (fun q v => ψ (A.val q v)) (g j) p (patchedConeFrame K (ν : ℝ) 1 p k)‖ ≤ M p
    (∀ C : FlatConnection K, relativeToBase C.val → BoundedExact ν C) →
    ∀ (R : Pins P B S T) (Q : ℝ), 0 ≤ Q →
    (∀ p k, Partition.cost P p (patchedConeFrame K (ν : ℝ) 1 p k) ≤ Q) →
    let input := fun (A : SmoothConnection K) (η L₁ L₂ : ℝ) =>
      ∃ (g : Fam K I) (M : Lp ℝ 6 vol), sampleAt A g M ∧
        ‖M‖ ≤ L₁ * η ∧ ∀ t, osc R g t ≤ L₂ * η
    (∀ L : ℝ, 0 < L → ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      ∀ (A : SmoothConnection K) (η : ℝ), 0 < η → η < ε → input A η L L →
        ∃ C : FlatConnection K, relativeToBase C.val ∧ rowEstimate A C.val (D * η)) ∧
    ∀ L₁ L₂ : ℝ, 0 < L₁ → 0 < L₂ → ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      (∀ (A : SmoothConnection K) (η : ℝ), 0 < η → η < ε → input A η L₁ L₂ →
        ∃ C : FlatConnection K, relativeToBase C.val ∧ rowEstimate A C.val (D * η)) ∧
      ∀ b : ℝ, 0 < b → 0 < min ε (b / D) ∧
        ∀ (A : SmoothConnection K) (η : ℝ), 0 < η → η < min ε (b / D) → input A η L₁ L₂ →
          ∃ C : FlatConnection K, relativeToBase C.val ∧ rowEstimate A C.val (D * η) ∧ D * η < b := by
  intro K I instI S instS T P B ρ ψ h ν hν Base J hJ vol relativeToBase rowEstimate sampleAt hex R Q hQ hq input
  have same (L : ℝ) (hL : 0 < L) :
      ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      ∀ (A : SmoothConnection K) (η : ℝ), 0 < η → η < ε → input A η L L →
        ∃ C : FlatConnection K, relativeToBase C.val ∧ rowEstimate A C.val (D * η) := by
    obtain ⟨ε,D,hε,hD,hw⟩ :=
      one_actual_flat_comparison ρ ψ h ν hν Base J hJ hex R Q hQ hq L hL
    refine ⟨ε,D,hε,hD,?_⟩
    rintro A η hη he ⟨g,M,⟨hg,ha,hm⟩,hn,ho⟩
    exact hw A η hη he ⟨g,M,⟨hg,ha,hm⟩,hn,ho⟩
  refine ⟨same,?_⟩
  intro L₁ L₂ h₁ _h₂
  obtain ⟨ε,D,hε,hD,hw⟩ := same (max L₁ L₂) (h₁.trans_le (le_max_left _ _))
  have both (A : SmoothConnection K) (η : ℝ) (hη : 0 < η) (he : η < ε)
      (hin : input A η L₁ L₂) :
      ∃ C : FlatConnection K, relativeToBase C.val ∧ rowEstimate A C.val (D * η) := by
    obtain ⟨g,M,hs,hm,ho⟩ := hin
    exact hw A η hη he ⟨g,M,hs,
      hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le),
      fun t => (ho t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le)⟩
  refine ⟨ε,D,hε,hD,both,?_⟩
  intro b hb
  refine ⟨lt_min hε (div_pos hb hD),?_⟩
  intro A η hη he hin
  obtain ⟨hsmall,hcost⟩ := lt_min_iff.mp he
  obtain ⟨C,hrel,hrows⟩ := both A η hη hsmall hin
  refine ⟨C,hrel,hrows,?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hD).mp hcost

private theorem checkedExpected :
  ∀ {K : Representative} {I : Type u} [Fintype I] {S : Type v} [Fintype S] {T : Type w}
      {P : Partition K I} {B : I → Raw K}
      (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ ν : ℕ, 0 < (ν : ℝ) → ∀ (Base : SmoothConnection K) (J : I → FlatConnection K),
    (∀ i, B i = readFlat ψ (J i)) →
    let vol := patchedConeMeasure K (ν : ℝ)
    let relativeToBase := fun C : SmoothConnection K =>
      MemLp (fun p => formRows ν C p - formRows ν Base p) 2 vol
    let rowEstimate := fun (A C : SmoothConnection K) (m : ℝ) =>
      ∃ x : Lp Triples 6 vol, (∀ᵐ p ∂vol, x p = formRows ν A p - formRows ν C p) ∧ ‖x‖ ≤ m
    let sampleAt := fun (A : SmoothConnection K) (g : Fam K I) (M : Lp ℝ 6 vol) =>
      UnitFam P g ∧ relativeToBase A ∧
      ∀ᵐ p ∂vol, ∀ (k : Fin 3) j, p ∈ Partition.U P j →
        ‖δ (B j) (fun q v => ψ (A.val q v)) (g j) p (patchedConeFrame K (ν : ℝ) 1 p k)‖ ≤ M p
    (∀ C : FlatConnection K, relativeToBase C.val → BoundedExact ν C) →
    ∀ (R : Pins P B S T) (Q : ℝ), 0 ≤ Q →
    (∀ p k, Partition.cost P p (patchedConeFrame K (ν : ℝ) 1 p k) ≤ Q) →
    let input := fun (A : SmoothConnection K) (η L₁ L₂ : ℝ) =>
      ∃ (g : Fam K I) (M : Lp ℝ 6 vol), sampleAt A g M ∧
        ‖M‖ ≤ L₁ * η ∧ ∀ t, osc R g t ≤ L₂ * η
    (∀ L : ℝ, 0 < L → ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      ∀ (A : SmoothConnection K) (η : ℝ), 0 < η → η < ε → input A η L L →
        ∃ C : FlatConnection K, relativeToBase C.val ∧ rowEstimate A C.val (D * η)) ∧
    ∀ L₁ L₂ : ℝ, 0 < L₁ → 0 < L₂ → ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      (∀ (A : SmoothConnection K) (η : ℝ), 0 < η → η < ε → input A η L₁ L₂ →
        ∃ C : FlatConnection K, relativeToBase C.val ∧ rowEstimate A C.val (D * η)) ∧
      ∀ b : ℝ, 0 < b → 0 < min ε (b / D) ∧
        ∀ (A : SmoothConnection K) (η : ℝ), 0 < η → η < min ε (b / D) → input A η L₁ L₂ →
          ∃ C : FlatConnection K, relativeToBase C.val ∧ rowEstimate A C.val (D * η) ∧ D * η < b := actual_flat_rows.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows
