import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarChartsGiveActualNestedBodySupports
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarFixedBodyCellSuppliesTheSamePeriodicCoefficientsAndCutoff

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1215:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_cbbf1c9f88f6_B1215_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Physical := EuclideanSpace ℝ (Fin 4)
private abbrev Gram4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev EndColor (r : ℕ) := Color r →L[ℝ] Color r
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev haar := (volume : Measure Torus)
private abbrev PhysicalLp (r : ℕ) := Lp (Color r) 2 haar
private abbrev physicalRead (z : Torus) : Physical :=
  WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
private abbrev bodyOpenBox : Set Physical := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
private abbrev bodyClosedBox : Set Physical := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi}
private abbrev bodyLattice (n : Fin 4 → ℤ) : Physical :=
  WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ))

-- Reuse the kernel-checked helpers from the exact pinned parent modules.
elab "bodyCellLemma% " key:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

elab "bodyHaarLemma% " key:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

private abbrev publishedPeriodization {F : Type*} [NormedAddCommGroup F] (f : Physical → F) :
    Physical → F := (bodyCellLemma% "publishedPeriodization") f

private theorem same_inverse_is_smooth {U : Set Physical} {g : Physical → Gram4}
    (hg : ContDiffOn ℝ ∞ g U) (hPositive : ∀ x ∈ U, (g x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹) U :=
  (bodyCellLemma% "same_inverse_is_smooth") hg hPositive

private theorem same_actual_cutoff {U K : Set Physical} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ θ : Physical → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x | θ x = 1} :=
  (bodyCellLemma% "same_actual_cutoff") hU hK hKU

private theorem periodization_properties {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Physical → F} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hInside : Function.support f ⊆ bodyOpenBox) :
    ContDiff ℝ ∞ (publishedPeriodization f) ∧
      (∀ n x, publishedPeriodization f (x + bodyLattice n) = publishedPeriodization f x) ∧
      (∀ x ∈ bodyClosedBox, publishedPeriodization f x = f x) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ x, ‖f x‖ ≤ C) → ∀ x, ‖publishedPeriodization f x‖ ≤ C :=
  (bodyCellLemma% "periodization_properties") hs hc hInside

private theorem cutoff_periodization {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Physical} (hU : IsOpen U) (hUBox : U ⊆ bodyOpenBox)
    {θ : Physical → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθC : HasCompactSupport θ) (hθU : tsupport θ ⊆ U)
    {f : Physical → F} (hf : ContDiffOn ℝ ∞ f U) :
    let q := fun x => θ x • f x
    let t := publishedPeriodization q
    ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ ContDiff ℝ ∞ t ∧
      (∀ n x, t (x + bodyLattice n) = t x) ∧
      (∀ x ∈ bodyClosedBox, t x = q x) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ x, ‖q x‖ ≤ C) → ∀ x, ‖t x‖ ≤ C :=
  (bodyCellLemma% "cutoff_periodization") hU hUBox hθ hθC hθU hf

private theorem bounded_physical_multiplier {r : ℕ} (a : Physical → EndColor r)
    (ha : Continuous a) (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, ‖a x‖ ≤ K) :
    ∃ T : PhysicalLp r →L[ℝ] PhysicalLp r, ‖T‖ ≤ K ∧
      ∀ f : PhysicalLp r, (fun z => T f z) =ᵐ[haar] fun z => a (physicalRead z) (f z) :=
  (bodyHaarLemma% "bounded_physical_multiplier") a ha K hK hb

private theorem bounded_physical_scalar_multiplier (r : ℕ) (a : Physical → ℝ)
    (ha : Continuous a) (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |a x| ≤ K) :
    ∃ T : PhysicalLp r →L[ℝ] PhysicalLp r, ‖T‖ ≤ K ∧
      ∀ f : PhysicalLp r, (fun z => T f z) =ᵐ[haar] fun z => a (physicalRead z) • f z :=
  (bodyHaarLemma% "bounded_physical_scalar_multiplier") r a ha K hK hb

private theorem diagonal_subtraction {A : Type*} [AddCommGroup A] [Module ℝ A]
    (g : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → Fin 4 → A) :
    -(∑ i : Fin 4, v i i) +
      (∑ i : Fin 4, ∑ j : Fin 4, ((if i = j then (1 : ℝ) else 0) - g i j) • v i j) =
    -(∑ i : Fin 4, ∑ j : Fin 4, g i j • v i j) :=
  (bodyHaarLemma% "diagonal_subtraction") g v

run_cmd recordBoundary "EXACT_PUBLISHED_PERIODIZATION_AND_HAAR_HELPERS"

private theorem bodyOpenBox_open : IsOpen bodyOpenBox := by
  have hEq : bodyOpenBox =
      ⋂ i : Fin 4, (fun z : Physical => z.ofLp i) ⁻¹' Ioo (-Real.pi) Real.pi := by
    ext z
    simp only [bodyOpenBox, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hEq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem bodyOpenBox_subset_closedBox : bodyOpenBox ⊆ bodyClosedBox :=
  fun _ h i => ⟨(h i).1.le, (h i).2.le⟩

private theorem periodize_fixed_cutoff {K U : Set Physical} (hK : IsCompact K)
    (hKU : K ⊆ U) (hBox : U ⊆ bodyOpenBox)
    (ρ : Physical → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρK : tsupport ρ ⊆ K) :
    ∃ ρper : Physical → ℝ, ContDiff ℝ ∞ ρper ∧
      (∀ (n : Fin 4 → ℤ) (x : Physical), ρper (x + bodyLattice n) = ρper x) ∧
      EqOn ρper ρ bodyClosedBox ∧
      ∀ x ∈ bodyOpenBox, ρper =ᶠ[𝓝 x] ρ := by
  have hρC : HasCompactSupport ρ := hK.of_isClosed_subset (isClosed_tsupport _) hρK
  have hSupp : Function.support ρ ⊆ bodyOpenBox :=
    (subset_tsupport _).trans (hρK.trans (hKU.trans hBox))
  obtain ⟨hSm, hPer, hClosed, _⟩ := periodization_properties hρ hρC hSupp
  refine ⟨publishedPeriodization ρ, hSm, hPer, hClosed, ?_⟩
  intro x hx
  filter_upwards [bodyOpenBox_open.mem_nhds hx] with y hy
  exact hClosed y (bodyOpenBox_subset_closedBox hy)

run_cmd recordBoundary "SAME_FIXED_CUTOFF_PERIODIZATION_AND_OPEN_GERM"

set_option linter.unusedTactic false in
theorem the_same_selected_body_cell_has_its_actual_periodic_coefficients_multipliers_and_cutoff :
∀ r : ℕ,
  let A := EuclideanSpace ℝ (Fin r);
  let E := EuclideanSpace ℝ (Fin 4);
  let G := Matrix (Fin 4) (Fin 4) ℝ;
  let EndA := A →L[ℝ] A;
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
  let closedBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi};
  let lattice := fun (n : Fin 4 → ℤ) => (WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ)) : E);
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let Tor := UnitAddTorus (Fin 4);
  let mu := (volume : Measure Tor);
  let H := Lp A 2 mu;
  let physRead := fun z : Tor => (WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let delta := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (i : Fin 4) (u : E → F) x => fderiv ℝ u x (d i);
  let I := ContinuousLinearMap.id ℝ A;
  ∀ (U : Set E), IsOpen U → U ⊆ openBox →
    ∀ (g : E → G) (lower : Fin 4 → E → EndA) (zero : E → EndA),
      ContDiffOn ℝ ∞ g U → (∀ x ∈ U, (g x).PosDef) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let principalError := fun (i j : Fin 4) (x : E) =>
        (if i = j then 1 else 0) - (g x)⁻¹ i j;
      ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
        (∀ i j x, x ∈ U → |principalError i j x| ≤ ε) →
        ∀ K : Set E, IsCompact K → K ⊆ U →
          (∀ ρ : E → ℝ, ContDiff ℝ ∞ ρ → tsupport ρ ⊆ K →
            ∃ ρper : E → ℝ, ContDiff ℝ ∞ ρper ∧
              (∀ (n : Fin 4 → ℤ) (x : E), ρper (x + lattice n) = ρper x) ∧
              Set.EqOn ρper ρ closedBox ∧
              ∀ x ∈ openBox, ρper =ᶠ[𝓝 x] ρ) ∧
            ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
              (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x | θ x = 1} ∧
              ∃ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndA) (c : E → EndA),
                (∀ i j, ContDiff ℝ ∞ (a i j)) ∧
                (∀ i, ContDiff ℝ ∞ (b i)) ∧ ContDiff ℝ ∞ c ∧
                (∀ (n : Fin 4 → ℤ) x,
                  (∀ i j, a i j (x + lattice n) = a i j x) ∧
                  (∀ i, b i (x + lattice n) = b i x) ∧ c (x + lattice n) = c x) ∧
                (∀ i j x, |a i j x| ≤ ε) ∧
                (∃ C : ℝ, 0 ≤ C ∧ (∀ i x, ‖b i x‖ ≤ C) ∧ (∀ x, ‖c x‖ ≤ C)) ∧
                (∀ x ∈ closedBox,
                  (∀ i j, a i j x = θ x * principalError i j x) ∧
                  (∀ i, b i x = θ x • lower i x) ∧ c x = θ x • zero x) ∧
                let bstar := fun (j : Fin 4) (x : E) =>
                  ((∑ i : Fin 4, (delta i (a i j) x + delta i (a j i) x)) • I) - (b j x).adjoint;
                let cstar := fun x =>
                  ((∑ i : Fin 4, ∑ j : Fin 4, delta i (delta j (a i j)) x) • I) -
                    (∑ i : Fin 4, (delta i (b i) x).adjoint) + (c x).adjoint;
                (∀ f : E → A, ∀ x ∈ K,
                  -(∑ i : Fin 4, delta i (delta i f) x) +
                    (∑ i : Fin 4, ∑ j : Fin 4, a i j x • delta i (delta j f) x) +
                    (∑ i : Fin 4, b i x (delta i f x)) + c x (f x) =
                  -(∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j • delta i (delta j f) x) +
                    (∑ i : Fin 4, lower i x (delta i f x)) + zero x (f x)) ∧
                ∃ (Au : Fin 4 → Fin 4 → H →L[ℝ] H)
                    (Bu Bs : Fin 4 → H →L[ℝ] H) (Cu Cs : H →L[ℝ] H),
                  (∀ i j, ‖Au i j‖ ≤ ε) ∧
                  (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[mu] fun z => a i j (physRead z) • f z) ∧
                  (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[mu] fun z => b i (physRead z) (f z)) ∧
                  (∀ (f : H) i, (fun z : Tor => Bs i f z) =ᵐ[mu] fun z => bstar i (physRead z) (f z)) ∧
                  (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[mu] fun z => c (physRead z) (f z)) ∧
                  (∀ f : H, (fun z : Tor => Cs f z) =ᵐ[mu] fun z => cstar (physRead z) (f z))

:= by
  classical
  intro r A E G EndA openBox closedBox lattice Tor mu H physRead d delta I
    U hU hUBox g lower zero hg hPos hLower hZero principalError ε hε _hSmall hError K hK hKU
  constructor
  · exact periodize_fixed_cutoff hK hKU hUBox
  run_tac liftM (recordBoundary "EVERY_GIVEN_CUTOFF_PERIODIZED_ON_SAME_CELL")
  obtain ⟨θ, hθ, hθC, hθU, hθRange, hPlateau⟩ := same_actual_cutoff hU hK hKU
  have hInv := same_inverse_is_smooth hg hPos
  have hPrincipal (i j : Fin 4) : ContDiffOn ℝ ∞ (principalError i j) U :=
    contDiffOn_const.sub (contDiffOn_pi.mp (contDiffOn_pi.mp hInv i) j)
  have hp (i j : Fin 4) := cutoff_periodization hU hUBox hθ hθC hθU (hPrincipal i j)
  have hb0 (i : Fin 4) := cutoff_periodization hU hUBox hθ hθC hθU (hLower i)
  have hc0 := cutoff_periodization hU hUBox hθ hθC hθU hZero
  let a : Fin 4 → Fin 4 → E → ℝ :=
    fun i j => publishedPeriodization (fun x => θ x • principalError i j x)
  let b : Fin 4 → E → EndA :=
    fun i => publishedPeriodization (fun x => θ x • lower i x)
  let c : E → EndA := publishedPeriodization (fun x => θ x • zero x)
  have ha (i j : Fin 4) : ContDiff ℝ ∞ (a i j) := (hp i j).2.2.1
  have hb (i : Fin 4) : ContDiff ℝ ∞ (b i) := (hb0 i).2.2.1
  have hc : ContDiff ℝ ∞ c := hc0.2.2.1
  have hPeriodic (n : Fin 4 → ℤ) (x : E) :
      (∀ i j, a i j (x + lattice n) = a i j x) ∧
      (∀ i, b i (x + lattice n) = b i x) ∧ c (x + lattice n) = c x :=
    ⟨fun i j => (hp i j).2.2.2.1 n x, fun i => (hb0 i).2.2.2.1 n x, hc0.2.2.2.1 n x⟩
  have hRead (x : E) (hx : x ∈ closedBox) :
      (∀ i j, a i j x = θ x * principalError i j x) ∧
      (∀ i, b i x = θ x • lower i x) ∧ c x = θ x • zero x :=
    ⟨fun i j => (hp i j).2.2.2.2.1 x hx,
      fun i => (hb0 i).2.2.2.2.1 x hx, hc0.2.2.2.2.1 x hx⟩
  have hSmallA (i j : Fin 4) (x : E) : |a i j x| ≤ ε := by
    rw [← Real.norm_eq_abs]
    apply (hp i j).2.2.2.2.2 ε hε.le _ x
    intro p
    by_cases h : p ∈ U
    · change ‖θ p * principalError i j p‖ ≤ ε
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθRange p).1]
      calc
        _ ≤ θ p * ε := mul_le_mul_of_nonneg_left (hError i j p h) (hθRange p).1
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (hθRange p).2 hε.le
        _ = ε := one_mul ε
    · have hθzero : θ p = 0 := image_eq_zero_of_notMem_tsupport (fun hp => h (hθU hp))
      simpa [hθzero] using hε.le
  run_tac liftM (recordBoundary "SAME_SELECTED_OPEN_CELL_AND_UNCHANGED_PRINCIPAL_EPSILON")
  have hLowerBounds (i : Fin 4) :=
    (hb0 i).1.continuous.bounded_above_of_compact_support (hb0 i).2.1
  choose lowerBound hLowerBound using hLowerBounds
  obtain ⟨zeroBound, hZeroBound⟩ := hc0.1.continuous.bounded_above_of_compact_support hc0.2.1
  let N : ℝ := max (max 0 zeroBound)
    ((Finset.univ : Finset (Fin 4)).sum fun i => max 0 (lowerBound i))
  have hN : 0 ≤ N := (le_max_left 0 zeroBound).trans (le_max_left _ _)
  have hNZero : zeroBound ≤ N := (le_max_right 0 zeroBound).trans (le_max_left _ _)
  have hNLower (i : Fin 4) : lowerBound i ≤ N := by
    have hSingle : max 0 (lowerBound i) ≤
        (Finset.univ : Finset (Fin 4)).sum (fun j => max 0 (lowerBound j)) :=
      Finset.single_le_sum (fun j _ => le_max_left 0 (lowerBound j)) (Finset.mem_univ i)
    exact (le_max_right 0 (lowerBound i)).trans (hSingle.trans (le_max_right _ _))
  have hBoundB (i : Fin 4) (x : E) : ‖b i x‖ ≤ N :=
    (hb0 i).2.2.2.2.2 N hN (fun p => (hLowerBound i p).trans (hNLower i)) x
  have hBoundC (x : E) : ‖c x‖ ≤ N :=
    hc0.2.2.2.2.2 N hN (fun p => (hZeroBound p).trans hNZero) x
  refine ⟨θ,hθ,hθC,hθU,hθRange,hPlateau,a,b,c,ha,hb,hc,hPeriodic,hSmallA,
    ⟨N,hN,hBoundB,hBoundC⟩,hRead,?_⟩
  intro bstar cstar
  constructor
  · intro f x hx
    have hxBox : x ∈ openBox := hUBox (hKU hx)
    have hxClosed : x ∈ closedBox := bodyOpenBox_subset_closedBox hxBox
    have hThetaOne : x ∈ {y | θ y = 1} := interior_subset (hPlateau hx)
    have hOne : θ x = 1 := hThetaOne
    obtain ⟨hAx,hBx,hCx⟩ := hRead x hxClosed
    have haValue (i j : Fin 4) : a i j x = (if i = j then 1 else 0) - (g x)⁻¹ i j := by
      simpa only [hOne, one_mul] using hAx i j
    have hbValue (i : Fin 4) : b i x = lower i x := by
      simpa only [hOne, one_smul] using hBx i
    have hcValue : c x = zero x := by
      simpa only [hOne, one_smul] using hCx
    simp only [haValue,hbValue,hcValue]
    rw [diagonal_subtraction (fun i j => (g x)⁻¹ i j) (fun i j => delta i (delta j f) x)]
  run_tac liftM (recordBoundary "EXACT_PRIMAL_OPERATOR_ON_THE_GIVEN_K")
  have hStar :=
    the_actual_periodic_scalar_operator_and_formal_adjoint_have_the_same_second_order_coefficients
      r a b c ha hb hc hPeriodic
  have hBsSmooth (i : Fin 4) : ContDiff ℝ ∞ (bstar i) := hStar.1 i
  have hCsSmooth : ContDiff ℝ ∞ cstar := hStar.2.1
  obtain ⟨M,hM,hBstar,hCstar⟩ := hStar.2.2.2.1
  run_tac liftM (recordBoundary "SAME_ACTUAL_FORMAL_ADJOINT_COEFFICIENTS")
  choose Au hAuBound hAuRead using fun i j : Fin 4 =>
    bounded_physical_scalar_multiplier r (a i j) (ha i j).continuous ε hε.le (hSmallA i j)
  choose Bu _hBuBound hBuRead using fun i : Fin 4 =>
    bounded_physical_multiplier (b i) (hb i).continuous N hN (hBoundB i)
  choose Bs _hBsBound hBsRead using fun i : Fin 4 =>
    bounded_physical_multiplier (bstar i) (hBsSmooth i).continuous M hM (hBstar i)
  obtain ⟨Cu,_,hCuRead⟩ := bounded_physical_multiplier c hc.continuous N hN hBoundC
  obtain ⟨Cs,_,hCsRead⟩ := bounded_physical_multiplier cstar hCsSmooth.continuous M hM hCstar
  run_tac liftM (recordBoundary "SAME_FIVE_REAL_HAAR_MULTIPLIERS")
  exact ⟨Au,Bu,Bs,Cu,Cs,hAuBound,fun f i j => hAuRead i j f,
    fun f i => hBuRead i f,fun f i => hBsRead i f,hCuRead,hCsRead⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarFixedBodyCellSuppliesTheSamePeriodicCoefficientsAndCutoff
