import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Physical := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev EndColor (r : ℕ) := Color r →L[ℝ] Color r
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev haar := (volume : Measure Torus)
private abbrev PhysicalLp (r : ℕ) := Lp (Color r) 2 haar
private abbrev physicalRead (z : Torus) : Physical :=
  WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1173:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0ab91a4219df_B1173_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

-- These typed references reuse the exact frozen B1163 pointwise L² constructor and read.
private def exactCutoffLemma (suffix : Lean.Name) : Lean.Elab.Tactic.TacticM Unit := do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator
  let name := Lean.mkPrivateNameCore mod (mod ++ suffix)
  Lean.Elab.Tactic.closeMainGoal `exact (.const name [])

private theorem physicalRead_measurable : Measurable physicalRead := by
  run_tac exactCutoffLemma `physicalRead_measurable

private def sameHaarMultiplier :
    ∀ {r : ℕ} (a : Torus → EndColor r), AEStronglyMeasurable a haar →
      ∀ K : ℝ, (∀ z, ‖a z‖ ≤ K) → PhysicalLp r →L[ℝ] PhysicalLp r := by
  run_tac exactCutoffLemma `variableMultiplier

private theorem sameHaarMultiplier_read :
    ∀ {r : ℕ} (a : Torus → EndColor r) (ha : AEStronglyMeasurable a haar)
      (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : PhysicalLp r),
      sameHaarMultiplier a ha K hb u =ᵐ[haar] fun z => a z (u z) := by
  run_tac exactCutoffLemma `variableLp_value

private theorem bounded_physical_multiplier {r : ℕ} (a : Physical → EndColor r)
    (ha : Continuous a) (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, ‖a x‖ ≤ K) :
    ∃ T : PhysicalLp r →L[ℝ] PhysicalLp r, ‖T‖ ≤ K ∧
      ∀ f : PhysicalLp r, (fun z => T f z) =ᵐ[haar] fun z => a (physicalRead z) (f z) := by
  let F : Torus → EndColor r := a ∘ physicalRead
  have hF : AEStronglyMeasurable F haar :=
    ha.aestronglyMeasurable.comp_measurable physicalRead_measurable
  have hBound (z : Torus) : ‖F z‖ ≤ K := hb (physicalRead z)
  let T := sameHaarMultiplier F hF K hBound
  have hRead (f : PhysicalLp r) : (fun z => T f z) =ᵐ[haar] fun z => a (physicalRead z) (f z) :=
    sameHaarMultiplier_read F hF K hBound f
  refine ⟨T,T.opNorm_le_bound hK ?_,hRead⟩
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hRead f] with z hz
  rw [hz]
  exact ((a (physicalRead z)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb (physicalRead z)) (norm_nonneg _))

private theorem bounded_physical_scalar_multiplier (r : ℕ) (a : Physical → ℝ)
    (ha : Continuous a) (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |a x| ≤ K) :
    ∃ T : PhysicalLp r →L[ℝ] PhysicalLp r, ‖T‖ ≤ K ∧
      ∀ f : PhysicalLp r, (fun z => T f z) =ᵐ[haar] fun z => a (physicalRead z) • f z := by
  let F (x : Physical) : EndColor r := a x • ContinuousLinearMap.id ℝ (Color r)
  have hF : Continuous F := ha.smul continuous_const
  have hBound (x : Physical) : ‖F x‖ ≤ K := by
    apply (F x).opNorm_le_bound hK
    intro v
    change ‖a x • v‖ ≤ K * ‖v‖
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  exact bounded_physical_multiplier F hF K hK hBound

run_cmd recordBoundary "ACTUAL_B1163_HAAR_MULTIPLIER_AND_SHARP_BOUND_CHECKED"

private theorem diagonal_subtraction {A : Type*} [AddCommGroup A] [Module ℝ A]
    (g : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → Fin 4 → A) :
    -(∑ i : Fin 4, v i i) +
      (∑ i : Fin 4, ∑ j : Fin 4, ((if i = j then (1 : ℝ) else 0) - g i j) • v i j) =
    -(∑ i : Fin 4, ∑ j : Fin 4, g i j • v i j) := by
  have hId :
      (∑ i : Fin 4, ∑ j : Fin 4, (if i = j then (1 : ℝ) else 0) • v i j) = ∑ i : Fin 4, v i i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [sub_smul,Finset.sum_sub_distrib,hId]
  abel

run_cmd recordBoundary "ACTUAL_DIAGONAL_IDENTITY_SUBTRACTION_CHECKED"

theorem actual_normalized_chart_supplies_the_same_periodic_primal_and_adjoint_multipliers :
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
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U → U ⊆ openBox →
    ∀ (g : E → G) (lower : Fin 4 → E → EndA) (zero : E → EndA),
      ContDiffOn ℝ ∞ g U → (∀ x ∈ U, (g x).PosDef) → g x₀ = 1 →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
        ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
          let principalError := fun (i j : Fin 4) (x : E) =>
            (if i = j then 1 else 0) - (g x)⁻¹ i j;
          (∀ i j x, x ∈ V → |principalError i j x| ≤ ε) ∧
          ∀ K : Set E, IsCompact K → K ⊆ V →
            ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ V ∧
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
    U x₀ hU hx₀ hUBox g lower zero hg hPos hCenter hLower hZero ε hε hSmall
  obtain ⟨V,hV,hxV,hVCompact,hVU,hError,hExtend⟩ :=
    the_actual_scalar_body_coefficients_extend_with_the_same_small_principal_error
      A U x₀ hU hx₀ hUBox g lower zero hg hPos hCenter hLower hZero ε hε hSmall
  refine ⟨V,hV,hxV,hVCompact,hVU,hError,?_⟩
  intro K hK hKV
  obtain ⟨θ,hθ,hθCompact,hθV,hθRange,hPlateau,a,b,c,ha,hb,hc,hPeriodic,hSmallA,hPrimalBound,hRead⟩ :=
    hExtend K hK hKV
  refine ⟨θ,hθ,hθCompact,hθV,hθRange,hPlateau,a,b,c,ha,hb,hc,hPeriodic,hSmallA,hPrimalBound,hRead,?_⟩
  intro bstar cstar
  constructor
  · intro f x hx
    have hxBox : x ∈ openBox := hUBox (hVU (subset_closure (hKV hx)))
    have hxClosed : x ∈ closedBox := fun i => ⟨(hxBox i).1.le,(hxBox i).2.le⟩
    have hThetaOne : x ∈ {y | θ y = 1} := interior_subset (hPlateau hx)
    have hOne : θ x = 1 := hThetaOne
    obtain ⟨hAx,hBx,hCx⟩ := hRead x hxClosed
    have haValue (i j : Fin 4) : a i j x = (if i = j then 1 else 0) - (g x)⁻¹ i j := by
      simpa only [hOne,one_mul] using hAx i j
    have hbValue (i : Fin 4) : b i x = lower i x := by
      simpa only [hOne,one_smul] using hBx i
    have hcValue : c x = zero x := by
      simpa only [hOne,one_smul] using hCx
    simp only [haValue,hbValue,hcValue]
    rw [diagonal_subtraction (fun i j => (g x)⁻¹ i j) (fun i j => delta i (delta j f) x)]
  · have hStar :=
      the_actual_periodic_scalar_operator_and_formal_adjoint_have_the_same_second_order_coefficients
        r a b c ha hb hc hPeriodic
    have hBsSmooth (i : Fin 4) : ContDiff ℝ ∞ (bstar i) := hStar.1 i
    have hCsSmooth : ContDiff ℝ ∞ cstar := hStar.2.1
    obtain ⟨M,hM,hBstar,hCstar⟩ := hStar.2.2.2.1
    obtain ⟨N,hN,hB,hC⟩ := hPrimalBound
    choose Au hAuBound hAuRead using fun i j : Fin 4 =>
      bounded_physical_scalar_multiplier r (a i j) (ha i j).continuous ε hε.le (hSmallA i j)
    choose Bu _hBuBound hBuRead using fun i : Fin 4 =>
      bounded_physical_multiplier (b i) (hb i).continuous N hN (hB i)
    choose Bs _hBsBound hBsRead using fun i : Fin 4 =>
      bounded_physical_multiplier (bstar i) (hBsSmooth i).continuous M hM (hBstar i)
    obtain ⟨Cu,_,hCuRead⟩ := bounded_physical_multiplier c hc.continuous N hN hC
    obtain ⟨Cs,_,hCsRead⟩ := bounded_physical_multiplier cstar hCsSmooth.continuous M hM hCstar
    exact ⟨Au,Bu,Bs,Cu,Cs,hAuBound,fun f i j => hAuRead i j f,
      fun f i => hBuRead i f,fun f i => hBsRead i f,hCuRead,hCsRead⟩

run_cmd recordBoundary "ACTUAL_NORMALIZED_PERIODIC_PRIMAL_AND_ADJOINT_MAPS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers
