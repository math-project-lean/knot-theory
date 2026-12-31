import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFixedBodyCellSuppliesTheSamePeriodicCoefficientsAndCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedRegularCellHasTheSamePeriodicInverseAndCutoff

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSingularBodyCellHasItsTwoActualCutsAndPeriodicDefects

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1270:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_db028df97ae2_B1270_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := EuclideanSpace ℝ (Fin 4)

private abbrev openCell : Set V4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}

private abbrev closedCell : Set V4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi}

private def cellLattice (n : Fin 4 → ℤ) : V4 :=
  WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ))

private theorem translate_into_cell (y : V4) : ∃ n : Fin 4 → ℤ, y + cellLattice n ∈ closedCell := by
  have hPeriod : 0 < 2 * Real.pi := by positivity
  let n (i : Fin 4) : ℤ := toIocDiv hPeriod (-Real.pi) (y.ofLp i)
  refine ⟨fun i => -n i, ?_⟩
  intro i
  have ht := sub_toIocDiv_zsmul_mem_Ioc hPeriod (-Real.pi) (y.ofLp i)
  change y.ofLp i - (n i) • (2 * Real.pi) ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) at ht
  have hEq : (y + cellLattice (fun j => -n j)).ofLp i = y.ofLp i - (n i) • (2 * Real.pi) := by
    change y.ofLp i + (2 * Real.pi) * ((-n i : ℤ) : ℝ) = _
    rw [Int.cast_neg, zsmul_eq_mul]
    ring
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at ht
  change (y + cellLattice (fun j => -n j)).ofLp i ∈ Icc (-Real.pi) Real.pi
  rw [hEq]
  exact ⟨ht.1.le, ht.2⟩

private theorem positive_seam_gap {a t : ℝ} (h : a < t ∧ t < 2 * Real.pi - a) (n : ℤ) :
    a < |t + (2 * Real.pi) * (n : ℝ)| := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  by_cases hn : 0 ≤ n
  · have hnR : 0 ≤ (n : ℝ) := by exact_mod_cast hn
    have hs : t ≤ t + (2 * Real.pi) * (n : ℝ) :=
      le_add_of_nonneg_right (mul_nonneg hπ hnR)
    exact h.1.trans_le (hs.trans (le_abs_self _))
  · have hnR : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_left hnR hπ
    have hs : a < -(t + (2 * Real.pi) * (n : ℝ)) := by linarith [h.2]
    exact hs.trans_le (neg_le_abs _)

private theorem periodic_closed_cell_germ {K : Set V4} (hK : IsCompact K) (hKBox : K ⊆ openCell)
    {cut per : V4 → ℝ} (hCut : tsupport cut ⊆ K)
    (hPer : ∀ n y, per (y + cellLattice n) = per y)
    (hEq : EqOn per cut closedCell) (hOpen : ∀ x ∈ openCell, per =ᶠ[𝓝 x] cut) :
    ∀ x ∈ closedCell, per =ᶠ[𝓝 x] cut := by
  classical
  intro x hx
  by_cases hxOpen : x ∈ openCell
  · exact hOpen x hxOpen
  have hFace : ∃ i : Fin 4, x.ofLp i ∉ Ioo (-Real.pi) Real.pi := by
    by_contra hn
    apply hxOpen
    intro i
    by_contra hi
    exact hn ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hFace
  have hEdge : x.ofLp i = -Real.pi ∨ x.ofLp i = Real.pi := by
    rcases eq_or_lt_of_le (hx i).1 with hLeft | hLeft
    · exact Or.inl hLeft.symm
    · exact Or.inr ((hx i).2.antisymm (le_of_not_gt fun hRight => hi ⟨hLeft, hRight⟩))
  let absCoord (y : V4) : ℝ := |y.ofLp i|
  have hAbs : Continuous absCoord := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs
  let vals := insert 0 (absCoord '' K)
  have hVals : IsCompact vals := (hK.image hAbs).insert 0
  have hZeroVal : (0 : ℝ) ∈ vals := Set.mem_insert _ _
  obtain ⟨a, ha⟩ := hVals.exists_isGreatest ⟨0, hZeroVal⟩
  have haRange : a < Real.pi := by
    rcases Set.mem_insert_iff.mp ha.1 with hzero | himage
    · rw [hzero]
      exact Real.pi_pos
    · obtain ⟨y, hy, rfl⟩ := himage
      exact abs_lt.mpr (hKBox hy i)
  have haBound (y : V4) (hy : y ∈ K) : |y.ofLp i| ≤ a :=
    ha.2 (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)
  let band := Ioo (x.ofLp i - (Real.pi - a)) (x.ofLp i + (Real.pi - a))
  have hxBand : x.ofLp i ∈ band := by
    change x.ofLp i - (Real.pi - a) < x.ofLp i ∧ x.ofLp i < x.ofLp i + (Real.pi - a)
    constructor <;> linarith
  have hBand : ∀ᶠ y in 𝓝 x, y.ofLp i ∈ band :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mem_nhds hxBand
  have cut_zero {y : V4} (hy : y ∉ K) : cut y = 0 := by
    by_contra hn
    exact hy (hCut (subset_closure hn))
  filter_upwards [hBand] with y hy
  have gap (n : ℤ) : a < |y.ofLp i + (2 * Real.pi) * (n : ℝ)| := by
    change x.ofLp i - (Real.pi - a) < y.ofLp i ∧ y.ofLp i < x.ofLp i + (Real.pi - a) at hy
    rcases hEdge with hEdge | hEdge
    · rw [hEdge] at hy
      have hs := positive_seam_gap (t := -y.ofLp i) (a := a)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩ (-n)
      have hNeg : -y.ofLp i + (2 * Real.pi) * ((-n : ℤ) : ℝ) =
          -(y.ofLp i + (2 * Real.pi) * (n : ℝ)) := by
        rw [Int.cast_neg]
        ring
      simpa only [hNeg, abs_neg] using hs
    · rw [hEdge] at hy
      exact positive_seam_gap ⟨by linarith [hy.1], by linarith [hy.2]⟩ n
  have hyNot : y ∉ K := by
    intro hyK
    have hh := gap 0
    simp only [Int.cast_zero, mul_zero, add_zero] at hh
    exact (not_lt_of_ge (haBound y hyK)) hh
  obtain ⟨n, hn⟩ := translate_into_cell y
  have hyNNot : y + cellLattice n ∉ K := by
    intro hyK
    have hValue := haBound (y + cellLattice n) hyK
    change |y.ofLp i + (2 * Real.pi) * (n i : ℝ)| ≤ a at hValue
    exact (not_lt_of_ge hValue) (gap (n i))
  exact (hPer n y).symm.trans ((hEq hn).trans ((cut_zero hyNNot).trans (cut_zero hyNot).symm))

private theorem physical_read_in_cell (z : UnitAddTorus (Fin 4)) :
    (WithLp.toLp 2 ((2 * Real.pi) •
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : V4) ∈ closedCell := by
  let w := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z
  intro i
  have hi := w.property i
  change -(1/2 : ℝ) < w.val i ∧ w.val i ≤ -(1/2 : ℝ) + 1 at hi
  change -Real.pi ≤ (2 * Real.pi) * w.val i ∧ (2 * Real.pi) * w.val i ≤ Real.pi
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hi.1.le hπ]
  · nlinarith [mul_le_mul_of_nonneg_left hi.2 hπ]

private theorem same_inverse_right_defect {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P S M Inv W : H →L[ℝ] H) (hProduct : P.comp S = M.comp P + W)
    (hW : IsCompactOperator W)
    (hKR : IsCompactOperator (ContinuousLinearMap.id ℝ H - P.comp Inv : H →L[ℝ] H)) :
    (M.comp M - P.comp (S.comp (Inv.comp M)) =
      M.comp ((ContinuousLinearMap.id ℝ H - P.comp Inv).comp M) - W.comp (Inv.comp M)) ∧
      IsCompactOperator (M.comp M - P.comp (S.comp (Inv.comp M)) : H →L[ℝ] H) := by
  have hEq : M.comp M - P.comp (S.comp (Inv.comp M)) =
      M.comp ((ContinuousLinearMap.id ℝ H - P.comp Inv).comp M) - W.comp (Inv.comp M) := by
    have product (x : H) : P (S x) = M (P x) + W x := DFunLike.congr_fun hProduct x
    ext x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply]
    rw [product, map_sub]
    abel
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact ((hKR.comp_clm M).clm_comp M).sub (hW.comp_clm (Inv.comp M))

run_cmd recordBoundary "ACTUAL_CLOSED_FACE_GERMS_AND_SHARED_RIGHT_DEFECT_ALGEBRA"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_normalized_body_cell_has_one_inverse_and_two_exact_periodic_cuts :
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
          ∀ (χ η : E → ℝ),
            ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
            ContDiff ℝ ∞ η → tsupport η ⊆ K →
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
                  (∀ f : H, (fun z : Tor => Cs f z) =ᵐ[mu] fun z => cstar (physRead z) (f z)) ∧
                  let LC := Lp ℂ 2 mu;
                  let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
                  let coeff := fun s : Fin r =>
                    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)).compLpL 2 mu;
                  let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
                  let Id := ContinuousLinearMap.id ℝ H;
                  ∃ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
                    ‖J0‖ ≤ 1 ∧ (∀ i, ‖D i‖ ≤ 1) ∧ (∀ i j, ‖T i j‖ ≤ 1) ∧
                    (∀ (f : H) s k, F.repr (coeff s (J0 f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff s f) k) ∧
                    (∀ (f : H) s i k, F.repr (coeff s (D i f)) k =
                      (Complex.I * (k i : ℂ)) * F.repr (coeff s (J0 f)) k) ∧
                    (∀ (f : H) s i j k, F.repr (coeff s (T i j f)) k =
                      (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (J0 f)) k) ∧
                    J0 - (∑ i : Fin 4, T i i) = Id ∧ IsCompactOperator J0 ∧
                    (∀ i, IsCompactOperator (D i)) ∧
                    let P := -(∑ i : Fin 4, T i i) +
                      (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
                      (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0;
                    ∃ Inv : H →L[ℝ] H,
                      ‖Inv‖ ≤ (1 - 16 * ε)⁻¹ ∧
                      IsCompactOperator (Id - Inv.comp P : H →L[ℝ] H) ∧
                      IsCompactOperator (Id - P.comp Inv : H →L[ℝ] H) ∧
                      ∀ ηSlot : Bool,
                        let cut := if ηSlot then η else χ;
                        ∃ (per : E → ℝ) (M S W : H →L[ℝ] H)
                          (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H),
                          ContDiff ℝ ∞ per ∧ (∀ n x, per (x + lattice n) = per x) ∧
                          Set.EqOn per cut closedBox ∧
                          (∀ x ∈ closedBox, per =ᶠ[𝓝 x] cut) ∧
                          (∀ f : H, (fun z : Tor => M f z) =ᵐ[mu] fun z => cut (physRead z) • f z) ∧
                          (∀ (f : H) i, (fun z : Tor => M1 i f z) =ᵐ[mu]
                            fun z => delta i cut (physRead z) • f z) ∧
                          (∀ (f : H) i j, (fun z : Tor => M2 i j f z) =ᵐ[mu]
                            fun z => delta i (delta j cut) (physRead z) • f z) ∧
                          J0.comp S = M.comp J0 ∧
                          (∀ i, (D i).comp S = M.comp (D i) + (M1 i).comp J0) ∧
                          (∀ i j, (T i j).comp S = M.comp (T i j) +
                            ((M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J0)) ∧
                          P.comp S = M.comp P + W ∧ IsCompactOperator W ∧
                          (M.comp M - P.comp (S.comp (Inv.comp M)) =
                            M.comp ((Id - P.comp Inv).comp M) - W.comp (Inv.comp M)) ∧
                          IsCompactOperator
                            (M.comp M - P.comp (S.comp (Inv.comp M)) : H →L[ℝ] H)


:= by
  classical
  intro r A E G EndA openBox closedBox lattice
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro Tor mu H physRead d delta I U hU hUBox g lower zero hg hPos hLower hZero
    principalError ε hε hεSmall hError K hK hKU χ η hχ hχK hη hηK
  have hCell :=
    OriginalASDScalarFixedBodyCellSuppliesTheSamePeriodicCoefficientsAndCutoff.the_same_selected_body_cell_has_its_actual_periodic_coefficients_multipliers_and_cutoff
      r U hU hUBox g lower zero hg hPos hLower hZero ε hε hεSmall hError K hK hKU
  obtain ⟨periodize, θ, hθ, hθC, hθU, hθRange, hθOne, a, b, c, ha, hb, hc, hCoeffsPeriod,
    hPrincipalBound, hLowerBound, hCoeffs, hDiff, Au, Bu, Bs, Cu, Cs, hAuBound, hAu, hBu, hBs,
    hCu, hCs⟩ := hCell
  obtain ⟨J0, D, T, hJNorm, hDNorm, hTNorm, hJ, hD, hT, _, hId, hJCompact, hDCompact⟩ :=
    OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets.periodic_scalar_H2_inverse_and_jets_act_on_the_same_real_coefficient_L2 r
  run_tac liftM (recordBoundary "SAME_B1215_CELL_VALUES_AND_ONE_ACTUAL_B1146_FOURIER_GRAPH")
  let cutSlot (slot : Bool) : E → ℝ := if slot then η else χ
  have hCutSmooth (slot : Bool) : ContDiff ℝ ∞ (cutSlot slot) := by
    cases slot
    · exact hχ
    · exact hη
  have hCutSupport (slot : Bool) : tsupport (cutSlot slot) ⊆ K := by
    cases slot
    · exact hχK
    · exact hηK
  choose per hPerSmooth hPerPeriodic hPerBox hPerOpen using
    (fun slot : Bool => periodize (cutSlot slot) (hCutSmooth slot) (hCutSupport slot))
  have hPerClosed (slot : Bool) : ∀ x ∈ closedBox, per slot =ᶠ[𝓝 x] cutSlot slot :=
    periodic_closed_cell_germ hK (hKU.trans hUBox) (hCutSupport slot) (hPerPeriodic slot)
      (hPerBox slot) (hPerOpen slot)
  have hBoxRead (z : Tor) : physRead z ∈ closedBox := physical_read_in_cell z
  run_tac liftM (recordBoundary "SAME_TWO_CUTOFFS_HAVE_ACTUAL_CLOSED_FACE_GERMS")
  choose M M1 M2 hM hM1 hM2 hJcut hDcut hTcut hComm using
    (fun slot : Bool =>
      OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects.same_periodic_body_has_two_compact_defects_against_its_actual_square_cutoff
        r J0 D T hJ hD hT hId hJCompact hDCompact hTNorm (per slot) (hPerSmooth slot) (hPerPeriodic slot))
  have hSmall : 16 * ε < 1 := by linarith
  have joined (slot : Bool) := hComm slot a b c Au Bu Cu hAu hBu hCu ε hε.le hSmall hAuBound
  obtain ⟨_, _, Inv, hInv, hKL, hKR, _⟩ := joined false
  run_tac liftM (recordBoundary "ACTUAL_B1177_PRIMARY_INVERSE_AND_BOTH_BASE_DEFECTS")
  refine ⟨periodize, θ, hθ, hθC, hθU, hθRange, hθOne, a, b, c, ha, hb, hc, hCoeffsPeriod,
    hPrincipalBound, hLowerBound, hCoeffs, hDiff, Au, Bu, Bs, Cu, Cs, hAuBound, hAu, hBu, hBs, hCu, hCs,
    J0, D, T, hJNorm, hDNorm, hTNorm, hJ, hD, hT, hId, hJCompact, hDCompact, ?_⟩
  intro P
  refine ⟨Inv, hInv, hKL, hKR, ?_⟩
  intro slot cut
  let Scut : H →L[ℝ] H :=
    M slot - 2 • (∑ i : Fin 4, (M1 slot i).comp (D i)) - (∑ i : Fin 4, (M2 slot i i).comp J0)
  let actualTerms (i j : Fin 4) :=
    (M1 slot i).comp (D j) + (M1 slot j).comp (D i) + (M2 slot i j).comp J0
  let Id := ContinuousLinearMap.id ℝ H
  let Wcut : H →L[ℝ] H :=
    (∑ i : Fin 4, ∑ j : Fin 4, (Au i j - (if i = j then Id else 0)).comp (actualTerms i j)) +
      (∑ i : Fin 4, (Bu i).comp ((M1 slot i).comp J0))
  have hProduct : P.comp Scut = (M slot).comp P + Wcut := (joined slot).1
  have hWcut : IsCompactOperator Wcut := (joined slot).2.1
  have hRead0 (f : H) :
      (fun z : Tor => M slot f z) =ᵐ[mu] fun z => cut (physRead z) • f z := by
    filter_upwards [hM slot f] with z hz
    exact hz.trans (congrArg (fun t : ℝ => t • f z) (hPerBox slot (hBoxRead z)))
  have hRead1 (f : H) (i : Fin 4) :
      (fun z : Tor => M1 slot i f z) =ᵐ[mu] fun z => delta i cut (physRead z) • f z := by
    filter_upwards [hM1 slot f i] with z hz
    have hAt := (hPerClosed slot (physRead z) (hBoxRead z)).fderiv_eq (𝕜 := ℝ)
    exact hz.trans (congrArg (fun L : E →L[ℝ] ℝ => L (d i) • f z) hAt)
  have hRead2 (f : H) (i j : Fin 4) :
      (fun z : Tor => M2 slot i j f z) =ᵐ[mu] fun z => delta i (delta j cut) (physRead z) • f z := by
    filter_upwards [hM2 slot f i j] with z hz
    have hFirst : delta j (per slot) =ᶠ[𝓝 (physRead z)] delta j cut :=
      ((hPerClosed slot (physRead z) (hBoxRead z)).fderiv (𝕜 := ℝ)).fun_comp
        (fun L : E →L[ℝ] ℝ => L (d j))
    exact hz.trans (congrArg (fun L : E →L[ℝ] ℝ => L (d i) • f z) hFirst.fderiv_eq)
  obtain ⟨hRight, hRightCompact⟩ :=
    same_inverse_right_defect P Scut (M slot) Inv Wcut hProduct hWcut hKR
  exact ⟨per slot, M slot, Scut, Wcut, M1 slot, M2 slot,
    hPerSmooth slot, hPerPeriodic slot, hPerBox slot, hPerClosed slot,
    hRead0, hRead1, hRead2, hJcut slot, hDcut slot, hTcut slot,
    hProduct, hWcut, hRight, hRightCompact⟩
  run_tac liftM (recordBoundary "SAME_INV_ON_BOTH_EXACT_PERIODIC_CUTOFF_DEFECTS")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSingularBodyCellHasItsTwoActualCutsAndPeriodicDefects
