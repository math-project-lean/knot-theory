import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyPrimalRowsUnderItsUnitaryDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame

private theorem compact_plateau {O K : Set (EuclideanSpace ℝ (Fin 4))}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ χ : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ O ∧ K ⊆ interior {x | χ x = 1} := by
  obtain ⟨V, hV, hKV, hVO, hcV⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨W, hW, hVW, hWO, hcW⟩ := exists_open_between_and_isCompact_closure hcV hO hVO
  obtain ⟨χ, hχ, _, hSupp, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW hcV.isClosed hVW
  have hts : tsupport χ = closure W := congrArg closure hSupp
  refine ⟨χ, hχ, ?_, hts ▸ hWO, ?_⟩
  · rwa [HasCompactSupport, hts]
  · have hVOne : V ⊆ {x | χ x = 1} := fun x hx => (hOne x).mp (subset_closure hx)
    exact hKV.trans (interior_maximal hVOne hV)

private theorem lp_sum_ae {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [DecidableEq ι] {μ : Measure X} (s : Finset ι) (f : ι → Lp F 2 μ) :
    (fun x => (∑ i ∈ s, f i : Lp F 2 μ) x) =ᵐ[μ]
      fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero F 2 μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hadd.trans (congrArg ((f a : Lp F 2 μ) x + ·) hsum)

private theorem local_row_ae {X C : Type*} [MeasurableSpace X] [NormedAddCommGroup C]
    [NormedSpace ℝ C] {μ : Measure X}
    (A : Fin 4 → Lp C 2 μ →L[ℝ] Lp C 2 μ) (B : Lp C 2 μ →L[ℝ] Lp C 2 μ)
    (a : Fin 4 → X → C →L[ℝ] C) (b : X → C →L[ℝ] C)
    (hA : ∀ j (v : Lp C 2 μ), (fun x => A j v x) =ᵐ[μ] fun x => a j x (v x))
    (hB : ∀ v : Lp C 2 μ, (fun x => B v x) =ᵐ[μ] fun x => b x (v x))
    (f : Fin 4 → Lp C 2 μ) (f₀ : Lp C 2 μ) :
    (fun x => ((∑ j : Fin 4, A j (f j)) + B f₀) x) =ᵐ[μ]
      fun x => (∑ j : Fin 4, a j x (f j x)) + b x (f₀ x) := by
  have hAll : ∀ᵐ x ∂μ, ∀ j, A j (f j) x = a j x (f j x) :=
    eventually_all.2 (fun j => hA j (f j))
  filter_upwards [Lp.coeFn_add (∑ j, A j (f j)) (B f₀),
    lp_sum_ae Finset.univ (fun j => A j (f j)), hAll, hB f₀] with x hAdd hSum hAt hBt
  rw [hAdd, Pi.add_apply, hSum, hBt]
  simp only [hAt]

private theorem ae_at_body_read {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    {μ : Measure X} {ν : Measure T} {mass : ℝ≥0∞} {O box : Set X} {readBox : T → X}
    (hO : MeasurableSet O) (hOBox : O ⊆ box)
    (hRead : MeasurePreserving readBox ν (mass • μ.restrict box))
    {p : X → Prop} (hp : ∀ᵐ x ∂(μ.restrict O), p x) :
    ∀ᵐ z ∂ν, readBox z ∈ O → p (readBox z) := by
  have hOnBody : ∀ᵐ x ∂(mass • μ.restrict box), x ∈ O → p x := by
    apply (ae_restrict_iff' hO).mp
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hOBox]
    exact Measure.ae_smul_measure hp mass
  exact hRead.quasiMeasurePreserving.ae hOnBody

private theorem periodized_primal_row {X T C : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure X} {ν : Measure T} {mass : ℝ≥0∞} {O box : Set X} {readBox : T → X}
    (hO : MeasurableSet O) (hOBox : O ⊆ box)
    (hRead : MeasurePreserving readBox ν (mass • μ.restrict box))
    (periodize : Lp C 2 (μ.restrict O) →L[ℝ] Lp C 2 ν)
    (hPeriodize : ∀ v : Lp C 2 (μ.restrict O), (fun z => periodize v z) =ᵐ[ν]
      fun z => O.indicator (fun x => v x) (readBox z))
    (aper a : Fin 4 → X → C →L[ℝ] C) (bper b : X → C →L[ℝ] C)
    (hMatch : ∀ x ∈ O, (∀ j, aper j x = a j x) ∧ bper x = b x)
    (f : Fin 4 → Lp C 2 (μ.restrict O)) (f₀ y : Lp C 2 (μ.restrict O))
    (g : Lp C 2 ν)
    (hLocal : (fun x => y x) =ᵐ[μ.restrict O]
      fun x => (∑ j : Fin 4, a j x (f j x)) + b x (f₀ x))
    (hPeriodic : (fun z => g z) =ᵐ[ν] fun z =>
      (∑ j : Fin 4, aper j (readBox z) (periodize (f j) z)) +
        bper (readBox z) (periodize f₀ z)) :
    g = periodize y := by
  have hInputs : ∀ᵐ z ∂ν, ∀ j, periodize (f j) z =
      O.indicator (fun x => f j x) (readBox z) :=
    eventually_all.2 (fun j => hPeriodize (f j))
  apply Lp.ext
  filter_upwards [hPeriodic, hPeriodize y, hPeriodize f₀, hInputs,
    ae_at_body_read hO hOBox hRead hLocal] with z h gY g₀ hInputs hLocal
  by_cases hz : readBox z ∈ O
  · simp only [Set.indicator_of_mem hz] at gY g₀ hInputs
    rw [h, gY, g₀, hLocal hz, (hMatch _ hz).2]
    simp only [hInputs, (hMatch _ hz).1]
  · simp only [Set.indicator_of_notMem hz] at gY g₀ hInputs
    simp only [h, gY, g₀, hInputs, map_zero, Finset.sum_const_zero, add_zero]

private theorem periodized_support {X T C : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure X} {ν : Measure T} {mass : ℝ≥0∞} {O box K : Set X} {readBox : T → X}
    (hO : MeasurableSet O) (hOBox : O ⊆ box)
    (hRead : MeasurePreserving readBox ν (mass • μ.restrict box))
    {v : Lp C 2 (μ.restrict O)} {g : Lp C 2 ν}
    (hPeriodize : (fun z => g z) =ᵐ[ν] fun z => O.indicator (fun x => v x) (readBox z))
    (hSupport : ∀ᵐ x ∂(μ.restrict O), x ∉ K → v x = 0) :
    ∀ᵐ z ∂ν, readBox z ∉ K → g z = 0 := by
  filter_upwards [hPeriodize, ae_at_body_read hO hOBox hRead hSupport] with z hz hLocal
  intro hK
  by_cases hO' : readBox z ∈ O
  · rw [hz, Set.indicator_of_mem hO']
    exact hLocal hO' hK
  · rw [hz, Set.indicator_of_notMem hO']


/-- The exact supported weak primal graph of the density-conjugated body, using its periodic high-order maps. -/
theorem the_same_density_conjugated_primal_body_has_its_actual_periodic_high_graph :
let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let a0 := a (1 : G4)
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let W2 := PiLp 2 (fun _ : Option (Fin 4 × Option (Fin 4)) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    let jet2 := fun (u : W2) =>
      (∀ (r : I) (i : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, none))) r k = mult i k * fc (WithLp.ofLp u none) r k) ∧
      (∀ (r : I) (i j : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, some j))) r k =
          mult j k * fc (WithLp.ofLp u (some (i, none))) r k)
    ∀ (κ : Fin 3 → Fin 3 → Fin 3 → ℝ),
    ∃ δ > 0, ∀ (U O : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ ρ : E → ℝ),
    IsOpen U → IsOpen O → IsCompact (closure O) → closure O ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U → ContDiffOn ℝ ∞ ρ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x ∧ 0 < ρ x) →
    let ψ := fun x : E => Real.sqrt (ρ x)
    let weight := fun x : E => φ x / ψ x
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ weight x (d j) / weight x) • ContinuousLinearMap.id ℝ C)
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ closure O ⊆ interior {x : E | θ x = 1} ∧
    ∃ (Aper : Fin 4 → E → M) (Bper : E → M),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        let t : E := WithLp.toLp 2 (fun i => w * (n i : ℝ))
        (∀ j, Aper j (x + t) = Aper j x) ∧ Bper (x + t) = Bper x) ∧
      (∀ x ∈ closedBox, (∀ j, Aper j x = a0 j + θ x • (Aphys j x - a0 j)) ∧
        Bper x = θ x • lower x) ∧
      (∀ j x, ‖Aper j x - a0 j‖ ≤ (1 / 16 : ℝ)) ∧
      MeasurePreserving readBox ν (ENNReal.ofReal ((w ^ 4)⁻¹) • (volume : Measure E).restrict haarBox) ∧
      (∀ x ∈ haarBox, readBox (toT x) = x) ∧
    ∃ (S1 : Submodule ℝ W1) (S2 : Submodule ℝ W2),
      IsClosed (S1 : Set W1) ∧ IsClosed (S2 : Set W2) ∧
      (∀ u : W1, u ∈ S1 ↔ jet1 u) ∧ (∀ u : W2, u ∈ S2 ↔ jet2 u) ∧
    ∃ (J : S1 →L[ℝ] H) (I21 : S2 →L[ℝ] S1) (P Pstar : S1 →L[ℝ] H),
      Function.Injective J ∧
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) ∧
      (∀ z : S2, J (I21 z) = WithLp.ofLp (z : W2) none ∧ ∀ j : Fin 4,
        WithLp.ofLp (I21 z : W1) (some j) = WithLp.ofLp (z : W2) (some (j, none))) ∧
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) ∧
      (∀ v : S1, (fun z => Pstar v z) =ᵐ[ν] fun z =>
        -(∑ j : Fin 4, (Aper j (readBox z)).adjoint (WithLp.ofLp (v : W1) (some j) z)) +
          ((Bper (readBox z)).adjoint -
            ∑ j : Fin 4, (fderiv ℝ (Aper j) (readBox z) (d j)).adjoint) (J v z)) ∧
      (∀ u v : S1, inner ℝ (P u) (J v) = inner ℝ (J u) (Pstar v)) ∧
      (∀ f : E → C, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ interior {x : E | θ x = 1} ∩ U →
        ∃ u : S1, (fun z => J u z) =ᵐ[ν] f ∘ readBox ∧
        (∀ j : Fin 4, (fun z => WithLp.ofLp (u : W1) (some j) z) =ᵐ[ν]
          fun z => fderiv ℝ f (readBox z) (d j)) ∧
        (fun z => P u z) =ᵐ[ν] fun z =>
          (∑ j : Fin 4, Aphys j (readBox z) (fderiv ℝ f (readBox z) (d j))) +
            lower (readBox z) (f (readBox z))) ∧
      (∃ c > 0, ∀ u : S1, ‖u‖ ≤ c * (‖P u‖ + ‖J u‖) ∧
        ‖u‖ ≤ c * (‖Pstar u‖ + ‖J u‖)) ∧
      (∀ u f : H,
        ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ P x = f) ∧
        ((∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ Pstar x = f)) ∧
      let Words := fun r : ℕ => Σ k : Fin (r + 1), Fin k.val → Fin 4
      let G := fun (r : ℕ) => PiLp 2 (fun _ : Words r => H)
      let zword := fun r : ℕ => (⟨⟨0, Nat.succ_pos r⟩, fun i : Fin 0 => Fin.elim0 i⟩ : Words r)
      let mword := fun (r : ℕ) (a : Words r) (k : Fin 4 → ℤ) =>
        ∏ i : Fin a.1.val, mult (a.2 i) k
      let jeth := fun (r : ℕ) (z : G r) =>
        ∀ (a : Words r) (i : I) (k : Fin 4 → ℤ),
          fc (WithLp.ofLp z a) i k = mword r a k * fc (WithLp.ofLp z (zword r)) i k
      ∃ (S : ∀ r : ℕ, Submodule ℝ (G r)),
        (∀ r, IsClosed (S r : Set (G r))) ∧
        (∀ r z, z ∈ S r ↔ jeth r z) ∧
        ∃ (Jr : ∀ r : ℕ, S r →L[ℝ] H),
          (∀ r, Function.Injective (Jr r)) ∧
          (∀ r (z : S r), Jr r z = WithLp.ofLp (z : G r) (zword r)) ∧
          (∀ r, ∃ Idown : S (r + 1) →L[ℝ] S r,
            Function.Injective Idown ∧ (Jr r).comp Idown = Jr (r + 1) ∧
            ∀ (z : S (r + 1)) (a : Words r),
              WithLp.ofLp (Idown z : G r) a =
                WithLp.ofLp (z : G (r + 1)) ⟨Fin.castLE (Nat.le_succ (r + 1)) a.1, a.2⟩) ∧

          let flat := (volume : Measure E).restrict O
          let F := Lp C 2 flat
          let deltaLocal := fun (j : Fin 4) (v : E → C) x => fderiv ℝ v x (d j)
          let Weak := fun (r : ℕ) (jets : List (Fin 4) → F) =>
            ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
              ∀ v : E → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ x : E, inner ℝ (jets (i::word) x) (v x) ∂flat) =
                  -(∫ x : E, inner ℝ (jets word x) (deltaLocal i v x) ∂flat);
          let slot := fun (r : ℕ) (j : Fin 4) =>
            (⟨⟨1, by omega⟩, fun _ => j⟩ : Words (r + 1))
          ∃ (periodize : F →L[ℝ] H) (restrictBody : H →L[ℝ] F),
            (∀ u : F, (fun z : T => periodize u z) =ᵐ[ν]
              fun z => O.indicator (fun x : E => u x) (readBox z)) ∧
            (∀ u : H, (fun x : E => restrictBody u x) =ᵐ[flat] fun x => u (toT x)) ∧
            restrictBody.comp periodize = ContinuousLinearMap.id ℝ F ∧
            (∀ u : F, ‖periodize u‖^2 = ((w^4)⁻¹) * ‖u‖^2) ∧
            ∀ (K : Set E), IsCompact K → K ⊆ O →
              ∃ (χ : E → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
                K ⊆ interior {x : E | χ x = 1} ∧
              ∃ (Cut : ∀ r : ℕ, S r →L[ℝ] S r)
                (Ph Psh : ∀ r : ℕ, S (r + 1) →L[ℝ] S r),
                (∀ r (u : S r), (fun z : T => Jr r (Cut r u) z) =ᵐ[ν]
                  fun z => χ (readBox z) • Jr r u z) ∧
                (∀ r (u : S r) (a : Words r), ∀ᵐ z : T ∂ν, readBox z ∉ tsupport χ →
                  WithLp.ofLp (Cut r u : G r) a z = 0) ∧
                (∀ r (u : S (r + 1)),
                  ∃ u1 : S1, J u1 = Jr (r + 1) u ∧
                    (∀ j : Fin 4, WithLp.ofLp (u1 : W1) (some j) = WithLp.ofLp (u : G (r + 1)) (slot r j)) ∧
                    Jr r (Ph r u) = P u1 ∧ Jr r (Psh r u) = Pstar u1) ∧
                ∀ (A : Fin 4 → F →L[ℝ] F) (B : F →L[ℝ] F),
                  (∀ j (u : F), (fun x : E => A j u x) =ᵐ[flat] fun x => Aphys j x (u x)) →
                  (∀ u : F, (fun x : E => B u x) =ᵐ[flat] fun x => lower x (u x)) →
                  let Q := fun (jets : List (Fin 4) → F) =>
                    (∑ j : Fin 4, A j (jets [j])) + B (jets []);
                  ∀ r : ℕ,
                    (∀ (jets : List (Fin 4) → F), Weak (r+1) jets →
                      (∀ word, word.length ≤ r+1 → ∀ᵐ x : E ∂flat, x ∉ K → jets word x = 0) →
                      ∃ u : S (r+1),
                        (∀ a : Words (r+1),
                          WithLp.ofLp (u : G (r+1)) a = periodize (jets (List.ofFn a.2))) ∧
                        ‖u‖^2 = ((w^4)⁻¹) * ∑ a : Words (r+1), ‖jets (List.ofFn a.2)‖^2 ∧
                        Jr r (Ph r u) = periodize (Q jets) ∧
                        ∃ out : List (Fin 4) → F,
                          Weak r out ∧ out [] = Q jets ∧
                          (∀ a : Words r, periodize (out (List.ofFn a.2)) =
                            WithLp.ofLp (Ph r u : G r) a) ∧
                          (∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → out word x = 0)) ∧
                    (∀ u : S (r+1),
                      (∀ a : Words (r+1), ∀ᵐ z : T ∂ν, readBox z ∉ K →
                        WithLp.ofLp (u : G (r+1)) a z = 0) →
                      ∃ jets : List (Fin 4) → F,
                        Weak (r+1) jets ∧
                        (∀ a : Words (r+1), jets (List.ofFn a.2) =
                          restrictBody (WithLp.ofLp (u : G (r+1)) a)) ∧
                        (∀ word, word.length ≤ r+1 → ∀ᵐ x : E ∂flat, x ∉ K → jets word x = 0) ∧
                        restrictBody (Jr r (Ph r u)) = Q jets)

:= by
  classical
  intro E I C M G4 d w box closedBox haarBox Hodge b raw a a0 T ν readBox toT H W1 W2
    fc mult jet1 jet2 κ
  obtain ⟨δ, hδ, hGeometry⟩ :=
    OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators.the_same_actual_periodic_body_cutoff_has_all_order_primal_and_dual_compact_defects κ
  refine ⟨δ, hδ, ?_⟩
  intro U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox hg hΓ hAref hφ hρ hData
    ψ weight Aphys cov lower
  have hψ : ContDiffOn ℝ ∞ ψ U := hρ.sqrt (fun x hx => (hData x hx).2.2.2.ne')
  have hψPos (x : E) (hx : x ∈ U) : 0 < ψ x := Real.sqrt_pos.2 (hData x hx).2.2.2
  have hWeight : ContDiffOn ℝ ∞ weight U := hφ.div hψ (fun x hx => (hψPos x hx).ne')
  have hWeightData (x : E) (hx : x ∈ U) :
      (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < weight x :=
    ⟨(hData x hx).1, (hData x hx).2.1, div_pos (hData x hx).2.2.1 (hψPos x hx)⟩
  obtain ⟨θ, hθ, hθCompact, hθSupport, hθBounds, hθOne, Aper, Bper,
      hAper, hBper, hPeriodic, hCoeff, hSmall, hRead, hReadInverse,
      S1, S2, hS1Closed, hS2Closed, hS1, hS2, J, I21, P, Pstar,
      hJInj, hJ, hI21, hP, hPstar, hPair, hCore, hEstimate, hGraph,
      S, hSClosed, hS, Jr, hJrInj, hJr, hDown, hCutoffs⟩ :=
    hGeometry U (closure O) g Γ Aref weight hU hCompact hClosure hUbox
      hg hΓ hAref hWeight hWeightData
  refine ⟨θ, hθ, hθCompact, hθSupport, hθBounds, hθOne, Aper, Bper,
    hAper, hBper, hPeriodic, hCoeff, hSmall, hRead, hReadInverse, ?_⟩
  refine ⟨S1, S2, hS1Closed, hS2Closed, hS1, hS2, J, I21, P, Pstar,
    hJInj, hJ, hI21, hP, hPstar, hPair, hCore, hEstimate, hGraph, ?_⟩
  intro Words G zword mword jeth
  refine ⟨S, hSClosed, hS, Jr, hJrInj, hJr, hDown, ?_⟩
  intro flat F deltaLocal Weak slot
  have hOU : O ⊆ U := subset_closure.trans hClosure
  have hOBox : O ⊆ box := hOU.trans hUbox
  have hOHaar : O ⊆ haarBox := fun x hx j => Ioo_subset_Ioc_self (hOBox hx j)
  have hMatch (x : E) (hx : x ∈ O) :
      (∀ j, Aper j x = Aphys j x) ∧ Bper x = lower x := by
    have hθx : x ∈ {y : E | θ y = 1} := interior_subset (hθOne (subset_closure hx))
    change θ x = 1 at hθx
    have hClosed : x ∈ closedBox := fun j => Ioo_subset_Icc_self (hOBox hx j)
    obtain ⟨hFirst, hZeroth⟩ := hCoeff x hClosed
    constructor
    · intro j
      rw [hFirst j, hθx, one_smul, add_comm (a0 j), sub_add_cancel]
    · rw [hZeroth, hθx, one_smul]
  obtain ⟨periodize, restrictBody, hPeriodize, hRestrict, hLeft, hNorm, _, hTransport⟩ :=
    OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph.the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent
      hRead hReadInverse S hS O hO hOBox
  refine ⟨periodize, restrictBody, hPeriodize, hRestrict, hLeft, hNorm, ?_⟩
  have hLeftApply (v : F) : restrictBody (periodize v) = v := DFunLike.congr_fun hLeft v
  have hEmptyWord (r : ℕ) : List.ofFn (zword r).2 = [] := List.ofFn_zero
  have hFirstWord (r : ℕ) (j : Fin 4) : List.ofFn (slot r j).2 = [j] := by
    change List.ofFn (fun _ : Fin 1 => j) = [j]
    rw [List.ofFn_succ, List.ofFn_zero]
  intro K hK hKO
  obtain ⟨χ, hχ, hχCompact, hχSupport, hχOne⟩ := compact_plateau hO hK hKO
  have hχRegion : tsupport χ ⊆ interior {x : E | θ x = 1} ∩ U := fun x hx =>
    ⟨hθOne (subset_closure (hχSupport hx)), hOU (hχSupport hx)⟩
  obtain ⟨Cut, Ph, Psh, hCutValue, hCutSupport, _, hHighRows, _, _⟩ :=
    hCutoffs χ hχ hχCompact hχRegion
  refine ⟨χ, hχ, hχCompact, hχSupport, hχOne, Cut, Ph, Psh,
    hCutValue, hCutSupport, hHighRows, ?_⟩
  have hχK (x : E) (hx : x ∈ K) : χ x = 1 :=
    show x ∈ {y : E | χ y = 1} from interior_subset (hχOne hx)
  intro A B hA hB Q
  have hQRow (jets : List (Fin 4) → F) : (fun x : E => Q jets x) =ᵐ[flat]
      fun x => (∑ j : Fin 4, Aphys j x (jets [j] x)) + lower x (jets [] x) :=
    local_row_ae A B Aphys lower hA hB (fun j => jets [j]) (jets [])
  have hOutput {r : ℕ} (u : S (r + 1)) (jets : List (Fin 4) → F)
      (hSlots : ∀ a : Words (r + 1),
        WithLp.ofLp (u : G (r + 1)) a = periodize (jets (List.ofFn a.2))) :
      Jr r (Ph r u) = periodize (Q jets) := by
    obtain ⟨u1, hu1₀, hu1j, hPh, _⟩ := hHighRows r u
    have hZero : J u1 = periodize (jets []) := by
      rw [hu1₀, hJr]
      simpa only [hEmptyWord] using hSlots (zword (r + 1))
    have hFirst (j : Fin 4) : WithLp.ofLp (u1 : W1) (some j) = periodize (jets [j]) := by
      rw [hu1j]
      simpa only [hFirstWord] using hSlots (slot r j)
    apply periodized_primal_row hO.measurableSet hOHaar hRead periodize hPeriodize
      Aper Aphys Bper lower hMatch (fun j => jets [j]) (jets []) (Q jets)
        (Jr r (Ph r u)) (hQRow jets)
    rw [hPh]
    simpa only [hZero, hFirst] using hP u1
  intro r
  constructor
  · intro jets hWeak hSupport
    obtain ⟨u, hSlots, hEnergy⟩ := (hTransport (r + 1) K hK hKO).1 jets hWeak hSupport
    have hValue := hOutput u jets hSlots
    refine ⟨u, hSlots, hEnergy, hValue, ?_⟩
    have hFirstSupport : ∀ᵐ x ∂flat, ∀ j : Fin 4, x ∉ K → jets [j] x = 0 :=
      eventually_all.2 (fun j => hSupport [j] (by simp only [List.length_singleton]; omega))
    have hQSupport : ∀ᵐ x ∂flat, x ∉ K → Q jets x = 0 := by
      filter_upwards [hQRow jets, hFirstSupport, hSupport [] (by simp)] with x hx hFirst hZero
      intro hxK
      have hh (j : Fin 4) : jets [j] x = 0 := hFirst j hxK
      simp only [hx, hh, hZero hxK, map_zero, Finset.sum_const_zero, add_zero]
    have hValueSupport : ∀ᵐ z ∂ν, readBox z ∉ K → Jr r (Ph r u) z = 0 := by
      rw [hValue]
      exact periodized_support hO.measurableSet hOHaar hRead (hPeriodize (Q jets)) hQSupport
    have hFixed : Cut r (Ph r u) = Ph r u := by
      apply hJrInj r
      apply Lp.ext
      filter_upwards [hCutValue r (Ph r u), hValueSupport] with z hz hSupp
      by_cases hx : readBox z ∈ K
      · rw [hz, hχK _ hx, one_smul]
      · rw [hz, hSupp hx, smul_zero]
    have hOutSupport (a : Words r) : ∀ᵐ z ∂ν, readBox z ∉ tsupport χ →
        WithLp.ofLp (Ph r u : G r) a z = 0 := by
      simpa only [hFixed] using hCutSupport r (Ph r u) a
    obtain ⟨out, hOutWeak, hOutRestrict, hOutSupportLocal, hOutSlots⟩ :=
      (hTransport r (tsupport χ) hχCompact hχSupport).2 (Ph r u) hOutSupport
    refine ⟨out, hOutWeak, ?_, hOutSlots, hOutSupportLocal⟩
    calc
      out [] = restrictBody (WithLp.ofLp (Ph r u : G r) (zword r)) := by
        simpa only [hEmptyWord] using hOutRestrict (zword r)
      _ = restrictBody (periodize (Q jets)) :=
        congrArg restrictBody ((hJr r (Ph r u)).symm.trans hValue)
      _ = Q jets := hLeftApply _
  · intro u hSupport
    obtain ⟨jets, hWeak, hSlots, hLocalSupport, hPeriodizedSlots⟩ :=
      (hTransport (r + 1) K hK hKO).2 u hSupport
    refine ⟨jets, hWeak, hSlots, hLocalSupport, ?_⟩
    rw [hOutput u jets (fun a => (hPeriodizedSlots a).symm), hLeftApply]


end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
