import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryDensityWeightIdentity
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs

noncomputable section
open Set Function MeasureTheory Filter
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryDensityWeightIdentity
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise
open private bounded_mul_on_window from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint
open private local_row_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev I := Fin 3 × Fin 4
abbrev C := EuclideanSpace ℝ I
abbrev End := C →L[ℝ] C
abbrev G4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev Words (r : ℕ) := Σ k : Fin (r+1), Fin k.val → Fin 4
abbrev Slots (O : Set V) := List (Fin 4) → Lp C 2 ((volume : Measure V).restrict O)

/-- The exact four principal matrices of the original physical scalar and
self-dual rows, including the original sign in the scalar column. -/
def principalMatrix (g : G4) (j : Fin 4) : End :=
  let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
  let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
  let raw := fun (r j i : Fin 4) =>
    Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
      ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
        ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
         (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
  Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
    if r.1 = s.1 then
      Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw r.2 j s.2 else 0)

def referenceCovariantMatrix (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (Aref : Fin 3 → Fin 4 → ℝ)
    (j : Fin 4) : End :=
  Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
    (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref c j else 0) -
      (if r.1 = s.1 then Γ j r.2 s.2 else 0))

def referenceLower (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (g : V → G4) (Γ : V → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Aref : V → Fin 3 → Fin 4 → ℝ) (φ : V → ℝ) (x : V) : End :=
  ∑ j : Fin 4, (principalMatrix (g x) j).comp
    (referenceCovariantMatrix κ (Γ x) (Aref x) j +
      (fderiv ℝ φ x (EuclideanSpace.single j 1) / φ x) •
        ContinuousLinearMap.id ℝ C)

/-- The original smooth-reference physical row raises the weak order on the
same nested cutoffs.  The density is retained literally in the parent call;
only its universal analytic weight argument is multiplied by sqrt(density),
whose quotient and derivative are proved equal to the given physical weight.
This theorem supplies physical regularity, not native core admission. -/
theorem same_original_smooth_reference_physical_rows_raise_the_current_weak_order
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∃ δ > 0, ∀ (U O : Set V) (g : V → G4)
      (Γ : V → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : V → Fin 3 → Fin 4 → ℝ) (φ ρ : V → ℝ),
      IsOpen U → IsOpen O → IsCompact (closure O) → closure O ⊆ U →
      U ⊆ {x : V | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi} →
      ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
      ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U → ContDiffOn ℝ ∞ ρ U →
      (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x ∧ 0 < ρ x) →
      ∀ (K K₀ : Set V), IsCompact K → K ⊆ O → IsCompact K₀ → K₀ ⊆ interior K →
      ∀ r : ℕ, ∃ Cr > (0 : ℝ),
        ∀ (u rhs : Slots O), OrderedWeakJets O 1 u → OrderedWeakJets O r rhs →
        ((fun x => (∑ j : Fin 4, principalMatrix (g x) j (u [j] x)) +
          referenceLower κ g Γ Aref φ x (u [] x)) =ᵐ[(volume : Measure V).restrict O]
            fun x => rhs [] x) →
        ∃ out : Slots O, OrderedWeakJets O (r+1) out ∧
          ((fun x => out [] x) =ᵐ[((volume : Measure V).restrict O).restrict K₀]
            fun x => u [] x) ∧
          (∀ word, word.length ≤ r+1 →
            ‖out word‖ ≤ Cr * ((∑ a : Words 1, ‖u (List.ofFn a.2)‖) +
              ∑ a : Words r, ‖rhs (List.ofFn a.2)‖)) := by
  classical
  obtain ⟨δ,hδ,hParent⟩ :=
    OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs.the_same_density_conjugated_primal_body_solution_bootstraps_between_nested_cutoffs κ
  refine ⟨δ,hδ,?_⟩
  intro U O g Γ Aref φ ρ hU hO hCO hOU hUbox hg hΓ hAref hφ hρ hData
  let auxiliary := fun x => φ x * Real.sqrt (ρ x)
  have hρpos : ∀ x ∈ U, 0 < ρ x := fun x hx => (hData x hx).2.2.2
  have hφpos : ∀ x ∈ U, 0 < φ x := fun x hx => (hData x hx).2.2.1
  obtain ⟨hAux,hAuxPos⟩ :=
    same_original_smooth_positive_data_supply_the_density_auxiliary_argument
      U φ ρ hφ hρ hφpos hρpos
  have hAuxData (x : V) (hx : x ∈ U) :
      (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < auxiliary x ∧ 0 < ρ x :=
    ⟨(hData x hx).1,(hData x hx).2.1,hAuxPos x hx,hρpos x hx⟩
  obtain ⟨θ,hθ,hθc,hθs,hθ01,hθ1,Aper,Bper,hAper,hBper,hPeriodic,hCoeff,hSmall,hRead,hReader,
    S1,S2,hS1c,hS2c,hS1,hS2,J,I21,P,Pstar,hJin,hJ,hI21,hP,hPstar,hPair,hCore,hEstimate,hGraph,
    S,hSc,hS,Jr,hJrin,hJr,hDown,periodize,back,hPeriodize,hBack,hLeft,hNorm,hCompactBody⟩ :=
    hParent U O g Γ Aref auxiliary ρ hU hO hCO hOU hUbox hg hΓ hAref hAux hρ hAuxData
  let flat := (volume : Measure V).restrict O
  let Aphys := fun (j : Fin 4) x => principalMatrix (g x) j
  let lower := referenceLower κ g Γ Aref φ
  let weight := fun x => auxiliary x / Real.sqrt (ρ x)
  have hSameWeight (x : V) (hx : x ∈ U) :
      weight x = φ x ∧ fderiv ℝ weight x = fderiv ℝ φ x :=
    same_original_weight_is_recovered_with_the_same_positive_density U hU φ ρ hρpos x hx
  have hMatch (x : V) (hx : x ∈ O) :
      (∀ j, Aper j x = Aphys j x) ∧ Bper x = lower x := by
    have hxU := hOU (subset_closure hx)
    have hOne : θ x = 1 := show x ∈ {z : V | θ z = 1} from
      interior_subset (hθ1 (subset_closure hx))
    obtain ⟨hA,hB⟩ := hCoeff x (fun j => Ioo_subset_Icc_self (hUbox hxU j))
    constructor
    · intro j
      rw [hA j,hOne,one_smul]
      change principalMatrix (1 : G4) j +
        (principalMatrix (g x) j - principalMatrix (1 : G4) j) = principalMatrix (g x) j
      abel
    · rw [hB,hOne,one_smul]
      change referenceLower κ g Γ Aref weight x = referenceLower κ g Γ Aref φ x
      simp only [referenceLower,(hSameWeight x hxU).1,(hSameWeight x hxU).2]
  choose A hAPer using fun j : Fin 4 =>
    bounded_mul_on_window (volume : Measure V) hO hCO (subset_univ (closure O))
      (hAper j).continuous.continuousOn
  obtain ⟨B,hBPer⟩ := bounded_mul_on_window (volume : Measure V) hO hCO
    (subset_univ (closure O)) hBper.continuous.continuousOn
  have hA (j : Fin 4) (u : Lp C 2 flat) :
      (fun x => A j u x) =ᵐ[flat] fun x => Aphys j x (u x) := by
    filter_upwards [hAPer j u,self_mem_ae_restrict (μ := (volume : Measure V)) hO.measurableSet]
      with x hx hxO
    exact hx.trans (congrArg (fun M : End => M (u x)) ((hMatch x hxO).1 j))
  have hB (u : Lp C 2 flat) :
      (fun x => B u x) =ᵐ[flat] fun x => lower x (u x) := by
    filter_upwards [hBPer u,self_mem_ae_restrict (μ := (volume : Measure V)) hO.measurableSet]
      with x hx hxO
    exact hx.trans (congrArg (fun M : End => M (u x)) (hMatch x hxO).2)
  intro K K₀ hK hKO hK₀ hK₀K r
  obtain ⟨χ,hχ,hχc,hχs,hχ1,Cut,Ph,Psh,hCut,hCutSupp,hHigh,hOps⟩ :=
    hCompactBody K hK hKO
  have hBParent (u : Lp C 2 flat) :
      (fun x => B u x) =ᵐ[flat] fun x => referenceLower κ g Γ Aref weight x (u x) := by
    filter_upwards [hB u,self_mem_ae_restrict (μ := (volume : Measure V)) hO.measurableSet]
      with x hx hxO
    have he : referenceLower κ g Γ Aref weight x = lower x := by
      change referenceLower κ g Γ Aref weight x = referenceLower κ g Γ Aref φ x
      simp only [referenceLower,(hSameWeight x (hOU (subset_closure hxO))).1,
        (hSameWeight x (hOU (subset_closure hxO))).2]
    rw [he]
    exact hx
  obtain ⟨hOpsAB,hNested⟩ := hOps A B hA hBParent
  obtain ⟨Cr,hCr,β,cut,comm,hβ,hβc,hβs,hβK₀,hβCut,hβComm,hRise⟩ :=
    hNested K₀ hK₀ hK₀K r
  refine ⟨Cr,hCr,?_⟩
  intro u rhs hu hr hActualRow
  have hQ : (∑ j : Fin 4, A j (u [j])) + B (u []) = rhs [] := by
    apply Lp.ext
    exact (local_row_ae A B Aphys lower hA hB (fun j => u [j]) (u [])).trans hActualRow
  obtain ⟨v,out,fjet,hOut,hFjet,hOutZero,hFjetZero,hOutRow,hOn,hOutSupport,hFSupport,
    hVSlots,hPhSlots,hBound⟩ := hRise u rhs hu hr hQ
  exact ⟨out,hOut,hOn,hBound⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
