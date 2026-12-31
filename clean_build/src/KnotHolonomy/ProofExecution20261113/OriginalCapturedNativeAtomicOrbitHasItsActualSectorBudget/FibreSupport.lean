import KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
import KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Classical
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget.FibreSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass (NativeAction)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
open private spatialRotationIso finiteDeckCircle from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

/-- Comparison means a common positive bound on all four original affine
score components on one fixed subsequence. -/
def CofinalNativeComparison (a b : ℕ → E4) (r s : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ActualNativeComparability C (a n) (b n) (r n) (s n)

theorem cofinal_native_comparison_symm {a b : ℕ → E4} {r s : ℕ → ℝ}
    (h : CofinalNativeComparison a b r s) : CofinalNativeComparison b a s r := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n h
  exact ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem cofinal_native_comparison_trans
    {a b c : ℕ → E4} {r s t : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n) (ht : ∀ n, 0 < t n)
    (h₁ : CofinalNativeComparison a b r s) (h₂ : CofinalNativeComparison b c s t) :
    CofinalNativeComparison a c r t := by
  obtain ⟨A,hA,h₁⟩ := h₁
  obtain ⟨B,hB,h₂⟩ := h₂
  have hAp : 0 ≤ A := by linarith
  have hBp : 0 ≤ B := by linarith
  have hC : 1 ≤ A*B+A+B := by nlinarith [mul_nonneg hAp hBp]
  refine ⟨A*B+A+B,hC,?_⟩
  filter_upwards [h₁,h₂] with n h₁ h₂
  rcases h₁ with ⟨hrs,hsr,hab,hba⟩
  rcases h₂ with ⟨hst,hts,hbc,hcb⟩
  have rr := (div_le_iff₀ (hs n)).mp hrs
  have sr := (div_le_iff₀ (hr n)).mp hsr
  have st := (div_le_iff₀ (ht n)).mp hst
  have ts := (div_le_iff₀ (hs n)).mp hts
  have ab := (div_le_iff₀ (hr n)).mp hab
  have ba := (div_le_iff₀ (hs n)).mp hba
  have bc := (div_le_iff₀ (hs n)).mp hbc
  have cb := (div_le_iff₀ (ht n)).mp hcb
  refine ⟨(div_le_iff₀ (ht n)).mpr ?_, (div_le_iff₀ (hr n)).mpr ?_,
    (div_le_iff₀ (hr n)).mpr ?_, (div_le_iff₀ (ht n)).mpr ?_⟩
  · have h := mul_le_mul_of_nonneg_left st hAp
    nlinarith [mul_nonneg hAp (ht n).le,mul_nonneg hBp (ht n).le]
  · have h := mul_le_mul_of_nonneg_left sr hBp
    nlinarith [mul_nonneg hAp (hr n).le,mul_nonneg hBp (hr n).le]
  · have h := mul_le_mul_of_nonneg_left sr hBp
    have tri := dist_triangle (a n) (b n) (c n)
    nlinarith [mul_nonneg hBp (hr n).le]
  · have h := mul_le_mul_of_nonneg_left st hAp
    have tri := dist_triangle (c n) (b n) (a n)
    nlinarith [mul_nonneg hAp (ht n).le]

theorem native_separated_sheets_cannot_be_cofinally_compared
    {a b : ℕ → E4} {r s : ℕ → ℝ}
    (hSep : Tendsto (fun n => r n / s n + s n / r n + dist (a n) (b n) / r n) atTop atTop)
    (h : CofinalNativeComparison a b r s) : False := by
  obtain ⟨C,_,h⟩ := h
  have he : ∀ᶠ _ in (atTop : Filter ℕ), False := by
    filter_upwards [h,hSep.eventually (eventually_gt_atTop (3*C))] with n hn ht
    exact (not_lt_of_ge (by linarith [hn.1,hn.2.1,hn.2.2.1] :
      r n / s n + s n / r n + dist (a n) (b n) / r n ≤ 3*C)) ht
  exact (he.exists).elim (fun _ h => h)

/-- A positive limiting affine scale gives actual two-sided bounded comparison:
all distances and both ratios use the same two native sheets. -/
theorem the_actual_positive_affine_limit_gives_a_cofinal_two_way_comparison
    {a b : ℕ → E4} {r s : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n)
    (z₀ : E4) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (hz : Tendsto (fun n => (r n)⁻¹ • (b n-a n)) atTop (𝓝 z₀))
    (hR : Tendsto (fun n => s n/r n) atTop (𝓝 R₀)) :
    CofinalNativeComparison a b r s := by
  have hBack : Tendsto (fun n => r n/s n) atTop (𝓝 R₀⁻¹) := by
    simpa only [inv_div] using hR.inv₀ hR₀.ne'
  have hNorm := (continuous_norm.tendsto z₀).comp hz
  have dist_r (n : ℕ) : ‖(r n)⁻¹ • (b n-a n)‖ = dist (a n) (b n)/r n := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr n)),dist_comm (a n),dist_eq_norm]
    rw [div_eq_mul_inv, mul_comm]
  have hD₁ : Tendsto (fun n => dist (a n) (b n)/r n) atTop (𝓝 ‖z₀‖) :=
    hNorm.congr dist_r
  have hD₂ : Tendsto (fun n => dist (b n) (a n)/s n) atTop (𝓝 (‖z₀‖/R₀)) := by
    refine (hD₁.div hR hR₀.ne').congr ?_
    intro n
    change (dist (a n) (b n)/r n)/(s n/r n) = dist (b n) (a n)/s n
    rw [dist_comm (b n) (a n)]
    field_simp [(hr n).ne', (hs n).ne']
  let C := |R₀| + |R₀⁻¹| + ‖z₀‖ + |‖z₀‖/R₀| + 1
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [abs_nonneg R₀,abs_nonneg (R₀⁻¹),norm_nonneg z₀,abs_nonneg (‖z₀‖/R₀)]
  have l₀ : R₀ < C := by
    dsimp [C]
    linarith [le_abs_self R₀,abs_nonneg (R₀⁻¹),norm_nonneg z₀,abs_nonneg (‖z₀‖/R₀)]
  have l₁ : R₀⁻¹ < C := by
    dsimp [C]
    linarith [abs_nonneg R₀,le_abs_self (R₀⁻¹),norm_nonneg z₀,abs_nonneg (‖z₀‖/R₀)]
  have l₂ : ‖z₀‖ < C := by
    dsimp [C]
    linarith [abs_nonneg R₀,abs_nonneg (R₀⁻¹),abs_nonneg (‖z₀‖/R₀)]
  have l₃ : ‖z₀‖/R₀ < C := by
    dsimp [C]
    linarith [abs_nonneg R₀,abs_nonneg (R₀⁻¹),norm_nonneg z₀,le_abs_self (‖z₀‖/R₀)]
  refine ⟨C,hC,?_⟩
  filter_upwards [hBack.eventually (eventually_lt_nhds l₁),
    hR.eventually (eventually_lt_nhds l₀), hD₁.eventually (eventually_lt_nhds l₂),
    hD₂.eventually (eventually_lt_nhds l₃)] with n h₁ h₂ h₃ h₄
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

/-- A single matched new representative determines one entire original upstairs
fibre on that same stage. Its deck-equivariant comparison is unique sheetwise;
no independent re-choice of a sheet subsequence is made. -/
theorem a_single_matched_native_representative_determines_its_entire_old_equivariant_fibre
    (ν N L V : ℕ) [NeZero ν] (x₀ : E4)
    (axis : Fin N → Bool) (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
    (physical : Fin L → Fin N) (rep : Fin N → Fin L)
    (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
    (deck : DeckGroup ν → Fin L ≃ Fin L)
    (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ)
    (newPhysical : Fin V → Fin 1) (newRep : Fin 1 → Fin V)
    (newCenter : Fin V → ℕ → E4) (newRadius : Fin V → ℕ → ℝ)
    (newDeck : DeckGroup ν → Fin V ≃ Fin V)
    (hOld : FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius physical rep upCenter upRadius deck)
    (hNew : FixedActualPuncturedOrbitLiftRows ν x₀ 1 V (fun _ => aNew) (fun _ => cNew)
      (fun _ => rNew) newPhysical newRep newCenter newRadius newDeck)
    (ρ τ : ℕ → ℕ) (hρ : StrictMono ρ) (hτ : StrictMono τ)
    (i₀ : Fin L)
    (hAnchor : CofinalNativeComparison (upCenter i₀ ∘ ρ ∘ τ) (newCenter (newRep 0) ∘ τ)
      (upRadius i₀ ∘ ρ ∘ τ) (newRadius (newRep 0) ∘ τ)) :
    ∃ F : Fin V ≃ {i : Fin L // physical i = physical i₀},
      (F (newRep 0)).1 = i₀ ∧
      (∀ j δ, (F (newDeck δ j)).1 = deck δ (F j).1) ∧
      (∀ j, CofinalNativeComparison (upCenter (F j).1 ∘ ρ ∘ τ) (newCenter j ∘ τ)
        (upRadius (F j).1 ∘ ρ ∘ τ) (newRadius j ∘ τ)) ∧
      (∀ j i, CofinalNativeComparison (upCenter i ∘ ρ ∘ τ) (newCenter j ∘ τ)
        (upRadius i ∘ ρ ∘ τ) (newRadius j ∘ τ) → i = (F j).1) := by
  classical
  obtain ⟨_,_,_,hRadius,_,hSep,_,_,hTrans,hDeck,_⟩ := hOld
  obtain ⟨_,_,_,hNewRadius,_,hNewSep,_,_,hNewTrans,hNewDeck,_⟩ := hNew
  let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
  let IsMatch := fun (j : Fin V) (i : Fin L) =>
    CofinalNativeComparison (upCenter i ∘ ρ ∘ τ) (newCenter j ∘ τ)
      (upRadius i ∘ ρ ∘ τ) (newRadius j ∘ τ)
  have rotate (δ : DeckGroup ν) (j : Fin V) (i : Fin L) (h : IsMatch j i) :
      IsMatch (newDeck δ j) (deck δ i) := by
    obtain ⟨C,hC,h⟩ := h
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hn
    simp only [Function.comp_apply,ActualNativeComparability] at hn ⊢
    rw [(hDeck δ i (ρ (τ n))).2.1,(hNewDeck δ j (τ n)).2.1,
      (hDeck δ i (ρ (τ n))).2.2,(hNewDeck δ j (τ n)).2.2]
    change upRadius i (ρ (τ n)) / newRadius j (τ n) ≤ C ∧
      newRadius j (τ n) / upRadius i (ρ (τ n)) ≤ C ∧
      dist (G δ (upCenter i (ρ (τ n)))) (G δ (newCenter j (τ n))) / upRadius i (ρ (τ n)) ≤ C ∧
      dist (G δ (newCenter j (τ n))) (G δ (upCenter i (ρ (τ n)))) / newRadius j (τ n) ≤ C
    simpa only [(G δ).dist_map] using hn
  have uniqueOld (j : Fin V) (i i' : Fin L) (h : IsMatch j i) (h' : IsMatch j i') :
      i = i' := by
    by_contra hi
    have hb := cofinal_native_comparison_trans
      (fun n => hRadius i (ρ (τ n))) (fun n => hNewRadius j (τ n))
      (fun n => hRadius i' (ρ (τ n))) h (cofinal_native_comparison_symm h')
    exact native_separated_sheets_cannot_be_cofinally_compared
      ((hSep i i' hi).comp (hρ.comp hτ).tendsto_atTop) hb
  have uniqueNew (j j' : Fin V) (i : Fin L) (h : IsMatch j i) (h' : IsMatch j' i) :
      j = j' := by
    by_contra hj
    have hb := cofinal_native_comparison_trans
      (fun n => hNewRadius j (τ n)) (fun n => hRadius i (ρ (τ n)))
      (fun n => hNewRadius j' (τ n)) (cofinal_native_comparison_symm h) h'
    exact native_separated_sheets_cannot_be_cofinally_compared
      ((hNewSep j j' hj).comp hτ.tendsto_atTop) hb
  have hExist (j : Fin V) : ∃ i, IsMatch j i ∧ physical i = physical i₀ := by
    obtain ⟨δ,hδ⟩ := hNewTrans (newRep 0) j (Subsingleton.elim _ _)
    exact ⟨deck δ i₀,hδ ▸ rotate δ (newRep 0) i₀ hAnchor,(hDeck δ i₀ 0).1⟩
  choose f hf using hExist
  have hbase : f (newRep 0) = i₀ := uniqueOld _ _ _ (hf _).1 hAnchor
  have hEq (δ : DeckGroup ν) (j : Fin V) : f (newDeck δ j) = deck δ (f j) :=
    uniqueOld _ _ _ (hf _).1 (rotate δ j (f j) (hf j).1)
  let F : Fin V → {i : Fin L // physical i = physical i₀} := fun j => ⟨f j,(hf j).2⟩
  have inj : Function.Injective F := by
    intro j j' h
    have he : f j = f j' := congrArg Subtype.val h
    exact uniqueNew j j' (f j) (hf j).1 (he.symm ▸ (hf j').1)
  have surj : Function.Surjective F := by
    intro i
    obtain ⟨δ,hδ⟩ := hTrans i₀ i.1 i.2.symm
    refine ⟨newDeck δ (newRep 0), Subtype.ext ?_⟩
    change f (newDeck δ (newRep 0)) = i.1
    rw [hEq,hbase,hδ]
  let e := Equiv.ofBijective F ⟨inj,surj⟩
  refine ⟨e,hbase,fun j δ => hEq δ j,fun j => (hf j).1,?_⟩
  intro j i hi
  exact uniqueOld j i (f j) hi (hf j).1


def ExpectedExactFibreSupportB2814_1 : Prop :=
  ∀ {a b : ℕ → E4} {r s : ℕ → ℝ}
    (h : CofinalNativeComparison a b r s),
    CofinalNativeComparison b a s r

def ExpectedExactFibreSupportB2814_2 : Prop :=
  ∀ {a b c : ℕ → E4} {r s t : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n) (ht : ∀ n, 0 < t n)
    (h₁ : CofinalNativeComparison a b r s) (h₂ : CofinalNativeComparison b c s t),
    CofinalNativeComparison a c r t

def ExpectedExactFibreSupportB2814_3 : Prop :=
  ∀ {a b : ℕ → E4} {r s : ℕ → ℝ}
    (hSep : Tendsto (fun n => r n / s n + s n / r n + dist (a n) (b n) / r n) atTop atTop)
    (h : CofinalNativeComparison a b r s),
    False

def ExpectedExactFibreSupportB2814_4 : Prop :=
  ∀ {a b : ℕ → E4} {r s : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n)
    (z₀ : E4) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (hz : Tendsto (fun n => (r n)⁻¹ • (b n-a n)) atTop (𝓝 z₀))
    (hR : Tendsto (fun n => s n/r n) atTop (𝓝 R₀)),
    CofinalNativeComparison a b r s

def ExpectedExactFibreSupportB2814_5 : Prop :=
  ∀ (ν N L V : ℕ) [NeZero ν] (x₀ : E4)
    (axis : Fin N → Bool) (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
    (physical : Fin L → Fin N) (rep : Fin N → Fin L)
    (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
    (deck : DeckGroup ν → Fin L ≃ Fin L)
    (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ)
    (newPhysical : Fin V → Fin 1) (newRep : Fin 1 → Fin V)
    (newCenter : Fin V → ℕ → E4) (newRadius : Fin V → ℕ → ℝ)
    (newDeck : DeckGroup ν → Fin V ≃ Fin V)
    (hOld : FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius physical rep upCenter upRadius deck)
    (hNew : FixedActualPuncturedOrbitLiftRows ν x₀ 1 V (fun _ => aNew) (fun _ => cNew)
      (fun _ => rNew) newPhysical newRep newCenter newRadius newDeck)
    (ρ τ : ℕ → ℕ) (hρ : StrictMono ρ) (hτ : StrictMono τ)
    (i₀ : Fin L)
    (hAnchor : CofinalNativeComparison (upCenter i₀ ∘ ρ ∘ τ) (newCenter (newRep 0) ∘ τ)
      (upRadius i₀ ∘ ρ ∘ τ) (newRadius (newRep 0) ∘ τ)),
    ∃ F : Fin V ≃ {i : Fin L // physical i = physical i₀},
      (F (newRep 0)).1 = i₀ ∧
      (∀ j δ, (F (newDeck δ j)).1 = deck δ (F j).1) ∧
      (∀ j, CofinalNativeComparison (upCenter (F j).1 ∘ ρ ∘ τ) (newCenter j ∘ τ)
        (upRadius (F j).1 ∘ ρ ∘ τ) (newRadius j ∘ τ)) ∧
      (∀ j i, CofinalNativeComparison (upCenter i ∘ ρ ∘ τ) (newCenter j ∘ τ)
        (upRadius i ∘ ρ ∘ τ) (newRadius j ∘ τ) → i = (F j).1)

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget.FibreSupport
