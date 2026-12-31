import KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology Classical BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
universe u

open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)

def symmetricNativeScore (a b : E4) (r s : ℝ) : ℝ :=
  r / s + s / r + dist a b / (r + s)

def nativeDirectedScore (a b : E4) (r s : ℝ) : ℝ :=
  r / s + s / r + dist a b / r

theorem symmetric_native_score_controls_both_original_directions
    (a b : E4) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    symmetricNativeScore a b r s ≤ nativeDirectedScore a b r s ∧
    symmetricNativeScore a b r s ≤ nativeDirectedScore b a s r := by
  unfold symmetricNativeScore nativeDirectedScore
  constructor
  · have h : dist a b / (r+s) ≤ dist a b / r :=
      div_le_div_of_nonneg_left dist_nonneg hr (le_add_of_nonneg_right hs.le)
    linarith only [h]
  · rw [dist_comm b a, show s / r + r / s = r / s + s / r from add_comm _ _]
    have h : dist a b / (r+s) ≤ dist a b / s :=
      div_le_div_of_nonneg_left dist_nonneg hs (le_add_of_nonneg_left hr.le)
    linarith only [h]

theorem choose_strict_native_times
    (P : ℕ → ℕ → Prop) (h : ∀ t a, ∃ n, a ≤ n ∧ P t n) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ t, P t (τ t) := by
  classical
  let step := fun t a => (h t a).choose
  have hStep (t a : ℕ) : a ≤ step t a ∧ P t (step t a) := (h t a).choose_spec
  let τ : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev => step (k+1) (prev+1))
  refine ⟨τ, strictMono_nat_of_lt_succ (fun k => ?_), ?_⟩
  · exact (hStep (k+1) (τ k+1)).1
  · intro k
    cases k with
    | zero => exact (hStep 0 0).2
    | succ k => exact (hStep (k+1) (τ k+1)).2

/-- Stagewise equivariance of the original sheet cut lets one pointwise
failing candidate sheet be transferred to every candidate sheet at that stage. -/
theorem if_no_separated_actual_extension_then_one_eventual_score_bound
    {I J Γ : Type u} (oldDeck : Γ → I ≃ I) (newDeck : Γ → J ≃ J)
    (score : I → J → ℕ → ℝ)
    (hDeck : ∀ γ i j n, score (oldDeck γ i) (newDeck γ j) n = score i j n)
    (hTrans : ∀ j j', ∃ γ, newDeck γ j = j')
    (hNoEscape : ∀ τ : ℕ → ℕ, StrictMono τ →
      (∀ i j, Tendsto (fun n => score i j (τ n)) atTop atTop) → False) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j, ∃ i, score i j n ≤ C := by
  classical
  by_contra h
  have hUnbounded (C : ℝ) (hC : 0 < C) :
      ∃ᶠ n in atTop, ∃ j, ∀ i, C < score i j n := by
    intro hNo
    apply h
    refine ⟨C, hC, ?_⟩
    filter_upwards [hNo] with n hn j
    by_contra! hj
    exact hn ⟨j, hj⟩
  have hSelect (k a : ℕ) :
      ∃ n, a ≤ n ∧ ∀ i j, (k : ℝ) + 1 < score i j n := by
    obtain ⟨n, ⟨j₀, hbad⟩, hn⟩ :=
      ((hUnbounded ((k : ℝ)+1) (by positivity)).and_eventually (eventually_ge_atTop a)).exists
    refine ⟨n, hn, fun i j => ?_⟩
    obtain ⟨γ,hγ⟩ := hTrans j₀ j
    have hEq := hDeck γ ((oldDeck γ).symm i) j₀ n
    rw [(oldDeck γ).apply_symm_apply, hγ] at hEq
    exact (hbad ((oldDeck γ).symm i)).trans_eq hEq.symm
  obtain ⟨τ, hτ, hFar⟩ := choose_strict_native_times
    (fun k n => ∀ i j, (k : ℝ)+1 < score i j n) hSelect
  apply hNoEscape τ hτ
  intro i j
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge B
  filter_upwards [eventually_ge_atTop m] with k hk
  have hmk : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  linarith [hFar k i j]

def ActualNativeComparability (C : ℝ) (a b : E4) (r s : ℝ) : Prop :=
  r / s ≤ C ∧ s / r ≤ C ∧ dist a b / r ≤ C ∧ dist b a / s ≤ C

theorem bounded_symmetric_score_gives_actual_native_comparability
    (C r s : ℝ) (a b : E4) (hC : 0 < C) (hr : 0 < r) (hs : 0 < s)
    (hb : symmetricNativeScore a b r s ≤ C) :
    ActualNativeComparability (max C (C*(C+1))) a b r s := by
  have hp : 0 < r+s := add_pos hr hs
  have hd : 0 ≤ dist a b / (r+s) := div_nonneg dist_nonneg hp.le
  have ha : 0 ≤ r / s := div_nonneg hr.le hs.le
  have hb' : 0 ≤ s / r := div_nonneg hs.le hr.le
  unfold symmetricNativeScore at hb
  have h1 : r/s ≤ C := by linarith
  have h2 : s/r ≤ C := by linarith
  have h3 : dist a b / (r+s) ≤ C := by linarith
  have hR : dist a b / r = (dist a b / (r+s)) * (s/r+1) := by
    field_simp [hr.ne', hp.ne']
    ring
  have hS : dist b a / s = (dist a b / (r+s)) * (r/s+1) := by
    rw [dist_comm b a]
    field_simp [hs.ne', hp.ne']
  refine ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), ?_, ?_⟩
  · rw [hR]
    have fact : (s/r + 1) ≤ C+1 := by linarith only [h2]
    have hmul : dist a b / (r+s) * (s/r + 1) ≤ C*(C+1) :=
      mul_le_mul h3 fact (by positivity) hC.le
    exact hmul.trans (le_max_right C (C*(C+1)))
  · rw [hS]
    have fact : (r/s + 1) ≤ C+1 := by linarith only [h1]
    have hmul : dist a b / (r+s) * (r/s + 1) ≤ C*(C+1) :=
      mul_le_mul h3 fact (by positivity) hC.le
    exact hmul.trans (le_max_right C (C*(C+1)))

theorem actual_recentered_affine_and_quartic_read
    (a b : E4) (r s : ℝ) (hr : 0 < r) (f : E4 → ℝ)
    (x : E4) :
    let z := r⁻¹ • (b-a)
    let rel := s/r
    b+s • x = a+r • (z+rel • x) ∧
    s^4 * f (b+s • x) = rel^4 * (r^4 * f (a+r • (z+rel • x))) := by
  intro z rel
  have hShift : r • z = b-a := by
    change r • (r⁻¹ • (b-a)) = b-a
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hRatio : r * rel = s := by
    change r*(s/r)=s
    field_simp [hr.ne']
  have hAff : b+s • x = a+r • (z+rel • x) := by
    rw [smul_add, hShift, smul_smul, hRatio]
    abel
  refine ⟨hAff, ?_⟩
  rw [← hAff, ← mul_assoc]
  congr 1
  rw [← mul_pow, mul_comm rel r, hRatio]

def ExpectedOriginalCaptureSupportB2800_0 : Prop :=
  ∀ (a b : E4) (r s : ℝ) (hr : 0 < r) (hs : 0 < s),
  symmetricNativeScore a b r s ≤ nativeDirectedScore a b r s ∧
    symmetricNativeScore a b r s ≤ nativeDirectedScore b a s r

def ExpectedOriginalCaptureSupportB2800_1 : Prop :=
  ∀ (P : ℕ → ℕ → Prop) (h : ∀ t a, ∃ n, a ≤ n ∧ P t n),
  ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ t, P t (τ t)

def ExpectedOriginalCaptureSupportB2800_2 : Prop :=
  ∀ {I J Γ : Type u} (oldDeck : Γ → I ≃ I) (newDeck : Γ → J ≃ J)
    (score : I → J → ℕ → ℝ)
    (hDeck : ∀ γ i j n, score (oldDeck γ i) (newDeck γ j) n = score i j n)
    (hTrans : ∀ j j', ∃ γ, newDeck γ j = j')
    (hNoEscape : ∀ τ : ℕ → ℕ, StrictMono τ →
      (∀ i j, Tendsto (fun n => score i j (τ n)) atTop atTop) → False),
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j, ∃ i, score i j n ≤ C

def ExpectedOriginalCaptureSupportB2800_3 : Prop :=
  ∀ (C r s : ℝ) (a b : E4) (hC : 0 < C) (hr : 0 < r) (hs : 0 < s)
    (hb : symmetricNativeScore a b r s ≤ C),
  ActualNativeComparability (max C (C*(C+1))) a b r s

def ExpectedOriginalCaptureSupportB2800_4 : Prop :=
  ∀ (a b : E4) (r s : ℝ) (hr : 0 < r) (f : E4 → ℝ)
    (x : E4),
  let z := r⁻¹ • (b-a)
    let rel := s/r
    b+s • x = a+r • (z+rel • x) ∧
    s^4 * f (b+s • x) = rel^4 * (r^4 * f (a+r • (z+rel • x)))


universe v
open _root_.KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open _root_.KnotHolonomy.FullContracts20261013
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
open scoped ENNReal

/-- Named exactly original B2795 orbit witnesses, without hiding a choice of lift behind an existential. -/
def FixedActualPuncturedOrbitLiftRows (ν : ℕ) (basePoint : E4)
    (N U : ℕ) (axis : Fin N → Bool) (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
    (physical : Fin U → Fin N) (rep : Fin N → Fin U)
    (upCenter : Fin U → ℕ → E4) (upRadius : Fin U → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin U ≃ Fin U) : Prop :=
        (∀ i, physical (rep i) = i) ∧
        (∀ i n, upCenter (rep i) n = center i n ∧ upRadius (rep i) n = radius i n) ∧
        (∀ i : Fin N, ((Finset.univ : Finset (Fin U)).filter fun j => physical j = i).card =
          (if axis i then 1 else ν)) ∧
        (∀ i n, 0 < upRadius i n) ∧
        (∀ i, Tendsto (upCenter i) atTop (𝓝 basePoint) ∧ Tendsto (upRadius i) atTop (𝓝 0)) ∧
        (∀ i j : Fin U, i ≠ j → Tendsto (fun n =>
          upRadius i n / upRadius j n + upRadius j n / upRadius i n +
            dist (upCenter i n) (upCenter j n) / upRadius i n) atTop atTop) ∧
        (∀ i, deckIndex 1 i = i) ∧
        (∀ γ δ i, deckIndex (γ * δ) i = deckIndex γ (deckIndex δ i)) ∧
        (∀ i j, physical i = physical j → ∃ γ, deckIndex γ i = j) ∧
        (∀ γ i n, physical (deckIndex γ i) = physical i ∧ upRadius (deckIndex γ i) n = upRadius i n ∧
          upCenter (deckIndex γ i) n =
            ASDAdjoint.deckCoordinates ν (Int.ofNat (Multiplicative.toAdd γ).val) (upCenter i n)) ∧
        (∀ i, axis i = true → ∀ n, ASDGeometry.normalProjection (upCenter (rep i) n) = 0)

theorem fixed_actual_orbits_retain_all_deck_and_fibre_rows_on_the_same_subsequence
    (ν N U : ℕ) (basePoint : E4) (axis : Fin N → Bool)
    (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
    (physical : Fin U → Fin N) (rep : Fin N → Fin U)
    (upCenter : Fin U → ℕ → E4) (upRadius : Fin U → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin U ≃ Fin U) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (h : FixedActualPuncturedOrbitLiftRows ν basePoint N U axis center radius
      physical rep upCenter upRadius deckIndex) :
    FixedActualPuncturedOrbitLiftRows ν basePoint N U axis
      (fun i => center i ∘ τ) (fun i => radius i ∘ τ)
      physical rep (fun i => upCenter i ∘ τ) (fun i => upRadius i ∘ τ) deckIndex := by
  obtain ⟨hPhysicalRep, hRep, hCount, hRadius, hLimits, hUpSep, hUnit, hMul, hTransit, hRead, hAxis⟩ := h
  exact ⟨hPhysicalRep, (fun i n => hRep i (τ n)), hCount, (fun i n => hRadius i (τ n)),
    (fun i => ⟨(hLimits i).1.comp hτ.tendsto_atTop, (hLimits i).2.comp hτ.tendsto_atTop⟩),
    (fun i j hne => (hUpSep i j hne).comp hτ.tendsto_atTop),
    hUnit, hMul, hTransit, (fun γ i n => hRead γ i (τ n)), (fun i hi n => hAxis i hi (τ n))⟩

theorem original_punctured_native_round_rows_survive_the_same_further_subsequence
    (density : ℕ → E4 → ℝ) (sourceIndex σ τ : ℕ → ℕ)
    (center : ℕ → E4) (radius : ℕ → ℝ) (energy : ℝ) (bad : Finset E4)
    (f : E4 → ℝ) (q : ℕ → E4 → ℝ) (hτ : StrictMono τ)
    (h : NativeRoundPuncturedRead.{v} density sourceIndex σ center radius energy bad f q) :
    NativeRoundPuncturedRead.{v} density sourceIndex (σ ∘ τ) (center ∘ τ) (radius ∘ τ)
      energy bad f (q ∘ τ) := by
  obtain ⟨N, A, hA, hC, u, b, hi, hnn, hSix, hPull, hf, hfn, hq, hqn, hLocal, hMom, hE⟩ := h
  refine ⟨N, A, hA, hC, u, b, hi, hnn, hSix, hPull, hf, hfn,
    (fun n => hq (τ n)), (fun n => hqn (τ n)), ?_, ?_, hE⟩
  · intro W hW hBad
    exact (hLocal W hW hBad).comp hτ.tendsto_atTop
  · intro n Q hQ
    exact hMom (τ n) Q hQ

/-- Union of actual covers. This reproduces only B2617's finite-sum
orbit combinatorics. The profile and maximality arguments are not B2617. -/
theorem old_and_one_separated_actual_orbit_cover_the_native_mixed_sum
    (ν N U V : ℕ) (basePoint : E4)
    (axis : Fin N → Bool) (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
    (physical : Fin U → Fin N) (rep : Fin N → Fin U)
    (upCenter : Fin U → ℕ → E4) (upRadius : Fin U → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin U ≃ Fin U)
    (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ)
    (newPhysical : Fin V → Fin 1) (newRep : Fin 1 → Fin V)
    (newUpCenter : Fin V → ℕ → E4) (newUpRadius : Fin V → ℕ → ℝ)
    (newDeckIndex : DeckGroup ν → Fin V ≃ Fin V)
    (hOld : FixedActualPuncturedOrbitLiftRows ν basePoint N U axis center radius physical rep upCenter upRadius deckIndex)
    (hNew : FixedActualPuncturedOrbitLiftRows ν basePoint 1 V (fun _ => aNew) (fun _ => cNew) (fun _ => rNew)
      newPhysical newRep newUpCenter newUpRadius newDeckIndex)
    (hOldNewUp : ∀ i j, Tendsto (fun n =>
      upRadius i n / newUpRadius j n + newUpRadius j n / upRadius i n +
        dist (upCenter i n) (newUpCenter j n) / upRadius i n) atTop atTop)
    (hNewOldUp : ∀ j i, Tendsto (fun n =>
      newUpRadius j n / upRadius i n + upRadius i n / newUpRadius j n +
        dist (newUpCenter j n) (upCenter i n) / newUpRadius j n) atTop atTop) :
    ActualPuncturedAtlasOrbits ν basePoint (N+1) (Fin.lastCases aNew axis)
      (Fin.lastCases cNew center) (Fin.lastCases rNew radius) := by
  classical
  obtain ⟨hPhysicalRep, hRep, hCount, hRadius, hLimits, hUpSep, hUnit, hMul, hTransit, hRead, hAxis⟩ := hOld
  obtain ⟨hNewPhysicalRep, hNewRep, hNewCount, hNewRadius, hNewLimits, hNewUpSep,
    hNewUnit, hNewMul, hNewTransit, hNewRead, hNewAxis⟩ := hNew
  let axisPlus : Fin (N + 1) → Bool := Fin.lastCases aNew axis
  let centerPlus : Fin (N + 1) → ℕ → E4 := Fin.lastCases cNew center
  let radiusPlus : Fin (N + 1) → ℕ → ℝ := Fin.lastCases rNew radius
  have hRepCenter (i : Fin N) (n : ℕ) : upCenter (rep i) n = center i n := (hRep i n).1
  have hRepRadius (i : Fin N) (n : ℕ) : upRadius (rep i) n = radius i n := (hRep i n).2
  have hNewRepCenter (i : Fin 1) (n : ℕ) : newUpCenter (newRep i) n = cNew n := (hNewRep i n).1
  have hNewRepRadius (i : Fin 1) (n : ℕ) : newUpRadius (newRep i) n = rNew n := (hNewRep i n).2
  let split : Fin (U + V) ≃ Fin U ⊕ Fin V := finSumFinEquiv.symm
  let old (i : Fin U) : Fin (U + V) := split.symm (Sum.inl i)
  let added (j : Fin V) : Fin (U + V) := split.symm (Sum.inr j)
  have splitOld (i : Fin U) : split (old i) = Sum.inl i := split.apply_symm_apply _
  have splitAdded (j : Fin V) : split (added j) = Sum.inr j := split.apply_symm_apply _
  have oldInj : Function.Injective old := fun _ _ h => Sum.inl.inj (split.symm.injective h)
  have addedInj : Function.Injective added := fun _ _ h => Sum.inr.inj (split.symm.injective h)
  have oldNeAdded (i : Fin U) (j : Fin V) : old i ≠ added j := by
    intro h
    have incompatible : Sum.inl (β := Fin V) i = Sum.inr j := split.symm.injective h
    cases incompatible
  have casesUp (x : Fin (U + V)) : (∃ i, x = old i) ∨ (∃ j, x = added j) := by
    cases hx : split x with
    | inl i => exact Or.inl ⟨i, split.injective (hx.trans (splitOld i).symm)⟩
    | inr j => exact Or.inr ⟨j, split.injective (hx.trans (splitAdded j).symm)⟩
  let physicalPlus (x : Fin (U + V)) : Fin (N + 1) :=
    (split x).elim (Fin.castSucc ∘ physical) (fun _ => Fin.last N)
  let repPlus : Fin (N + 1) → Fin (U + V) :=
    Fin.lastCases (added (newRep 0)) (fun i => old (rep i))
  let upCenterPlus (x : Fin (U + V)) : ℕ → E4 :=
    (split x).elim upCenter newUpCenter
  let upRadiusPlus (x : Fin (U + V)) : ℕ → ℝ :=
    (split x).elim upRadius newUpRadius
  let deckPlus (γ : DeckGroup ν) :
      Fin (U + V) ≃ Fin (U + V) :=
    (split.trans (Equiv.sumCongr (deckIndex γ) (newDeckIndex γ))).trans split.symm
  have pOld (i : Fin U) : physicalPlus (old i) = (physical i).castSucc := by
    simp [physicalPlus, splitOld]
  have pAdded (j : Fin V) : physicalPlus (added j) = Fin.last N := by
    simp [physicalPlus, splitAdded]
  have cOld (i : Fin U) (n : ℕ) : upCenterPlus (old i) n = upCenter i n := by
    simp [upCenterPlus, splitOld]
  have cAdded (j : Fin V) (n : ℕ) : upCenterPlus (added j) n = newUpCenter j n := by
    simp [upCenterPlus, splitAdded]
  have rOld (i : Fin U) (n : ℕ) : upRadiusPlus (old i) n = upRadius i n := by
    simp [upRadiusPlus, splitOld]
  have rAdded (j : Fin V) (n : ℕ) : upRadiusPlus (added j) n = newUpRadius j n := by
    simp [upRadiusPlus, splitAdded]
  have dOld (γ) (i : Fin U) : deckPlus γ (old i) = old (deckIndex γ i) := by
    simp [deckPlus, splitOld, old]
  have dAdded (γ) (j : Fin V) : deckPlus γ (added j) = added (newDeckIndex γ j) := by
    simp [deckPlus, splitAdded, added]
  have newPhysicalZero (j : Fin V) : newPhysical j = 0 := Subsingleton.elim _ _
  have lastNeCastSucc (i : Fin N) : Fin.last N ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  have fiberOld (i : Fin N) :
      (Finset.univ.filter (fun x => physicalPlus x = i.castSucc)) =
        (Finset.univ.filter (fun j => physical j = i)).map ⟨old, oldInj⟩ := by
    ext x
    rcases casesUp x with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [pOld]
    · simp [pAdded, lastNeCastSucc, oldNeAdded]
  have fiberAdded :
      (Finset.univ.filter (fun x => physicalPlus x = Fin.last N)) =
        (Finset.univ.filter (fun j => newPhysical j = 0)).map ⟨added, addedInj⟩ := by
    ext x
    rcases casesUp x with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [pOld, Fin.castSucc_ne_last, fun k => (oldNeAdded j k).symm]
    · simp [pAdded, newPhysicalZero]
  have hOrbitExtension : ActualPuncturedAtlasOrbits ν basePoint (N + 1) axisPlus centerPlus radiusPlus := by
    unfold ActualPuncturedAtlasOrbits
    refine ⟨U + V, physicalPlus, repPlus, upCenterPlus, upRadiusPlus, deckPlus, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [repPlus, Fin.lastCases_last, pAdded]
      · simp only [repPlus, Fin.lastCases_castSucc, pOld, hPhysicalRep]
    · intro i n
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [repPlus, centerPlus, radiusPlus, Fin.lastCases_last,
          cAdded, rAdded, hNewRepCenter, hNewRepRadius, and_self]
      · simp only [repPlus, centerPlus, radiusPlus, Fin.lastCases_castSucc,
          cOld, rOld, hRepCenter, hRepRadius, and_self]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [fiberAdded, Finset.card_map]
        simpa only [axisPlus, Fin.lastCases_last] using hNewCount (0 : Fin 1)
      · rw [fiberOld, Finset.card_map]
        simpa only [axisPlus, Fin.lastCases_castSucc] using hCount j
    · intro x n
      rcases casesUp x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simpa only [rOld] using hRadius i n
      · simpa only [rAdded] using hNewRadius j n
    · intro x
      rcases casesUp x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simpa [upCenterPlus, upRadiusPlus, splitOld] using hLimits i
      · simpa [upCenterPlus, upRadiusPlus, splitAdded] using hNewLimits j
    · intro x y hxy
      rcases casesUp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases casesUp y with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simpa only [cOld, rOld] using hUpSep i j (fun h => hxy (congrArg old h))
      · simpa only [cOld, rOld, cAdded, rAdded] using hOldNewUp i j
      · simpa only [cOld, rOld, cAdded, rAdded] using hNewOldUp i j
      · simpa only [cAdded, rAdded] using hNewUpSep i j (fun h => hxy (congrArg added h))
    · intro x
      rcases casesUp x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [dOld, hUnit]
      · simp only [dAdded, hNewUnit]
    · intro γ δ x
      rcases casesUp x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [dOld, hMul]
      · simp only [dAdded, hNewMul]
    · intro x y hp
      rcases casesUp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases casesUp y with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hp₀ : physical i = physical j := by simpa only [pOld, Fin.castSucc_inj] using hp
        obtain ⟨γ, hγ⟩ := hTransit i j hp₀
        exact ⟨γ, by simp only [dOld, hγ]⟩
      · exact (Fin.castSucc_ne_last _ (by simpa only [pOld, pAdded] using hp)).elim
      · exact (Fin.castSucc_ne_last _ (by simpa only [pOld, pAdded] using hp.symm)).elim
      · obtain ⟨γ, hγ⟩ := hNewTransit i j (Subsingleton.elim _ _)
        exact ⟨γ, by simp only [dAdded, hγ]⟩
    · intro γ x n
      rcases casesUp x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨hp, hr, hc⟩ := hRead γ i n
        simpa only [dOld, pOld, rOld, cOld] using
          And.intro (congrArg Fin.castSucc hp) (And.intro hr hc)
      · obtain ⟨_, hr, hc⟩ := hNewRead γ j n
        simpa only [dAdded, pAdded, rAdded, cAdded] using
          And.intro (rfl : Fin.last N = Fin.last N) (And.intro hr hc)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro ha n
        simpa only [repPlus, Fin.lastCases_last, cAdded] using
          hNewAxis 0 (by simpa only [axisPlus, Fin.lastCases_last] using ha) n
      · intro ha n
        simpa only [repPlus, Fin.lastCases_castSucc, cOld] using
          hAxis j (by simpa only [axisPlus, Fin.lastCases_castSucc] using ha) n
  exact hOrbitExtension


theorem actual_affine_maps_converge_uniformly_on_each_native_closed_ball
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (hz : Tendsto z atTop (𝓝 z₀)) (hr : Tendsto r atTop (𝓝 r₀)) :
    ∀ (R ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
        dist (z n + r n • x) (z₀ + r₀ • x) < ε := by
  intro R ε hε
  let M := max R 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [(Metric.tendsto_nhds.1 hz) (ε/2) (half_pos hε),
    (Metric.tendsto_nhds.1 hr) ((ε/2)/M) (div_pos (half_pos hε) hM)] with n hzn hrn
  intro x hx
  have hxM : ‖x‖ ≤ M := by
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    exact hxR.trans (le_max_left _ _)
  have hz' : ‖z n-z₀‖ < ε/2 := by rwa [dist_eq_norm] at hzn
  have hr' : ‖r n-r₀‖ < (ε/2)/M := by rwa [dist_eq_norm] at hrn
  have hsmall : ‖r n-r₀‖ * ‖x‖ < ε/2 :=
    (mul_le_mul_of_nonneg_left hxM (norm_nonneg _)).trans_lt ((lt_div_iff₀ hM).mp hr')
  rw [dist_eq_norm, show z n + r n • x - (z₀ + r₀ • x) = (z n-z₀) + (r n-r₀) • x by
    rw [sub_smul]; abel]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul]
  linarith

/-- A fixed original comparable lift along a true further subsequence. The
raw-read identity uses the same original stage function on both sides. -/
theorem comparable_native_lifts_yield_a_fixed_nonzero_affine_limit_and_exact_quartic_read
    (U : ℕ) (oldCenter : Fin U → ℕ → E4) (oldRadius : Fin U → ℕ → ℝ)
    (newCenter : ℕ → E4) (newRadius : ℕ → ℝ)
    (stageCutoff : ℕ → E4 → ℝ)
    (hOld : ∀ i n, 0 < oldRadius i n) (hNew : ∀ n, 0 < newRadius n)
    (C : ℝ) (hC : 0 < C)
    (hBound : ∀ᶠ n in atTop, ∃ i, ActualNativeComparability C
      (oldCenter i n) (newCenter n) (oldRadius i n) (newRadius n)) :
    ∃ (i : Fin U) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ),
      let z := fun n => (oldRadius i (τ n))⁻¹ • (newCenter (τ n) - oldCenter i (τ n))
      let r := fun n => newRadius (τ n) / oldRadius i (τ n)
      let ψ₀ := fun n (x : E4) => oldCenter i (τ n) + oldRadius i (τ n) • x
      let ψ₁ := fun n (x : E4) => newCenter (τ n) + newRadius (τ n) • x
      let q₀ := fun n x => (oldRadius i (τ n))^4 * stageCutoff (τ n) (ψ₀ n x)
      let q₁ := fun n x => (newRadius (τ n))^4 * stageCutoff (τ n) (ψ₁ n x)
      StrictMono τ ∧ (0 < r₀ ∧ 1/C ≤ r₀ ∧ r₀ ≤ C ∧ ‖z₀‖ ≤ C) ∧
      Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
      (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
        dist (z n + r n • x) (z₀ + r₀ • x) < ε) ∧
      (∀ n x, ψ₁ n x = ψ₀ n (z n + r n • x) ∧ q₁ n x = (r n)^4 * q₀ n (z n + r n • x)) := by
  classical
  let P := fun (i : Fin U) n => ActualNativeComparability C
    (oldCenter i n) (newCenter n) (oldRadius i n) (newRadius n)
  have hFixed : ∃ i, ∃ᶠ n in atTop, P i n := by
    by_contra h
    have hEvery : ∀ i, ∀ᶠ n in atTop, ¬ P i n := by
      intro i
      by_contra hi
      exact h ⟨i, hi⟩
    have hTogether : ∀ᶠ n in atTop, ∀ i ∈ (Finset.univ : Finset (Fin U)), ¬ P i n :=
      (eventually_all_finset Finset.univ).2 (fun i _ => hEvery i)
    have hFalse : ∀ᶠ _ in (atTop : Filter ℕ), False := by
      filter_upwards [hTogether, hBound] with n hn hh
      obtain ⟨i,hi⟩ := hh
      exact hn i (Finset.mem_univ i) hi
    obtain ⟨_, hn⟩ := hFalse.exists
    exact hn
  obtain ⟨i, hi⟩ := hFixed
  have hLate (m : ℕ) : ∃ n, m ≤ n ∧ P i n := by
    obtain ⟨n, hn, hm⟩ := (hi.and_eventually (eventually_ge_atTop m)).exists
    exact ⟨n,hm,hn⟩
  obtain ⟨τ₀, hτ₀, hPair⟩ := choose_strict_native_times (fun _ n => P i n) (fun _ => hLate)
  let Z := fun n => (oldRadius i (τ₀ n))⁻¹ • (newCenter (τ₀ n)-oldCenter i (τ₀ n))
  let L := fun n => newRadius (τ₀ n) / oldRadius i (τ₀ n)
  let K := Metric.closedBall (0 : E4) C ×ˢ Icc (1/C) C
  have hK : IsCompact K := (isCompact_closedBall (0 : E4) C).prod isCompact_Icc
  have hIn (n : ℕ) : (Z n,L n) ∈ K := by
    have hOld' := hOld i (τ₀ n)
    have hNew' := hNew (τ₀ n)
    have hh := hPair n
    refine ⟨?_, ?_, hh.2.1⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖Z n‖ = dist (oldCenter i (τ₀ n)) (newCenter (τ₀ n)) / oldRadius i (τ₀ n) := by
          dsimp only [Z]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hOld'.le), dist_comm,
            dist_eq_norm, div_eq_mul_inv, mul_comm]
        _ ≤ C := hh.2.2.1
    · apply (div_le_div_iff₀ hC hOld').2
      simpa [mul_comm] using (div_le_iff₀ hNew').mp hh.1
  obtain ⟨w, hw, κ, hκ, hConv⟩ := hK.tendsto_subseq hIn
  let τ := τ₀ ∘ κ
  let z := fun n => (oldRadius i (τ n))⁻¹ • (newCenter (τ n) - oldCenter i (τ n))
  let r := fun n => newRadius (τ n) / oldRadius i (τ n)
  have hz : Tendsto z atTop (𝓝 w.1) := continuous_fst.continuousAt.tendsto.comp hConv
  have hr : Tendsto r atTop (𝓝 w.2) := continuous_snd.continuousAt.tendsto.comp hConv
  have hn : ‖w.1‖ ≤ C := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw.1
  have hp : 0 < w.2 := (div_pos zero_lt_one hC).trans_le hw.2.1
  refine ⟨i,τ,w.1,w.2,hτ₀.comp hκ,⟨hp,hw.2.1,hw.2.2,hn⟩,hz,hr,
    actual_affine_maps_converge_uniformly_on_each_native_closed_ball z r w.1 w.2 hz hr, ?_⟩
  intro n x
  exact actual_recentered_affine_and_quartic_read
    (oldCenter i (τ n)) (newCenter (τ n)) (oldRadius i (τ n)) (newRadius (τ n))
    (hOld i (τ n)) (stageCutoff (τ n)) x

def ExpectedOriginalCaptureSupportB2800_5 : Prop :=
    ∀ (ν N U : ℕ) (basePoint : E4) (axis : Fin N → Bool)
    (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
    (physical : Fin U → Fin N) (rep : Fin N → Fin U)
    (upCenter : Fin U → ℕ → E4) (upRadius : Fin U → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin U ≃ Fin U) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (h : FixedActualPuncturedOrbitLiftRows ν basePoint N U axis center radius
      physical rep upCenter upRadius deckIndex),
    FixedActualPuncturedOrbitLiftRows ν basePoint N U axis
      (fun i => center i ∘ τ) (fun i => radius i ∘ τ)
      physical rep (fun i => upCenter i ∘ τ) (fun i => upRadius i ∘ τ) deckIndex

def ExpectedOriginalCaptureSupportB2800_6 : Prop :=
    ∀ (density : ℕ → E4 → ℝ) (sourceIndex σ τ : ℕ → ℕ)
    (center : ℕ → E4) (radius : ℕ → ℝ) (energy : ℝ) (bad : Finset E4)
    (f : E4 → ℝ) (q : ℕ → E4 → ℝ) (hτ : StrictMono τ)
    (h : NativeRoundPuncturedRead.{v} density sourceIndex σ center radius energy bad f q),
    NativeRoundPuncturedRead.{v} density sourceIndex (σ ∘ τ) (center ∘ τ) (radius ∘ τ)
      energy bad f (q ∘ τ)

def ExpectedOriginalCaptureSupportB2800_7 : Prop :=
    ∀ (ν N U V : ℕ) (basePoint : E4)
    (axis : Fin N → Bool) (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
    (physical : Fin U → Fin N) (rep : Fin N → Fin U)
    (upCenter : Fin U → ℕ → E4) (upRadius : Fin U → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin U ≃ Fin U)
    (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ)
    (newPhysical : Fin V → Fin 1) (newRep : Fin 1 → Fin V)
    (newUpCenter : Fin V → ℕ → E4) (newUpRadius : Fin V → ℕ → ℝ)
    (newDeckIndex : DeckGroup ν → Fin V ≃ Fin V)
    (hOld : FixedActualPuncturedOrbitLiftRows ν basePoint N U axis center radius physical rep upCenter upRadius deckIndex)
    (hNew : FixedActualPuncturedOrbitLiftRows ν basePoint 1 V (fun _ => aNew) (fun _ => cNew) (fun _ => rNew)
      newPhysical newRep newUpCenter newUpRadius newDeckIndex)
    (hOldNewUp : ∀ i j, Tendsto (fun n =>
      upRadius i n / newUpRadius j n + newUpRadius j n / upRadius i n +
        dist (upCenter i n) (newUpCenter j n) / upRadius i n) atTop atTop)
    (hNewOldUp : ∀ j i, Tendsto (fun n =>
      newUpRadius j n / upRadius i n + upRadius i n / newUpRadius j n +
        dist (newUpCenter j n) (upCenter i n) / newUpRadius j n) atTop atTop),
    ActualPuncturedAtlasOrbits ν basePoint (N+1) (Fin.lastCases aNew axis)
      (Fin.lastCases cNew center) (Fin.lastCases rNew radius)

def ExpectedOriginalCaptureSupportB2800_8 : Prop :=
    ∀ (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (hz : Tendsto z atTop (𝓝 z₀)) (hr : Tendsto r atTop (𝓝 r₀)),
    ∀ (R ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
        dist (z n + r n • x) (z₀ + r₀ • x) < ε

def ExpectedOriginalCaptureSupportB2800_9 : Prop :=
    ∀ (U : ℕ) (oldCenter : Fin U → ℕ → E4) (oldRadius : Fin U → ℕ → ℝ)
    (newCenter : ℕ → E4) (newRadius : ℕ → ℝ)
    (stageCutoff : ℕ → E4 → ℝ)
    (hOld : ∀ i n, 0 < oldRadius i n) (hNew : ∀ n, 0 < newRadius n)
    (C : ℝ) (hC : 0 < C)
    (hBound : ∀ᶠ n in atTop, ∃ i, ActualNativeComparability C
      (oldCenter i n) (newCenter n) (oldRadius i n) (newRadius n)),
    ∃ (i : Fin U) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ),
      let z := fun n => (oldRadius i (τ n))⁻¹ • (newCenter (τ n) - oldCenter i (τ n))
      let r := fun n => newRadius (τ n) / oldRadius i (τ n)
      let ψ₀ := fun n (x : E4) => oldCenter i (τ n) + oldRadius i (τ n) • x
      let ψ₁ := fun n (x : E4) => newCenter (τ n) + newRadius (τ n) • x
      let q₀ := fun n x => (oldRadius i (τ n))^4 * stageCutoff (τ n) (ψ₀ n x)
      let q₁ := fun n x => (newRadius (τ n))^4 * stageCutoff (τ n) (ψ₁ n x)
      StrictMono τ ∧ (0 < r₀ ∧ 1/C ≤ r₀ ∧ r₀ ≤ C ∧ ‖z₀‖ ≤ C) ∧
      Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
      (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
        dist (z n + r n • x) (z₀ + r₀ • x) < ε) ∧
      (∀ n x, ψ₁ n x = ψ₀ n (z n + r n • x) ∧ q₁ n x = (r n)^4 * q₀ n (z n + r n • x))

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
