import FourierCompletionEnergy

/-! Every actual ordered weak slot through order m of the original H^(m+1)
completion has the literal scalar H^1 Fourier factor.  This builds the
bounded factor from the original E10 weak equations, with no new carrier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.FourierWeakJetCharacterization P038.FourierCompletionEnergy
namespace P038.RellichOriginalWeightedSlot

def liftIndex {d m : ℕ} (a : JetIndex d m) : JetIndex d (m+1) :=
  ⟨⟨a.1.val,a.1.isLt.trans (Nat.lt_succ_self (m+1))⟩,a.2⟩

def nextIndex {d m : ℕ} (a : JetIndex d m) (j : Fin d) : JetIndex d (m+1) :=
  ⟨⟨a.1.val+1,Nat.succ_lt_succ a.1.isLt⟩,Fin.snoc a.2 j⟩

def firstJetSlot {d r m : ℕ} (J : WeakJetData d r (m+1)) (a : JetIndex d m)
    (b : JetIndex d 1) : ChartL2 d r :=
  (Fin.cases (motive := fun k : Fin 2 => (Fin k.val → Fin d) → ChartL2 d r)
    (fun _ : Fin 0 → Fin d => J.slot (liftIndex a))
    (fun k => fun w : Fin (k.val+1) → Fin d => J.slot (nextIndex a (w ⟨0,Nat.zero_lt_succ _⟩))) b.1) b.2

def firstJet {d r m : ℕ} (J : WeakJetData d r (m+1)) (a : JetIndex d m) : WeakJetData d r 1 where
  slot := firstJetSlot J a
  weak_step := by
    intro k w j φ
    have hk : k = 0 := Fin.eq_zero k
    subst k
    change Fin 0 → Fin d at w
    have hw : w = (Fin.elim0 : Fin 0 → Fin d) := Subsingleton.elim _ _
    subst w
    change weakTestPair d r (J.slot (nextIndex a j)) φ =
      -weakTestPair d r (J.slot (liftIndex a))
        (NativeMollifiers.directionalCompactTest d r (EuclideanSpace.basisFun (Fin d) ℝ j) φ)
    exact J.weak_step ⟨a.1.val,a.1.isLt⟩ a.2 j φ

@[simp] theorem firstJet_zero {d r m : ℕ} (J : WeakJetData d r (m+1)) (a : JetIndex d m) :
    (firstJet J a).slot (zeroJetIndex d 1) = J.slot (liftIndex a) := rfl

theorem firstJet_slot_original {d r m : ℕ} (J : WeakJetData d r (m+1)) (a : JetIndex d m)
    (b : JetIndex d 1) : ∃ c : JetIndex d (m+1), (firstJet J a).slot b = J.slot c := by
  rcases b with ⟨k,w⟩
  refine Fin.cases ?_ (fun k => ?_) k w
  · intro w
    exact ⟨liftIndex a,rfl⟩
  · intro w
    exact ⟨nextIndex a (w ⟨0,Nat.zero_lt_succ _⟩),rfl⟩

theorem firstJet_energy_le {d r m : ℕ} (J : WeakJetData d r (m+1)) (a : JetIndex d m) :
    jetEnergy (firstJet J a) ≤ (Fintype.card (JetIndex d 1) : ℝ) * jetEnergy J := by
  unfold jetEnergy
  calc
    _ ≤ ∑ b : JetIndex d 1, ∑ c : JetIndex d (m+1), ‖J.slot c‖^2 := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨c,hc⟩ := firstJet_slot_original J a b
      rw [hc]
      exact Finset.single_le_sum (fun b _ => sq_nonneg ‖J.slot b‖) (Finset.mem_univ c)
    _ = _ := by simp

def weightedSlotRaw {d r m : ℕ} (a : JetIndex d m) (j : Fin r)
    (u : SchwartzGraphCompletion d r (m+1)) : ScalarSpectrum d :=
  (original_forward (firstJet (completedWeakJet d r (m+1) u) a) j).toLp
    (weightedCoordinate 1 (completedWeakSlot d r (m+1) (liftIndex a) u) j)

theorem weightedSlot_ae {d r m : ℕ} (a : JetIndex d m) (j : Fin r)
    (u : SchwartzGraphCompletion d r (m+1)) :
    (fun ξ => weightedSlotRaw a j u ξ) =ᵐ[volume]
      weightedCoordinate 1 (completedWeakSlot d r (m+1) (liftIndex a) u) j :=
  (original_forward (firstJet (completedWeakJet d r (m+1) u) a) j).coeFn_toLp

def slotFactorConstant (d m : ℕ) : ℝ :=
  Real.sqrt (2 * (Fintype.card (JetIndex d 1) : ℝ) * (m+2 : ℕ))

theorem weightedSlot_bound {d r m : ℕ} (a : JetIndex d m) (j : Fin r)
    (u : SchwartzGraphCompletion d r (m+1)) :
    ‖weightedSlotRaw a j u‖ ≤ slotFactorConstant d m * ‖u‖ := by
  let J := completedWeakJet d r (m+1) u
  have hsingle : ‖weightedSlotRaw a j u‖^2 ≤ fourierEnergy (toFourier (firstJet J a)) := by
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖((original_forward (firstJet J a)) k).toLp _‖) (Finset.mem_univ j)
  have hFourier := (original_energy_bounds (firstJet J a)).1
  have hFirst := firstJet_energy_le J a
  have hAll := (completedWeakJet_energy_bounds d r (m+1) u).2
  change jetEnergy J ≤ ((m+1)+1 : ℕ) * ‖u‖^2 at hAll
  have hcount : 0 ≤ (Fintype.card (JetIndex d 1) : ℝ) := Nat.cast_nonneg _
  have hbound := mul_le_mul_of_nonneg_left hAll hcount
  have hlow : lowerConstant 1 = (1/2 : ℝ) := by norm_num [lowerConstant]
  rw [hlow] at hFourier
  have hC : (slotFactorConstant d m)^2 = 2 * (Fintype.card (JetIndex d 1) : ℝ) * (m+2 : ℕ) := by
    apply Real.sq_sqrt
    positivity
  have hp : 0 ≤ slotFactorConstant d m * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hp).mp
  rw [mul_pow,hC]
  nlinarith

theorem weightedSlot_add {d r m : ℕ} (a : JetIndex d m) (j : Fin r)
    (u v : SchwartzGraphCompletion d r (m+1)) :
    weightedSlotRaw a j (u+v) = weightedSlotRaw a j u + weightedSlotRaw a j v := by
  have hF : coordinateFourier j (completedWeakSlot d r (m+1) (liftIndex a) (u+v)) =
      coordinateFourier j (completedWeakSlot d r (m+1) (liftIndex a) u) +
        coordinateFourier j (completedWeakSlot d r (m+1) (liftIndex a) v) := by
    simp only [map_add,coordinateFourier]
  apply Lp.ext
  filter_upwards [weightedSlot_ae a j (u+v),weightedSlot_ae a j u,weightedSlot_ae a j v,
    Lp.coeFn_add (weightedSlotRaw a j u) (weightedSlotRaw a j v),
    Lp.coeFn_add (coordinateFourier j (completedWeakSlot d r (m+1) (liftIndex a) u))
      (coordinateFourier j (completedWeakSlot d r (m+1) (liftIndex a) v))] with ξ hUV hU hV hAdd hFAdd
  simp only [weightedCoordinate] at hUV hU hV
  simp only [Pi.add_apply] at hAdd hFAdd
  rw [hUV,hAdd,hU,hV,hF,hFAdd,mul_add]

theorem weightedSlot_smul {d r m : ℕ} (a : JetIndex d m) (j : Fin r) (c : ℝ)
    (u : SchwartzGraphCompletion d r (m+1)) : weightedSlotRaw a j (c • u) = c • weightedSlotRaw a j u := by
  have hF : coordinateFourier j (completedWeakSlot d r (m+1) (liftIndex a) (c • u)) =
      c • coordinateFourier j (completedWeakSlot d r (m+1) (liftIndex a) u) := by
    simp only [coordinateFourier,map_smul]
    exact (Lp.fourierTransformₗᵢ (NativeE d) ℂ).toLinearEquiv.toLinearMap.map_smul_of_tower c _
  apply Lp.ext
  filter_upwards [weightedSlot_ae a j (c • u),weightedSlot_ae a j u,
    Lp.coeFn_smul c (weightedSlotRaw a j u),
    Lp.coeFn_smul c (coordinateFourier j (completedWeakSlot d r (m+1) (liftIndex a) u))] with ξ hCU hU hSm hFSm
  simp only [weightedCoordinate] at hCU hU
  simp only [Pi.smul_apply] at hSm hFSm
  rw [hCU,hSm,hU,hF,hFSm,mul_smul_comm]

def weightedSlotLinear {d r m : ℕ} (a : JetIndex d m) (j : Fin r) :
    SchwartzGraphCompletion d r (m+1) →ₗ[ℝ] ScalarSpectrum d where
  toFun := weightedSlotRaw a j
  map_add' := weightedSlot_add a j
  map_smul' := weightedSlot_smul a j

def weightedSlotCLM {d r m : ℕ} (a : JetIndex d m) (j : Fin r) :
    SchwartzGraphCompletion d r (m+1) →L[ℝ] ScalarSpectrum d :=
  (weightedSlotLinear a j).mkContinuous (slotFactorConstant d m) (weightedSlot_bound a j)

#print axioms firstJet
#print axioms weightedSlotCLM
end P038.RellichOriginalWeightedSlot
