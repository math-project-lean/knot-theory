import P036OriginalCoefficientSmoothing

/-! Literal original deck pullback is continuous in the same finite E03
graph norm. This connects actual deck-averaged smoothing to the E12 matrix
operator, without replacing derivative slots or assuming convergence after
projection. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalDeckGraphSmoothing
open NativeCompactMultipliers NativeWeakJetFaithfulness NativeInvariantSmoothing
open P036OriginalCoefficientSmoothing

/-- The actual Schwartz function precomposed with the literal deck map. -/
def literalDeckCore (r m nu : ℕ) (k : ℤ) (f : SchwartzGraphCore 4 r m) :
    SchwartzGraphCore 4 r m :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (literalDeckEquiv nu k).toContinuousLinearEquiv (schwartzReadout 4 r m f)

@[simp] theorem literalDeckCore_value (r m nu : ℕ) (k : ℤ)
    (f : SchwartzGraphCore 4 r m) (x : NativeE 4) :
    schwartzReadout 4 r m (literalDeckCore r m nu k f) x =
      schwartzReadout 4 r m f
        (KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates nu k x) := rfl

/-- The original coefficient encoder and decoder conjugate E07's actual
higher derivative tensor pullback into the same finite L2 coefficient slot. -/
def literalDeckJetSlot (r n nu : ℕ) (k : ℤ) :
    Lp (TensorCoefficientHilbert 4 r n) 2 (volume : Measure (NativeE 4)) →L[ℝ]
      Lp (TensorCoefficientHilbert 4 r n) 2 (volume : Measure (NativeE 4)) :=
  (ContinuousLinearMap.compLpL 2 volume (tensorCoefficientCLM 4 r n)).comp
    ((literalTensorPullback (NativeE r) n nu k).comp
      (ContinuousLinearMap.compLpL 2 volume (tensorReconstructionCLM 4 r n)))

def literalDeckJetTarget (r m nu : ℕ) (k : ℤ) (u : MatrixJetTarget 4 r m) :
    MatrixJetTarget 4 r m := fun n => literalDeckJetSlot r n nu k (u n)

theorem literalDeckJetTarget_continuous (r m nu : ℕ) (k : ℤ) :
    Continuous (literalDeckJetTarget r m nu k) := by
  apply continuous_pi
  intro n
  exact (literalDeckJetSlot r n nu k).continuous.comp (continuous_apply n)

/-- Readback of the adopted finite graph target to actual classical jets. -/
theorem graphCore_slot_ae (d r m : ℕ) (f : SchwartzGraphCore d r m)
    (n : Fin (m + 1)) :
    (fun x => (completedGraphJets d r m (f : SchwartzGraphCompletion d r m) n :
      NativeE d → TensorCoefficientHilbert d r n) x) =ᵐ[volume]
      fun x => tensorCoefficientCLM d r n
        (iteratedFDeriv ℝ n (schwartzReadout d r m f) x) := by
  rw [completedGraphJets_coe]
  exact (schwartzCoefficient_memLp d r n (schwartzReadout d r m f)).coeFn_toLp

/-- Every transported coefficient slot is the actual derivative of the
literal deck-precomposed function. -/
theorem literalDeckJetSlot_core_ae (r m nu : ℕ) (k : ℤ)
    (f : SchwartzGraphCore 4 r m) (n : Fin (m + 1)) :
    (fun x => (literalDeckJetSlot r n nu k
      (completedGraphJets 4 r m (f : SchwartzGraphCompletion 4 r m) n) :
        NativeE 4 → TensorCoefficientHilbert 4 r n) x) =ᵐ[volume]
      fun x => tensorCoefficientCLM 4 r n
        (iteratedFDeriv ℝ n
          (fun y => schwartzReadout 4 r m f
            (KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates nu k y)) x) := by
  let u := completedGraphJets 4 r m (f : SchwartzGraphCompletion 4 r m) n
  let D := ContinuousLinearMap.compLpL 2 volume (tensorReconstructionCLM 4 r n) u
  let P := literalTensorPullback (NativeE r) n nu k D
  have hD : (D : NativeE 4 → NativeOrdered 4 n (NativeE r)) =ᵐ[volume]
      fun x => iteratedFDeriv ℝ n (schwartzReadout 4 r m f) x := by
    filter_upwards [(tensorReconstructionCLM 4 r n).coeFn_compLpL u,
      graphCore_slot_ae 4 r m f n] with x hDx hx
    rw [hDx, hx, tensorReconstruction_coefficients]
  have hDc := hD.comp_tendsto
    (literalDeck_measurePreserving nu k).quasiMeasurePreserving.tendsto_ae
  filter_upwards [(tensorCoefficientCLM 4 r n).coeFn_compLpL P,
    literalTensorPullback_readout (NativeE r) n nu k D, hDc] with x hPx hx hDx
  change (ContinuousLinearMap.compLpL 2 volume (tensorCoefficientCLM 4 r n) P :
    NativeE 4 → TensorCoefficientHilbert 4 r n) x = _
  dsimp only [Function.comp_apply] at hDx
  rw [hPx, hx, hDx,
    literalDeck_iteratedFDeriv (NativeE r) nu k (schwartzReadout 4 r m f)
      ((schwartzReadout 4 r m f).smooth ⊤) n x]
  rfl

theorem completedGraphJets_literalDeckCore (r m nu : ℕ) (k : ℤ)
    (f : SchwartzGraphCore 4 r m) :
    completedGraphJets 4 r m
        (literalDeckCore r m nu k f : SchwartzGraphCompletion 4 r m) =
      literalDeckJetTarget r m nu k
        (completedGraphJets 4 r m (f : SchwartzGraphCompletion 4 r m)) := by
  funext n
  apply Lp.ext
  have hleft := graphCore_slot_ae 4 r m (literalDeckCore r m nu k f) n
  have hright := literalDeckJetSlot_core_ae r m nu k f n
  have hv : (schwartzReadout 4 r m (literalDeckCore r m nu k f) : NativeE 4 → NativeE r) =
      fun y => schwartzReadout 4 r m f
        (KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates nu k y) :=
    funext (literalDeckCore_value r m nu k f)
  rw [hv] at hleft
  exact hleft.trans hright.symm

/-- Deck pullback preserves convergence in the original finite graph norm.
The proof uses the actual graph isometry and the exact classical readback. -/
theorem literalDeckCore_tendsto (r m nu : ℕ) (k : ℤ)
    (f : ℕ → SchwartzGraphCore 4 r m) (g : SchwartzGraphCore 4 r m)
    (h : Tendsto (fun j => (f j : SchwartzGraphCompletion 4 r m)) atTop
      (𝓝 (g : SchwartzGraphCompletion 4 r m))) :
    Tendsto (fun j => (literalDeckCore r m nu k (f j) : SchwartzGraphCompletion 4 r m))
      atTop (𝓝 (literalDeckCore r m nu k g : SchwartzGraphCompletion 4 r m)) := by
  have ht := ((literalDeckJetTarget_continuous r m nu k).comp
    (completedGraphJets 4 r m).continuous).tendsto (g : SchwartzGraphCompletion 4 r m) |>.comp h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hn := (ht.sub (tendsto_const_nhds (x := literalDeckJetTarget r m nu k
    (completedGraphJets 4 r m (g : SchwartzGraphCompletion 4 r m))))).norm
  have hn0 : Tendsto (fun j => ‖literalDeckJetTarget r m nu k
      (completedGraphJets 4 r m (f j : SchwartzGraphCompletion 4 r m)) -
      literalDeckJetTarget r m nu k
        (completedGraphJets 4 r m (g : SchwartzGraphCompletion 4 r m))‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using hn
  convert hn0 using 1
  funext j
  rw [← completedGraphJets_norm, map_sub,
    completedGraphJets_literalDeckCore, completedGraphJets_literalDeckCore]

/-- The same actual E03 diagonal converges after literal deck transport and
then any fixed compact smooth matrix, in every finite derivative slot. -/
theorem compactDiagonal_deck_matrix_tendsto (r s m nu : ℕ) (k : ℤ)
    (f : NativeE 4 → NativeE r) (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f)
    (K : Set (NativeE 4)) (hK : IsCompact K)
    (P : NativeE 4 → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ (m : ℕ∞) P) :
    Tendsto
      (fun j => completedMatrixCLM 4 r s m K hK P hPK hP
        (literalDeckCore r m nu k (compactDiagonal 4 r m f hf hfK j) :
          SchwartzGraphCompletion 4 r m)) atTop
      (𝓝 (completedMatrixCLM 4 r s m K hK P hPK hP
        (literalDeckCore r m nu k (compactGraphCore 4 r m f hf hfK) :
          SchwartzGraphCompletion 4 r m))) :=
  (completedMatrixCLM 4 r s m K hK P hPK hP).continuous.tendsto _ |>.comp
    (literalDeckCore_tendsto r m nu k _ _ (compactDiagonal_tendsto 4 r m f hf hfK))

#print axioms literalDeckJetSlot_core_ae
#print axioms literalDeckCore_tendsto
#print axioms compactDiagonal_deck_matrix_tendsto
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalDeckGraphSmoothing
