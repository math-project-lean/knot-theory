import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06OrderedReadback
import KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistributionActual

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal ContDiff
open Set MeasureTheory Filter
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactTestStages NativeMollifiers NativeMollifierApproximation
open KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution

namespace KnotHolonomy.ContractRevision20261125.P003.P033E06CompactStages

private theorem smoothTest_congr_volume_ae
    (dE r : ℕ) (ε : ℝ) (hε : 0 < ε) {u v : NativeE dE → NativeE r}
    (huv : u =ᵐ[volume] v) (x : NativeE dE) :
    smoothTest dE r ε hε u x = smoothTest dE r ε hε v x := by
  unfold smoothTest
  apply integral_congr_ae
  have hmp : MeasurePreserving (fun y : NativeE dE => x - y) volume volume := by
    rw [show (fun y : NativeE dE => x - y) = (fun y => x + y) ∘ Neg.neg from
      funext (fun y => sub_eq_add_neg x y)]
    exact (measurePreserving_add_left (volume : Measure (NativeE dE)) x).comp
      (Measure.measurePreserving_neg (volume : Measure (NativeE dE)))
  have h := huv.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae
  filter_upwards [h] with y hy
  exact congrArg (fun z : NativeE r => mollifier dE ε hε y • z) hy

/-- The stage is exactly the original zero slot of the specified mollifier, not a second approximation. -/
def compactE06Stage (dE r m : ℕ) (J : WeakJetData dE r m)
    (K₀ L : Set (NativeE dE)) (δ : ℝ) (hδ : 0 < δ)
    (hmargin : ∀ x ∉ L, ∀ z ∈ K₀, δ ≤ ‖x-z‖)
    (hsupport : K₀.indicator (fun x => J.slot (zeroJetIndex dE m) x)
      =ᵐ[volume] fun x => J.slot (zeroJetIndex dE m) x) (N : ℕ) :
    NativeCompactTestStages.testStage dE r L := by
  classical
  refine ⟨smoothSlotCandidate dE r m δ hδ J (zeroJetIndex dE m) N,
    smoothSlotCandidate_contDiff dE r m δ hδ J (zeroJetIndex dE m) N, ?_⟩
  intro x hx
  change smoothTest dE r (approximationRadius δ N) (approximationRadius_pos δ hδ N)
    (fun y => J.slot (zeroJetIndex dE m) y) x = 0
  rw [← smoothTest_congr_volume_ae dE r (approximationRadius δ N)
    (approximationRadius_pos δ hδ N) hsupport x]
  exact smoothTest_zero_outside_inflation dE r (approximationRadius δ N)
    (approximationRadius_pos δ hδ N) K₀ _ (fun z hz => indicator_of_notMem hz _) x
    (fun z hz => (approximationRadius_le δ hδ N).trans (hmargin x hx z hz))

theorem compactE06Stage_orderedReadback (dE r m : ℕ) (J : WeakJetData dE r m)
    (K₀ L : Set (NativeE dE)) (δ : ℝ) (hδ : 0 < δ)
    (hmargin : ∀ x ∉ L, ∀ z ∈ K₀, δ ≤ ‖x-z‖)
    (hsupport : K₀.indicator (fun x => J.slot (zeroJetIndex dE m) x)
      =ᵐ[volume] fun x => J.slot (zeroJetIndex dE m) x)
    (N n : ℕ) (hn : n ≤ m) (a : Fin n → Fin dE) (x : NativeE dE) :
    smoothSlotCandidate dE r m δ hδ J ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩ N x =
      iteratedFDeriv ℝ n (compactE06Stage dE r m J K₀ L δ hδ hmargin hsupport N).val x
        (reverseBasisTuple dE n a) :=
  smoothTest_orderedJet_readback dE r m (approximationRadius δ N)
    (approximationRadius_pos δ hδ N) J n hn a x

theorem compactE06Stage_orderedDistributionTest_tendsto (dE r m : ℕ)
    (J : WeakJetData dE r m) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : n ≤ m) (a : Fin n → Fin dE) (φ : compactTests dE r) :
    Tendsto (fun N => weakTestPair dE r
       (slotApproximation dE r m δ hδ J ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩ N) φ)
      atTop (𝓝 ((repeatedDistributionDerivative dE r
        (List.ofFn (fun j : Fin n => EuclideanSpace.basisFun (Fin dE) ℝ (a j)))
        (l2Distribution dE r (J.slot (zeroJetIndex dE m)))).toLinearMap φ)) := by
  simp only [zeroJetIndex, ← c0306_175_orderedSlot_distribution_test dE r m J n hn a φ]
  simp only [weakTestPair_eq_inner]
  exact (slotApproximation_tendsto dE r m δ hδ J ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩).inner
    tendsto_const_nhds

#check compactE06Stage
#check compactE06Stage_orderedReadback
#check compactE06Stage_orderedDistributionTest_tendsto
#print axioms compactE06Stage
#print axioms compactE06Stage_orderedReadback
#print axioms compactE06Stage_orderedDistributionTest_tendsto
end KnotHolonomy.ContractRevision20261125.P003.P033E06CompactStages
