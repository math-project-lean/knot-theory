import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03CompletedWeakJet
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers NativeMollifiers NativeCompactTestStages

theorem differentiable_compact_directional_ibp (d r : ℕ) (f : NativeE d → NativeE r)
    (hc : Continuous f) (hf : Differentiable ℝ f) (v : NativeE d)
    (hd : Continuous (fun x => fderiv ℝ f x v)) (φ : compactTests d r) :
    (∫x, inner ℝ (fderiv ℝ f x v) (φ.val x)) =
      -(∫x, inner ℝ (f x) ((directionalCompactTest d r v φ).val x)) := by
  have hi1 := continuous_compact_inner_integrable d r _ hd φ
  have hi2 := continuous_compact_inner_integrable d r f hc (directionalCompactTest d r v φ)
  have hi0 := continuous_compact_inner_integrable d r f hc φ
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := f) (g := φ.val) (v := v) hi1 hi2 hi0
    (fun x _ => hf x) (fun x _ => φ.property.1.differentiable (by simp) x)
  change (∫x, inner ℝ (f x) (fderiv ℝ φ.val x v)) =
    -(∫x, inner ℝ (fderiv ℝ f x v) (φ.val x)) at h
  change (∫x, inner ℝ (fderiv ℝ f x v) (φ.val x)) =
    -(∫x, inner ℝ (f x) (fderiv ℝ φ.val x v))
  linarith

def finiteWeakCoefficient (d r n : ℕ) (f : NativeE d → NativeE r)
    (a : Fin n → Fin d) (x : NativeE d) : NativeE r :=
  iteratedFDeriv ℝ n f x (reverseBasisTuple d n a)

theorem finiteWeakCoefficient_continuous (d r m n : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ m f) (hn : n ≤ m) (a : Fin n → Fin d) :
    Continuous (finiteWeakCoefficient d r n f a) :=
  (NativeFiniteJets.orderedEvaluation (V := NativeE r) (reverseBasisTuple d n a)).continuous.comp
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hn))

theorem finiteWeakCoefficient_differentiable (d r m n : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ m f) (hn : n < m) (a : Fin n → Fin d) :
    Differentiable ℝ (finiteWeakCoefficient d r n f a) := by
  have hT : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast hn)
  exact (NativeFiniteJets.orderedEvaluation (V := NativeE r) (reverseBasisTuple d n a)).differentiable.comp hT

theorem finiteWeakCoefficient_step (d r m n : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ m f) (hn : n < m) (a : Fin n → Fin d) (j : Fin d) (x : NativeE d) :
    fderiv ℝ (finiteWeakCoefficient d r n f a) x (EuclideanSpace.basisFun (Fin d) ℝ j) =
      finiteWeakCoefficient d r (n+1) f (Fin.snoc a j) x := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    (hf.differentiable_iteratedFDeriv (by exact_mod_cast hn)) x
  unfold finiteWeakCoefficient
  rw [NativeFiniteJets.fderiv_orderedEvaluation _ x _ hd,
    reverseBasisTuple_snoc, iteratedFDeriv_succ_apply_left]
  rfl

theorem finiteWeakCoefficient_ibp (d r m n : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ m f) (hn : n < m) (a : Fin n → Fin d) (j : Fin d)
    (φ : compactTests d r) :
    (∫x, inner ℝ (finiteWeakCoefficient d r (n+1) f (Fin.snoc a j) x) (φ.val x)) =
      -(∫x, inner ℝ (finiteWeakCoefficient d r n f a x)
        ((directionalCompactTest d r (EuclideanSpace.basisFun (Fin d) ℝ j) φ).val x)) := by
  have he : (fun x => fderiv ℝ (finiteWeakCoefficient d r n f a) x
      (EuclideanSpace.basisFun (Fin d) ℝ j)) =
        finiteWeakCoefficient d r (n+1) f (Fin.snoc a j) :=
    funext (finiteWeakCoefficient_step d r m n f hf hn a j)
  have hc := finiteWeakCoefficient_continuous d r m n f hf hn.le a
  have hd := finiteWeakCoefficient_differentiable d r m n f hf hn a
  have hnext := finiteWeakCoefficient_continuous d r m (n+1) f hf hn (Fin.snoc a j)
  have hdir : Continuous (fun x => fderiv ℝ (finiteWeakCoefficient d r n f a) x
      (EuclideanSpace.basisFun (Fin d) ℝ j)) := he.symm ▸ hnext
  simpa only [finiteWeakCoefficient_step d r m n f hf hn a j] using differentiable_compact_directional_ibp d r _ hc hd _ hdir φ

theorem finiteCompactCoefficient_memLp (d r m n : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ m f) (hK : HasCompactSupport f) (hn : n ≤ m) (a : Fin n → Fin d) :
    MemLp (finiteWeakCoefficient d r n f a) 2 volume := by
  have hc := hf.continuous_iteratedFDeriv (by exact_mod_cast hn)
  have hs : HasCompactSupport (iteratedFDeriv ℝ n f) :=
    hK.of_isClosed_subset isClosed_closure (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n)
  have hm : MemLp (iteratedFDeriv ℝ n f) 2 volume := hc.memLp_of_hasCompactSupport hs
  exact (NativeFiniteJets.orderedEvaluation (V := NativeE r) (reverseBasisTuple d n a)).comp_memLp' hm

theorem weakTestPair_toLp_readback (d r : ℕ) (f : NativeE d → NativeE r)
    (hf : MemLp f 2 volume) (φ : compactTests d r) :
    weakTestPair d r (hf.toLp f) φ = ∫x, inner ℝ (f x) (φ.val x) := by
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  change inner ℝ ((hf.toLp f) x) (φ.val x) = _
  rw [hx]

/-- Compact C^m alone suffices: no C-infinity hypothesis on f is used. -/
def finiteCompactWeakJet (d r m : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ m f) (hK : HasCompactSupport f) : WeakJetData d r m where
  slot a := (finiteCompactCoefficient_memLp d r m a.1.val f hf hK
    (Nat.le_of_lt_succ a.1.isLt) a.2).toLp (finiteWeakCoefficient d r a.1.val f a.2)
  weak_step n a j φ := by
    rw [weakTestPair_toLp_readback, weakTestPair_toLp_readback]
    exact finiteWeakCoefficient_ibp d r m n.val f hf n.isLt a j φ

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.finiteWeakCoefficient_ibp
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.finiteCompactCoefficient_memLp
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.finiteCompactWeakJet
