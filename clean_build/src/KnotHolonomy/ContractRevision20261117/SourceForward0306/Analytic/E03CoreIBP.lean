import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12CoreExtension
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeMollifiers NativeMollifierApproximation NativeCompactTestStages
open NativeCompactMultipliers

theorem weakTestPair_schwartz_readback (d r : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) (φ : compactTests d r) :
    weakTestPair d r (f.toLp 2 volume) φ = ∫x, inner ℝ (f x) (φ.val x) := by
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  change inner ℝ ((f.toLp 2 volume) x) (φ.val x) = _
  rw [hx]

theorem schwartz_lineDeriv_weak (d r : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) (v : NativeE d) (φ : compactTests d r) :
    weakTestPair d r ((LineDeriv.lineDerivOp v f).toLp 2 volume) φ =
      -weakTestPair d r (f.toLp 2 volume) (directionalCompactTest d r v φ) := by
  rw [weakTestPair_schwartz_readback, weakTestPair_schwartz_readback]
  have hf : ContDiff ℝ ∞ (fun x => f x) := by fun_prop
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
    smooth_compact_directional_ibp d r f hf v φ

/-- Literal weak slot order: appending j takes the j derivative last. -/
def weakSchwartzSlot (d r : ℕ) : (n : ℕ) → (Fin n → Fin d) →
    SchwartzMap (NativeE d) (NativeE r) → SchwartzMap (NativeE d) (NativeE r)
  | 0, _, f => f
  | n+1, a, f => LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ (a (Fin.last n)))
      (weakSchwartzSlot d r n (Fin.init a) f)

theorem weakSchwartzSlot_snoc (d r n : ℕ) (a : Fin n → Fin d) (j : Fin d)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    weakSchwartzSlot d r (n+1) (Fin.snoc a j) f =
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ j) (weakSchwartzSlot d r n a f) := by
  simp [weakSchwartzSlot]

/-- Actual original weak-jet object from real Schwartz core derivatives.
All weak equations are consequences of the actual compact-test IBP. -/
def schwartzWeakJet (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) : WeakJetData d r m where
  slot a := (weakSchwartzSlot d r a.1.val a.2 f).toLp 2 volume
  weak_step n a j φ := by
    change weakTestPair d r ((weakSchwartzSlot d r (n.val+1) (Fin.snoc a j) f).toLp 2 volume) φ = _
    rw [weakSchwartzSlot_snoc]
    exact schwartz_lineDeriv_weak d r _ _ φ

theorem schwartzWeakJet_zero (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) :
    (schwartzWeakJet d r m f).slot (zeroJetIndex d m) = f.toLp 2 volume := rfl

/-- SAME E12 core, now read back into the previously defined weak-jet object;
not a new unrelated Hilbert carrier and not a native-global identification. -/
def graphCoreWeakJet (d r m : ℕ) (f : SchwartzGraphCore d r m) : WeakJetData d r m :=
  schwartzWeakJet d r m (schwartzReadout d r m f)

theorem graphCoreWeakJet_zero (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    (graphCoreWeakJet d r m f).slot (zeroJetIndex d m) =
      (schwartzReadout d r m f).toLp 2 volume := rfl

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.schwartz_lineDeriv_weak
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.schwartzWeakJet
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.graphCoreWeakJet_zero
