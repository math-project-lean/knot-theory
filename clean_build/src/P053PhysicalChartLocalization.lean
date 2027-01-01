import P053E27Family

/-! Same-order physical/chart maps extend one literal core adjointness
identity to every signed order, with the original negative dual norms. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function MeasureTheory
open scoped Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeSobolevCompletion NativeEuclideanL2 NativeCompactMultipliers
open P038.SignedFourier
namespace P053.PhysicalChartLocalization
variable {D : Type*} [AddCommGroup D] [Module ℝ D] {d r : ℕ}
  (F : ℕ → PreInnerProductSpace.Core ℝ D)
  (down : ∀ m, completedCore (F m) →L[ℝ] completedCore (F 0))
  (hdown : ∀ m a, down m (coreInsertion (F m) a) = coreInsertion (F 0) a)
  (L : ∀ m, completedCore (F m) →L[ℝ] SchwartzGraphCompletion d r m)
  (R : ∀ m, SchwartzGraphCompletion d r m →L[ℝ] completedCore (F m))
  (test : D → P046.SignedTests.Test d r) (packet : P046.SignedTests.Test d r → D)
  (hL : ∀ m a, L m (coreInsertion (F m) a) =
    P046.SignedTests.insertion d r (m : ℤ) (test a))
  (hR : ∀ m f, R m (P046.SignedTests.insertion d r (m : ℤ) f) = coreInsertion (F m) (packet f))
  (hpair : ∀ a f, (F 0).inner a (packet f) = inner ℝ ((test a).toLp 2 volume) (f.toLp 2 volume))
local instance : InnerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance : InnerProductSpace ℝ (NativeFiniteFourier.realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) _ _ _
    (NativeFiniteFourier.realSpectrum d r)

def localize : (s : ℤ) → PhysicalSigned.Carrier F s →L[ℝ] Chart d r s
  | .ofNat m => L m
  | .negSucc m => PhysicalDualAssembly.pullback (R (m+1))

def reconstruct : (s : ℤ) → Chart d r s →L[ℝ] PhysicalSigned.Carrier F s
  | .ofNat m => R m
  | .negSucc m => PhysicalDualAssembly.pullback (L (m+1))

include hdown hL hR hpair in
 theorem localization_duality (s : ℤ) (u : PhysicalSigned.Carrier F s) (f : P046.SignedTests.Test d r) :
    P046.SignedTests.distribution d r s (localize F L R s u) f =
      PhysicalSigned.distribution F down s u (packet f) := by
  cases s with
  | ofNat m =>
      apply DenseRange.induction_on (coreInsertion_denseRange (F m))
        (p := fun v => P046.SignedTests.distribution d r (m : ℤ) (L m v) f =
          PhysicalSigned.distribution F down (m : ℤ) v (packet f)) u
      · exact isClosed_eq
          (((coordinates d r (m : ℤ)).continuous.comp (L m).continuous).inner continuous_const)
          ((down m).continuous.inner continuous_const)
      · intro a
        rw [hL,P046.SignedTests.insertion_distribution_original,
          PhysicalSigned.positive_core_distribution F down hdown]
        exact (hpair a f).symm
  | negSucc m =>
      rw [P046.SignedTests.negative_distribution_original]
      change (show StrongDual ℝ (completedCore (F (m+1))) from u)
        (R (m+1) ((show SchwartzGraphCore d r (m+1) from f) : SchwartzGraphCompletion d r (m+1))) = _
      rw [← P046.SignedTests.insertion_positive d r (m+1),hR]
      rfl

include hdown hL hR hpair in
 theorem reconstruction_duality (s : ℤ) (u : Chart d r s) (a : D) :
    PhysicalSigned.distribution F down s (reconstruct F L R s u) a =
      P046.SignedTests.distribution d r s u (test a) := by
  cases s with
  | ofNat m =>
      apply DenseRange.induction_on (P046.SignedTests.insertion_dense d r (m : ℤ))
        (p := fun v => PhysicalSigned.distribution F down (m : ℤ) (R m v) a =
          P046.SignedTests.distribution d r (m : ℤ) v (test a)) u
      · exact isClosed_eq
          (((down m).continuous.comp (R m).continuous).inner continuous_const)
          ((coordinates d r (m : ℤ)).continuous.inner continuous_const)
      · intro f
        rw [hR,PhysicalSigned.positive_core_distribution F down hdown,
          P046.SignedTests.insertion_distribution_original]
        calc
          _ = inner ℝ (coreInsertion (F 0) (packet f)) (coreInsertion (F 0) a) :=
            (coreInsertion_inner (F 0) (packet f) a).symm
          _ = (F 0).inner a (packet f) := (real_inner_comm _ _).trans
            (coreInsertion_inner (F 0) a (packet f))
          _ = _ := (hpair a f).trans (real_inner_comm _ _)
  | negSucc m =>
      rw [P046.SignedTests.negative_distribution_original]
      change (show StrongDual ℝ (SchwartzGraphCompletion d r (m+1)) from u)
        (L (m+1) (coreInsertion (F (m+1)) a)) = _
      rw [hL,P046.SignedTests.insertion_positive]

#print axioms localization_duality
#print axioms reconstruction_duality
end P053.PhysicalChartLocalization
