import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12JetTarget
import Mathlib.Analysis.Normed.Module.Completion
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

def jetCoefficient (d r n : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) :
    TensorCoefficientHilbert d r n := tensorCoefficientCLM d r n (iteratedFDeriv ℝ n f x)

theorem jetCoefficient_add (d r n : ℕ) (f g : NativeE d → NativeE r)
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    jetCoefficient d r n (f+g) = jetCoefficient d r n f + jetCoefficient d r n g := by
  funext x
  simp only [jetCoefficient, iteratedFDeriv_add hf hg, Pi.add_apply, map_add]

theorem jetCoefficient_smul (d r n : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ n f) (c : ℝ) :
    jetCoefficient d r n (c • f) = c • jetCoefficient d r n f := by
  funext x
  simp only [jetCoefficient, iteratedFDeriv_const_smul_apply hf.contDiffAt, map_smul,
    Pi.smul_apply]

theorem schwartz_order_smooth (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) :
    ContDiff ℝ m (fun x => f x) := by
  have h : ContDiff ℝ ∞ (fun x => f x) := by fun_prop
  exact h.of_le (by simp)

theorem schwartzCoefficient_memLp (d r n : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) : MemLp (jetCoefficient d r n f) 2 volume := by
  have hc : Continuous (jetCoefficient d r n f) :=
    (tensorCoefficientCLM d r n).continuous.comp
      ((schwartz_order_smooth d r n f).continuous_iteratedFDeriv (by rfl))
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  simpa only [jetCoefficient, tensorCoefficient_norm_sq] using
    realSchwartz_tensorEnergy_integrable d r n f

def schwartzJetLinear (d r m : ℕ) :
    SchwartzMap (NativeE d) (NativeE r) →ₗ[ℝ] MatrixJetTarget d r m where
  toFun f n := (schwartzCoefficient_memLp d r n.val f).toLp (jetCoefficient d r n.val f)
  map_add' f g := by
    funext n
    have he : jetCoefficient d r n.val (fun x => (f+g) x) =
        jetCoefficient d r n.val f + jetCoefficient d r n.val g :=
      jetCoefficient_add d r n.val f g (schwartz_order_smooth d r n.val f)
        (schwartz_order_smooth d r n.val g)
    simpa only [he, Pi.add_apply] using (schwartzCoefficient_memLp d r n.val f).toLp_add
      (schwartzCoefficient_memLp d r n.val g)
  map_smul' c f := by
    funext n
    have he : jetCoefficient d r n.val (fun x => (c • f) x) =
        c • jetCoefficient d r n.val f :=
      jetCoefficient_smul d r n.val f (schwartz_order_smooth d r n.val f) c
    simpa only [he, RingHom.id_apply, Pi.smul_apply] using
      (schwartzCoefficient_memLp d r n.val f).toLp_const_smul c

variable (d r s m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)

def matrixCoreJetLinear : SchwartzMap (NativeE d) (NativeE r) →ₗ[ℝ] MatrixJetTarget d s m where
  toFun f := matrixProductJetTarget d r s m K hK P hPK hP f (schwartz_order_smooth d r m f)
  map_add' f g := by
    funext n
    have hf := hP.clm_apply (schwartz_order_smooth d r m f)
    have hg := hP.clm_apply (schwartz_order_smooth d r m g)
    have he : matrixProductCoefficient d r s n.val P (fun x => (f+g) x) =
        matrixProductCoefficient d r s n.val P f + matrixProductCoefficient d r s n.val P g := by
      change jetCoefficient d s n.val (fun x => P x ((f+g) x)) = _
      have hex : (fun x => P x ((f+g) x)) = (fun x => P x (f x)) + (fun x => P x (g x)) := by
        funext x; simp only [SchwartzMap.add_apply, Pi.add_apply, map_add]
      rw [hex]
      exact jetCoefficient_add d s n.val _ _ (hf.of_le (by exact_mod_cast Nat.le_of_lt_succ n.isLt))
        (hg.of_le (by exact_mod_cast Nat.le_of_lt_succ n.isLt))
    simp only [matrixProductJetTarget, Pi.add_apply, Pi.smul_apply, RingHom.id_apply]
    simpa only [he, Pi.add_apply] using
      (matrixProductCoefficient_memLp d r s m K hK P hPK hP f (schwartz_order_smooth d r m f) n).toLp_add
      (matrixProductCoefficient_memLp d r s m K hK P hPK hP g (schwartz_order_smooth d r m g) n)
  map_smul' c f := by
    funext n
    have hf := hP.clm_apply (schwartz_order_smooth d r m f)
    have he : matrixProductCoefficient d r s n.val P (fun x => (c • f) x) =
        c • matrixProductCoefficient d r s n.val P f := by
      change jetCoefficient d s n.val (fun x => P x ((c • f) x)) = _
      have hex : (fun x => P x ((c • f) x)) = c • (fun x => P x (f x)) := by
        funext x; simp only [SchwartzMap.smul_apply, Pi.smul_apply, map_smul]
      rw [hex]
      exact jetCoefficient_smul d s n.val _ (hf.of_le (by exact_mod_cast Nat.le_of_lt_succ n.isLt)) c
    simp only [matrixProductJetTarget, Pi.add_apply, Pi.smul_apply, RingHom.id_apply]
    simpa only [he, RingHom.id_apply, Pi.smul_apply] using
      (matrixProductCoefficient_memLp d r s m K hK P hPK hP f (schwartz_order_smooth d r m f) n).toLp_const_smul c

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.schwartzJetLinear
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixCoreJetLinear
