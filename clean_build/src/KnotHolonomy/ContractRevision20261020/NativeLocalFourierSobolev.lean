import KnotHolonomy.ContractRevision20261020.NativeRealL2DistributionAlgebra
import KnotHolonomy.ContractRevision20261020.NativeFourierSobolevDerivativeAdmission
import KnotHolonomy.ContractRevision20261020.NativeLocalSobolevFour

/-! Local Fourier Sobolev regularity of the actual scalar coefficient,
defined by every genuine compact smooth cutoff inside its original open
domain. Algebra and smooth coefficient multiplication are proved for the
same function. This is an intermediate analytic property, not a replacement
for the original covariant weak-jet relation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open NativeFourierRegularity

variable {n : ℕ}

/-- Every actual compact cutoff of this same locally L² function belongs
to the indicated genuine Fourier Sobolev space. The quantification over
the L² proof only records proof independence of the canonical embedding. -/
def nativeLocalFourierSobolev (U : Set (Model n)) (f : Model n → ℝ) (s : ℝ) : Prop :=
  LocallyL2 U f ∧
    ∀ (psi : Model n → ℝ), ContDiff ℝ ∞ psi → HasCompactSupport psi →
      tsupport psi ⊆ U → ∀ hLp : MemLp (fun z => psi z*f z) 2 volume,
      MemSobolev s 2 (nativeRealL2Distribution (fun z => psi z*f z) hLp)

theorem nativeLocalFourierSobolev_cutoff_memLp
    {U : Set (Model n)} {f : Model n → ℝ} {s : ℝ}
    (hf : nativeLocalFourierSobolev U f s)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hcompact : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) :
    MemLp (fun z => psi z*f z) 2 volume :=
  nativeLocallyL2_compact_mul_memLp U f psi hf.1 (tsupport psi) hcompact hsub
    hpsi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)

/-- Order zero follows from the actual local L² relation alone. -/
theorem nativeLocalFourierSobolev_order_zero
    (U : Set (Model n)) (f : Model n → ℝ) (hf : LocallyL2 U f) :
    nativeLocalFourierSobolev U f 0 := by
  refine ⟨hf,?_⟩
  intro psi hpsi hcompact hsub hLp
  have hc : MemLp (fun z => ((psi z*f z : ℝ) : ℂ)) 2 volume := hLp.ofReal
  exact memSobolev_zero_iff.mpr ⟨hc.toLp (fun z => ((psi z*f z : ℝ) : ℂ)),rfl⟩

theorem nativeLocalFourierSobolev_zero (U : Set (Model n)) (s : ℝ) :
    nativeLocalFourierSobolev U 0 s := by
  refine ⟨fun C hC hCU => MemLp.zero,?_⟩
  intro psi hpsi hcompact hsub hLp
  have h0 : MemLp (0 : Model n → ℝ) 2 volume := MemLp.zero
  have hd := nativeRealL2Distribution_ae_congr
    (fun z => psi z*(0 : Model n → ℝ) z) 0 hLp h0
    (Eventually.of_forall (fun z => by simp))
  rw [hd,nativeRealL2Distribution_zero h0]
  exact memSobolev_fun_zero (Model n) ℂ s 2

theorem nativeLocalFourierSobolev_add
    {U : Set (Model n)} {f g : Model n → ℝ} {s : ℝ}
    (hf : nativeLocalFourierSobolev U f s)
    (hg : nativeLocalFourierSobolev U g s) :
    nativeLocalFourierSobolev U (f+g) s := by
  refine ⟨fun C hC hCU => (hf.1 C hC hCU).add (hg.1 C hC hCU),?_⟩
  intro psi hpsi hcompact hsub hLp
  have h1 := nativeLocalFourierSobolev_cutoff_memLp hf psi hpsi hcompact hsub
  have h2 := nativeLocalFourierSobolev_cutoff_memLp hg psi hpsi hcompact hsub
  have hd := nativeRealL2Distribution_ae_congr
    (fun z => psi z*(f+g) z)
    ((fun z => psi z*f z)+(fun z => psi z*g z)) hLp (h1.add h2)
    (Eventually.of_forall (fun z => by simp only [Pi.add_apply,mul_add]))
  rw [hd,nativeRealL2Distribution_add (fun z => psi z*f z) (fun z => psi z*g z) h1 h2]
  exact (hf.2 psi hpsi hcompact hsub h1).add (hg.2 psi hpsi hcompact hsub h2)

theorem nativeLocalFourierSobolev_neg
    {U : Set (Model n)} {f : Model n → ℝ} {s : ℝ}
    (hf : nativeLocalFourierSobolev U f s) :
    nativeLocalFourierSobolev U (-f) s := by
  refine ⟨fun C hC hCU => (hf.1 C hC hCU).neg,?_⟩
  intro psi hpsi hcompact hsub hLp
  have h1 := nativeLocalFourierSobolev_cutoff_memLp hf psi hpsi hcompact hsub
  have hd := nativeRealL2Distribution_ae_congr
    (fun z => psi z*(-f) z) (-(fun z => psi z*f z)) hLp h1.neg
    (Eventually.of_forall (fun z => by simp only [Pi.neg_apply,mul_neg]))
  rw [hd,nativeRealL2Distribution_neg (fun z => psi z*f z) h1]
  exact (hf.2 psi hpsi hcompact hsub h1).neg

theorem nativeLocalFourierSobolev_sub
    {U : Set (Model n)} {f g : Model n → ℝ} {s : ℝ}
    (hf : nativeLocalFourierSobolev U f s)
    (hg : nativeLocalFourierSobolev U g s) :
    nativeLocalFourierSobolev U (f-g) s := by
  simpa only [sub_eq_add_neg] using
    nativeLocalFourierSobolev_add hf (nativeLocalFourierSobolev_neg hg)

theorem nativeLocalFourierSobolev_finsetSum {ι : Type*}
    (t : Finset ι) (U : Set (Model n)) (s : ℝ) (f : ι → Model n → ℝ)
    (hf : ∀ i, nativeLocalFourierSobolev U (f i) s) :
    nativeLocalFourierSobolev U (fun z => ∑ i ∈ t, f i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change nativeLocalFourierSobolev U (0 : Model n → ℝ) s
      exact nativeLocalFourierSobolev_zero U s
  | @insert i t hi ih =>
      have heq : (fun z => ∑ j ∈ insert i t, f j z) =
          f i+(fun z => ∑ j ∈ t, f j z) := by
        funext z
        simp only [Finset.sum_insert hi,Pi.add_apply]
      rw [heq]
      exact nativeLocalFourierSobolev_add (hf i) ih

/-- Multiplication by a coefficient smooth only on the actual open
domain preserves all indicated local regularity. The genuine cutoff
eliminates every off-domain value before smoothness is used. -/
theorem nativeLocalFourierSobolev_mul_contDiffOn
    {U : Set (Model n)} (hU : IsOpen U) {f c : Model n → ℝ} {s : ℝ}
    (hf : nativeLocalFourierSobolev U f s) (hc : ContDiffOn ℝ ∞ c U) :
    nativeLocalFourierSobolev U (fun z => c z*f z) s := by
  refine ⟨nativeLocallyL2_mul_continuousOn U f c hf.1 hc.continuousOn,?_⟩
  intro psi hpsi hcompact hsub hLp
  let chi : Model n → ℝ := fun z => psi z*c z
  have hchi : ContDiff ℝ ∞ chi := nativeLocalCutoff_contDiff U hU c hc psi hpsi hsub
  have hchiCompact : HasCompactSupport chi := hcompact.mul_right
  have hchiSub : tsupport chi ⊆ U := tsupport_mul_subset_left.trans hsub
  have hchiLp := nativeLocalFourierSobolev_cutoff_memLp hf chi hchi hchiCompact hchiSub
  have hd := nativeRealL2Distribution_ae_congr
    (fun z => psi z*(c z*f z)) (fun z => chi z*f z) hLp hchiLp
    (Eventually.of_forall (fun z => by dsimp [chi]; ring))
  rw [hd]
  exact hf.2 chi hchi hchiCompact hchiSub hchiLp

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
