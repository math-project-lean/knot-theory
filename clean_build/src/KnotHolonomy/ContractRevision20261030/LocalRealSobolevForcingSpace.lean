import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev
import KnotHolonomy.ContractRevision20261020.NativeRealL2PhysicalMultiplication
import KnotHolonomy.ContractRevision20261020.NativeBesselSquaredCommutator
import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace

/-!
SOURCE_ONLY until a matching complete kernel-on receipt exists.

A localized real forcing is retained twice: its actual real L2 class and
the same distribution in complex H^k. Equality in tempered distributions
is a closed linear constraint on their product. Completeness therefore
precedes the desired PDE estimate and does not require a new embedding
H^k -> L2 or any high regularity of the unknown solution.

The finite-order compact multiplier induction only supplies the local
Fourier property required by the existing actual weak-system gain. No
quantitative multiplier theorem, translated estimate, global jet norm,
original core admission or final Input is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory TemperedDistribution
open scoped Topology ContDiff BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261030.LocalRealSobolevForcingSpace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open LineDeriv

/-- Only the finite integer orders used by the same local forcing rows.
The induction uses the literal physical product rule, not a change of
the Fourier multiplier or of the underlying distribution. -/
theorem compactSmooth_mul_memSobolev_nat (k : ℕ)
    (g : Model 4 → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (u : 𝓢'(Model 4,ℂ)) (hu : MemSobolev (k : ℝ) 2 u) :
    MemSobolev (k : ℝ) 2 (smulLeftCLM ℂ g u) := by
  induction k generalizing g u with
  | zero =>
      simp only [Nat.cast_zero] at hu ⊢
      obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hg.continuous
      let v : H^{0}(Model 4,ℂ) := nativeBesselPhysicalValueZero g
        (hc.hasTemperateGrowth hg) B hB hu.toBesselPotentialSpace
      simpa only [v,nativeBesselPhysicalValueZero_toDistr,
        MemSobolev.toBesselPotentialSpace_toDistr] using v.memSobolev_toDistr
  | succ k ih =>
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      have hu0 : MemSobolev (k : ℝ) 2 u := hu.mono (by norm_num)
      have hv0 := ih g hg hc u hu0
      have hp (i : Fin 4) :
          MemSobolev (k : ℝ) 2 (∂_{b i} (smulLeftCLM ℂ g u)) := by
        rw [nativeDistribution_smulLeft_directional g (hc.hasTemperateGrowth hg)]
        have hdu : MemSobolev (k : ℝ) 2 (∂_{b i} u) := by
          simpa only [Nat.cast_succ,add_sub_cancel_right] using
            hu.lineDerivOp (m := b i)
        exact (ih g hg hc _ hdu).add
          (ih (fun z => fderiv ℝ g z (b i))
            ((hg.fderiv_right (by simp)).clm_apply contDiff_const)
            (hc.fderiv_apply (𝕜 := ℝ) (b i)) u hu0)
      simpa only [Nat.cast_succ] using
        nativeSobolev_gain_one_of_partials b (k : ℝ) _ hv0 hp

def realL2ComplexMap :
    Lp ℝ 2 (volume : Measure (Model 4)) →L[ℝ]
      Lp ℂ 2 (volume : Measure (Model 4)) :=
  Complex.ofRealCLM.compLpL 2 volume

def realL2DistributionMap :
    Lp ℝ 2 (volume : Measure (Model 4)) →L[ℝ] 𝓢'(Model 4,ℂ) :=
  ((Lp.toTemperedDistributionCLM ℂ (volume : Measure (Model 4)) 2).restrictScalars ℝ).comp
    realL2ComplexMap

theorem realL2DistributionMap_apply
    (g : Lp ℝ 2 (volume : Measure (Model 4))) :
    realL2DistributionMap g = nativeRealL2Distribution g (Lp.memLp g) := by
  have he : realL2ComplexMap g =
      (Lp.memLp g).ofReal.toLp (fun z => (g z : ℂ)) := by
    apply Lp.ext
    exact (Complex.ofRealCLM.coeFn_compLpL g).trans
      (Lp.memLp g).ofReal.coeFn_toLp.symm
  change (realL2ComplexMap g : 𝓢'(Model 4,ℂ)) = _
  rw [he]
  rfl

def finiteSobolevDistributionMap (k : ℕ) :
    H^{(k : ℝ)}(Model 4,ℂ) →L[ℝ] 𝓢'(Model 4,ℂ) :=
  ((besselPotential (Model 4) ℂ (-(k : ℝ))).comp
    ((Lp.toTemperedDistributionCLM ℂ volume 2).comp
      (BesselPotentialSpace.toLpₗᵢ (Model 4) ℂ (k : ℝ) 2).toContinuousLinearEquiv.toContinuousLinearMap)).restrictScalars ℝ

theorem finiteSobolevDistributionMap_apply (k : ℕ)
    (g : H^{(k : ℝ)}(Model 4,ℂ)) :
    finiteSobolevDistributionMap k g = g.toDistr :=
  BesselPotentialSpace.besselPotential_neg_toLp_eq

def forcingConstraint (k : ℕ) :
    (Lp ℝ 2 (volume : Measure (Model 4)) × H^{(k : ℝ)}(Model 4,ℂ)) →L[ℝ]
      𝓢'(Model 4,ℂ) :=
  realL2DistributionMap.comp (ContinuousLinearMap.fst ℝ _ _) -
    (finiteSobolevDistributionMap k).comp (ContinuousLinearMap.snd ℝ _ _)

def forcingSubmodule (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (Model 4)) × H^{(k : ℝ)}(Model 4,ℂ)) :=
  (forcingConstraint k).ker

abbrev LocalRealSobolevForcingSpace (k : ℕ) := ↥(forcingSubmodule k)

instance forcing_complete (k : ℕ) : CompleteSpace (LocalRealSobolevForcingSpace k) :=
  (forcingConstraint k).isClosed_ker.completeSpace_coe

def valueMap (k : ℕ) :
    LocalRealSobolevForcingSpace k →L[ℝ] Lp ℝ 2 (volume : Measure (Model 4)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (forcingSubmodule k).subtypeL

def sobolevMap (k : ℕ) :
    LocalRealSobolevForcingSpace k →L[ℝ] H^{(k : ℝ)}(Model 4,ℂ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (forcingSubmodule k).subtypeL

theorem sameDistribution (k : ℕ) (x : LocalRealSobolevForcingSpace k) :
    (sobolevMap k x).toDistr =
      nativeRealL2Distribution (valueMap k x) (Lp.memLp _) := by
  have h := x.property
  change realL2DistributionMap x.val.1 - finiteSobolevDistributionMap k x.val.2 = 0 at h
  have he := sub_eq_zero.mp h
  rw [realL2DistributionMap_apply,finiteSobolevDistributionMap_apply] at he
  exact he.symm

theorem value_memSobolev (k : ℕ) (x : LocalRealSobolevForcingSpace k) :
    MemSobolev (k : ℝ) 2
      (nativeRealL2Distribution (valueMap k x) (Lp.memLp _)) := by
  rw [← sameDistribution k x]
  exact (sobolevMap k x).memSobolev_toDistr

/-- The actual real L2 representative has every compact-cutoff H^k
property required by the existing local weak equation theorems. -/
theorem value_localFourier (k : ℕ) (x : LocalRealSobolevForcingSpace k)
    (U : Set (Model 4)) :
    nativeLocalFourierSobolev U (valueMap k x) (k : ℝ) := by
  refine ⟨fun C _ _ => (Lp.memLp (valueMap k x)).mono_measure Measure.restrict_le_self,?_⟩
  intro psi hpsi hc hsub hLp
  have hpc : ContDiff ℝ ∞ (fun z => (psi z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hpsi
  have hpcc : HasCompactSupport (fun z => (psi z : ℂ)) :=
    hc.comp_left Complex.ofReal_zero
  rw [nativeRealL2Distribution_mul_temperate psi (valueMap k x)
    (hpcc.hasTemperateGrowth hpc) (Lp.memLp _) hLp]
  exact compactSmooth_mul_memSobolev_nat k _ hpc hpcc _ (value_memSobolev k x)

theorem norm_le_parts (k : ℕ) (x : LocalRealSobolevForcingSpace k) :
    ‖x‖ ≤ ‖x.val.1‖+‖x.val.2‖ := by
  change max ‖x.val.1‖ ‖x.val.2‖ ≤ _
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

/-- Admission of the SAME localized real forcing. Its supplied Sobolev
fact is about that forcing distribution, not about the unknown solution. -/
def ofFunction (k : ℕ) (g : Model 4 → ℝ) (hg : MemLp g 2 volume)
    (hH : MemSobolev (k : ℝ) 2 (nativeRealL2Distribution g hg)) :
    LocalRealSobolevForcingSpace k := by
  refine ⟨(hg.toLp g,hH.toBesselPotentialSpace),?_⟩
  change realL2DistributionMap (hg.toLp g) -
    finiteSobolevDistributionMap k hH.toBesselPotentialSpace = 0
  rw [realL2DistributionMap_apply,finiteSobolevDistributionMap_apply,
    MemSobolev.toBesselPotentialSpace_toDistr]
  rw [nativeRealL2Distribution_ae_congr (hg.toLp g) g (Lp.memLp _) hg hg.coeFn_toLp]
  exact sub_self _

theorem ofFunction_value_ae (k : ℕ) (g : Model 4 → ℝ) (hg : MemLp g 2 volume)
    (hH : MemSobolev (k : ℝ) 2 (nativeRealL2Distribution g hg)) :
    valueMap k (ofFunction k g hg hH) =ᵐ[volume] g :=
  hg.coeFn_toLp

theorem ofFunction_norm (k : ℕ) (g : Model 4 → ℝ) (hg : MemLp g 2 volume)
    (hH : MemSobolev (k : ℝ) 2 (nativeRealL2Distribution g hg)) :
    ‖ofFunction k g hg hH‖ = max ‖hg.toLp g‖ ‖hH.toBesselPotentialSpace‖ := by
  rfl

#print axioms compactSmooth_mul_memSobolev_nat
#print axioms realL2DistributionMap_apply
#print axioms finiteSobolevDistributionMap_apply
#print axioms forcing_complete
#print axioms sameDistribution
#print axioms value_memSobolev
#print axioms value_localFourier
#print axioms norm_le_parts
#print axioms ofFunction_value_ae
#print axioms ofFunction_norm
end KnotHolonomy.ContractRevision20261030.LocalRealSobolevForcingSpace
end
