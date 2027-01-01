import KnotHolonomy.ContractRevision20261030.ActualSmoothFiniteJetCoreAdmission

/-!
SOURCE_ONLY until an exact whole-file native receipt is recorded.

The core already admitted in ActualSmoothFiniteJetCoreAdmission has the
literal original finite L2 jet norm. These two consumers identify its
squared norm with the SAME physical finite-jet energy and take the square
root of a proved energy bound. No support condition, changed measure,
different tensor, maximal domain, or new final Input is introduced.

The finite-jet integrability and energy bound are intermediate outputs
to be supplied by the actual local estimates and finite-overlap sum.
This file does not assert those estimates or the pair-value uniqueness
needed to identify the resulting high element with the original low pair.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualSmoothFiniteJetCoreEnergy

private theorem piL2_enorm_square {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (v : PiLp 2 E) :
    ‖v‖ₑ ^ (2 : ℕ) = ∑ i, ‖v i‖ₑ ^ (2 : ℕ) := by
  have h := congrArg ENNReal.ofReal (PiLp.norm_sq_eq_of_L2 E v)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm] using h

private theorem finiteLp_enorm_square_energy
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (f : ∀ i, X → E i) (hf : ∀ i, MemLp (f i) 2 mu) :
    ‖(WithLp.toLp 2 (fun i => (hf i).toLp (f i)) :
      PiLp 2 (fun i => Lp (E i) 2 mu))‖ₑ ^ (2 : ℕ) =
      ∫⁻ x, ∑ i, ‖f i x‖ₑ ^ (2 : ℕ) ∂mu := by
  rw [piL2_enorm_square,lintegral_finsetSum' Finset.univ
    (fun i _ => (hf i).aestronglyMeasurable.enorm.pow_const (2 : ℕ))]
  apply Finset.sum_congr rfl
  intro i hi
  change ‖(hf i).toLp (f i)‖ₑ ^ (2 : ℕ) = _
  rw [Lp.enorm_toLp]
  simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
    eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
      (hf i).aestronglyMeasurable

private theorem norm_le_of_enorm_square_bound
    {E : Type*} [NormedAddCommGroup E] (v : E)
    (C : ℝ≥0∞) (hC : C < ⊤) (M : ℝ) (hM : 0 ≤ M)
    (he : ‖v‖ₑ ^ (2 : ℕ) ≤ C * ENNReal.ofReal (M ^ (2 : ℕ))) :
    ‖v‖ ≤ Real.sqrt C.toReal * M := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top) he
  have hs : ‖v‖ ^ (2 : ℕ) ≤ C.toReal * M ^ (2 : ℕ) := by
    simpa only [ENNReal.toReal_pow,toReal_enorm,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg M)] using h
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (Real.sqrt_nonneg _) hM)).mp
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hs

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261030.ActualSmoothFiniteJetCoreAdmission

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance (p k : ℕ) : NormedAddCommGroup
    (Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :=
  inferInstanceAs (NormedAddCommGroup (OriginalTensorSobolevModule S p k))

/-- Exact original core norm; all finite jets belong to the same T. -/
theorem actualSmoothFiniteJetCore_energy_eq
    (p k : ℕ) (T : CovariantTensor S.bundle p)
    (hT : SmoothTensor AdjointModel T)
    (hcover : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (hjets : ∀ j : Fin (k+1),
      MemLp (weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
        coefficientBasis (fun _ => 1) T j.val) 2 S.measure) :
    ‖ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k
        (actualSmoothFiniteJetCore S p k T hT hcover hjets)‖ₑ ^ (2 : ℕ) =
      ∫⁻ q, ∑ j : Fin (k+1),
        ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
          coefficientBasis (fun _ => 1) T j.val q‖ₑ ^ (2 : ℕ) ∂S.measure := by
  change ‖(WithLp.toLp 2 (fun j : Fin (k+1) => (hjets j).toLp
    (weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
      coefficientBasis (fun _ => 1) T j.val)))‖ₑ ^ (2 : ℕ) = _
  exact finiteLp_enorm_square_energy S.measure _ hjets

/-- Convert the actual global energy estimate to the norm required by
the genuine-target high-completion consumer, on the original carrier. -/
theorem actualSmoothFiniteJetCore_norm_le_of_energy
    (p k : ℕ) (T : CovariantTensor S.bundle p)
    (hT : SmoothTensor AdjointModel T)
    (hcover : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (hjets : ∀ j : Fin (k+1),
      MemLp (weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
        coefficientBasis (fun _ => 1) T j.val) 2 S.measure)
    (C : ℝ≥0∞) (hC : C < ⊤) (M : ℝ) (hM : 0 ≤ M)
    (henergy : (∫⁻ q, ∑ j : Fin (k+1),
        ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
          coefficientBasis (fun _ => 1) T j.val q‖ₑ ^ (2 : ℕ) ∂S.measure) ≤
        C * ENNReal.ofReal (M ^ (2 : ℕ))) :
    ‖ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k
        (actualSmoothFiniteJetCore S p k T hT hcover hjets)‖ ≤ Real.sqrt C.toReal * M := by
  apply norm_le_of_enorm_square_bound _ C hC M hM
  rw [actualSmoothFiniteJetCore_energy_eq S p k T hT hcover hjets]
  exact henergy

#print axioms actualSmoothFiniteJetCore_energy_eq
#print axioms actualSmoothFiniteJetCore_norm_le_of_energy
end KnotHolonomy.ContractRevision20261030.ActualSmoothFiniteJetCoreEnergy
end
