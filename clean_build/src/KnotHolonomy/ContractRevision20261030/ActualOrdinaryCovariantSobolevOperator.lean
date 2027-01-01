import KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
import KnotHolonomy.ContractRevision20261030.LocalRealSobolevForcingSpace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
SOURCE_ONLY until a complete kernel-on receipt matches this file.

The finite covariant-coordinate operator needed on one fixed ordinary
common chart. The derivative, reference B and LC terms are the literal ones
in the original native fixed-chart covariant formula. Only the latter two are
extended by a fixed compact cutoff. No shift or tensor occurs in the
operator or in its norm constant.

The existing finite-order compact multiplier membership is reused.
Closed graph is applied only to this particular finite covariant
recursion, rather than introducing a general multiplier estimate.
Identification on the region where the cutoff is one is a separate
same-tensor statement; this module alone asserts no physical jet bound.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution LineDeriv
open scoped Topology ContDiff Manifold BigOperators BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantSobolevOperator
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity
open CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261030.LocalRealSobolevForcingSpace

abbrev ActualOrdinaryCoordinateArray (p : ℕ) (E : Type*) :=
  (Fin p → Fin 4) → Fin coefficientDimension → E

private def distributionRowProjection (p : ℕ) (index : Fin p → Fin 4)
    (out : Fin coefficientDimension) :
    ActualOrdinaryCoordinateArray p (𝓢'(Model 4,ℂ)) →L[ℂ] 𝓢'(Model 4,ℂ) :=
  (ContinuousLinearMap.proj out :
    (Fin coefficientDimension → 𝓢'(Model 4,ℂ)) →L[ℂ] 𝓢'(Model 4,ℂ)).comp
    (ContinuousLinearMap.proj index : ActualOrdinaryCoordinateArray p (𝓢'(Model 4,ℂ))
      →L[ℂ] (Fin coefficientDimension → 𝓢'(Model 4,ℂ)))

private def besselRowProjection (p : ℕ) (k : ℝ) (index : Fin p → Fin 4)
    (out : Fin coefficientDimension) :
    ActualOrdinaryCoordinateArray p (H^{k}(Model 4,ℂ)) →L[ℂ] H^{k}(Model 4,ℂ) :=
  (ContinuousLinearMap.proj out :
    (Fin coefficientDimension → H^{k}(Model 4,ℂ)) →L[ℂ] H^{k}(Model 4,ℂ)).comp
    (ContinuousLinearMap.proj index : ActualOrdinaryCoordinateArray p (H^{k}(Model 4,ℂ))
      →L[ℂ] (Fin coefficientDimension → H^{k}(Model 4,ℂ)))

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable (q : ASDGeometry.Complement S.completion)
  (U : Set (Model 4)) (hU : IsOpen U)
  (hsub : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (chi : ActualNormalCompactTest U)

def actualOrdinaryCovariantConnectionCutoff (i : Fin 4)
    (out input : Fin coefficientDimension) : ActualNormalCompactTest U :=
  chi.mulLocal hU
    (connectionCoefficient AdjointModel S.nativeAdjoint.val coefficientBasis q i out input)
    ((nativeConnectionCoefficient_contDiffOn AdjointModel S.nativeAdjoint.val coefficientBasis
      S.nativeAdjoint.property.1 q i out input).mono hsub)

def actualOrdinaryCovariantChristoffelCutoff (l i a : Fin 4) : ActualNormalCompactTest U :=
  chi.mulLocal hU (fun z => christoffel S.metricData.metric q z l i a)
    ((nativeChristoffel_contDiffOn S.metricData.metric q l i a).mono
      (hsub.trans inter_subset_left))

def actualOrdinaryCovariantCoordinateStep (p : ℕ) :
    ActualOrdinaryCoordinateArray p (𝓢'(Model 4,ℂ)) →L[ℂ]
      ActualOrdinaryCoordinateArray (p+1) (𝓢'(Model 4,ℂ)) :=
  ContinuousLinearMap.pi fun index => ContinuousLinearMap.pi fun out =>
    (lineDerivOpCLM ℂ (𝓢'(Model 4,ℂ))
        (EuclideanSpace.basisFun (Fin 4) ℝ (index 0))).comp
      (distributionRowProjection p (fun j : Fin p => index j.succ) out) +
    (∑ input : Fin coefficientDimension,
      (smulLeftCLM ℂ (fun z =>
        ((actualOrdinaryCovariantConnectionCutoff S q U hU hsub chi (index 0) out input).fn z : ℂ))).comp
        (distributionRowProjection p (fun j : Fin p => index j.succ) input)) -
    ∑ slot : Fin p, ∑ l : Fin 4,
      (smulLeftCLM ℂ (fun z =>
        ((actualOrdinaryCovariantChristoffelCutoff S q U hU hsub chi l (index 0) (index slot.succ)).fn z : ℂ))).comp
        (distributionRowProjection p
          (Function.update (fun j : Fin p => index j.succ) slot l) out)

def actualOrdinaryCovariantCoordinateIter (p : ℕ) : (j : ℕ) →
    ActualOrdinaryCoordinateArray p (𝓢'(Model 4,ℂ)) →L[ℂ]
      ActualOrdinaryCoordinateArray (tensorRank p j) (𝓢'(Model 4,ℂ))
  | 0 => ContinuousLinearMap.id ℂ _
  | j+1 => (actualOrdinaryCovariantCoordinateStep S q U hU hsub chi (tensorRank p j)).comp
      (actualOrdinaryCovariantCoordinateIter p j)

private theorem compactTest_multiplier (psi : ActualNormalCompactTest U) (ell : ℕ)
    (v : 𝓢'(Model 4,ℂ)) (hv : MemSobolev (ell : ℝ) 2 v) :
    MemSobolev (ell : ℝ) 2 (smulLeftCLM ℂ (fun z => (psi.fn z : ℂ)) v) :=
  compactSmooth_mul_memSobolev_nat ell _ (Complex.ofRealCLM.contDiff.comp psi.smooth)
    (psi.compact.comp_left Complex.ofReal_zero) v hv

private theorem actualOrdinaryCovariantCoordinateStep_memSobolev (p ell : ℕ)
    (f : ActualOrdinaryCoordinateArray p (𝓢'(Model 4,ℂ)))
    (hf : ∀ index out, MemSobolev ((ell : ℝ)+1) 2 (f index out)) :
    ∀ index out, MemSobolev (ell : ℝ) 2
      (actualOrdinaryCovariantCoordinateStep S q U hU hsub chi p f index out) := by
  intro index out
  let tail : Fin p → Fin 4 := fun j => index j.succ
  have hd : MemSobolev (ell : ℝ) 2
      (∂_{EuclideanSpace.basisFun (Fin 4) ℝ (index 0)} (f tail out)) := by
    simpa only [add_sub_cancel_right] using
      (hf tail out).lineDerivOp (m := EuclideanSpace.basisFun (Fin 4) ℝ (index 0))
  have hb := nativeSobolev_finsetSum Finset.univ (ell : ℝ)
    (fun input => smulLeftCLM ℂ (fun z =>
      ((actualOrdinaryCovariantConnectionCutoff S q U hU hsub chi (index 0) out input).fn z : ℂ))
      (f tail input))
    (fun input _ => compactTest_multiplier U _ ell _ ((hf tail input).mono (by linarith)))
  have hg := nativeSobolev_finsetSum Finset.univ (ell : ℝ)
    (fun slot : Fin p => ∑ l : Fin 4,
      smulLeftCLM ℂ (fun z =>
        ((actualOrdinaryCovariantChristoffelCutoff S q U hU hsub chi l (index 0) (index slot.succ)).fn z : ℂ))
        (f (Function.update tail slot l) out))
    (fun slot _ => nativeSobolev_finsetSum Finset.univ (ell : ℝ) _
      (fun l _ => compactTest_multiplier U _ ell _
        ((hf (Function.update tail slot l) out).mono (by linarith))))
  simpa only [actualOrdinaryCovariantCoordinateStep,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,distributionRowProjection,ContinuousLinearMap.proj_apply,
    lineDerivOpCLM_apply,tail] using (hd.add hb).sub hg

/-- The actual finite B/LC recursion loses exactly one Fourier order at
each step. No order of a physical jet is assumed in this statement. -/
theorem actualOrdinaryCovariantCoordinateIter_memSobolev (p j ell : ℕ)
    (f : ActualOrdinaryCoordinateArray p (𝓢'(Model 4,ℂ)))
    (hf : ∀ index out, MemSobolev ((ell+j : ℕ) : ℝ) 2 (f index out)) :
    ∀ index out, MemSobolev (ell : ℝ) 2
      (actualOrdinaryCovariantCoordinateIter S q U hU hsub chi p j f index out) := by
  induction j generalizing ell with
  | zero =>
      simpa only [tensorRank,Nat.add_zero,actualOrdinaryCovariantCoordinateIter,
        ContinuousLinearMap.coe_coe,ContinuousLinearMap.id_apply] using hf
  | succ j ih =>
      have hprev := ih (ell+1) (by
        intro index out
        simpa only [show ell+1+j = ell+(j+1) by omega] using hf index out)
      apply actualOrdinaryCovariantCoordinateStep_memSobolev S q U hU hsub chi
        (tensorRank p j) ell _
      intro index out
      simpa only [Nat.cast_add,Nat.cast_one,ContinuousLinearMap.coe_coe] using hprev index out

private def besselDistribution (k : ℝ) : H^{k}(Model 4,ℂ) →L[ℂ] 𝓢'(Model 4,ℂ) :=
  (besselPotential (Model 4) ℂ (-(k : ℝ))).comp
    ((Lp.toTemperedDistributionCLM ℂ volume 2).comp
      (BesselPotentialSpace.toLpₗᵢ (Model 4) ℂ (k : ℝ) 2).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem besselDistribution_apply (k : ℝ) (v : H^{k}(Model 4,ℂ)) :
    besselDistribution k v = v.toDistr :=
  BesselPotentialSpace.besselPotential_neg_toLp_eq

/-- One bounded map for each finite covariant order, selected only from
the fixed ordinary chart, original B/LC and cutoff. The same distribution is
retained in the H0 output. -/
theorem exists_actualOrdinaryCovariantCoordinateBesselMap (p k j : ℕ) (hj : j ≤ k) :
    ∃ R : ActualOrdinaryCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ)) →L[ℂ]
        ActualOrdinaryCoordinateArray (tensorRank p j) (H^{0}(Model 4,ℂ)),
      ∀ b index out, (R b index out).toDistr =
        actualOrdinaryCovariantCoordinateIter S q U hU hsub chi p j
          (fun i o => (b i o).toDistr) index out := by
  let X := ActualOrdinaryCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ))
  let Y := ActualOrdinaryCoordinateArray (tensorRank p j) (H^{0}(Model 4,ℂ))
  let I : X →L[ℂ] ActualOrdinaryCoordinateArray p (𝓢'(Model 4,ℂ)) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun o =>
      (besselDistribution (k : ℝ)).comp (besselRowProjection p (k : ℝ) i o)
  let D : X →L[ℂ] ActualOrdinaryCoordinateArray (tensorRank p j) (𝓢'(Model 4,ℂ)) :=
    (actualOrdinaryCovariantCoordinateIter S q U hU hsub chi p j).comp I
  have hd (b : X) (index) (out) : D b index out =
      actualOrdinaryCovariantCoordinateIter S q U hU hsub chi p j
        (fun i o => (b i o).toDistr) index out := by
    have hi : I b = fun i o => (b i o).toDistr := by
      funext i o
      exact besselDistribution_apply (k : ℝ) (b i o)
    change actualOrdinaryCovariantCoordinateIter S q U hU hsub chi p j (I b) index out = _
    rw [hi]
  have hreg (b : X) (index) (out) : MemSobolev 0 2 (D b index out) := by
    rw [hd]
    have h := actualOrdinaryCovariantCoordinateIter_memSobolev S q U hU hsub chi p j 0
      (fun i o => (b i o).toDistr)
      (fun i o => (b i o).memSobolev_toDistr.mono
        (by exact_mod_cast (show (0+j : ℕ) ≤ k by simpa using hj))) index out
    simpa only [Nat.cast_zero] using h
  let A : X →ₗ[ℂ] Y :=
    { toFun := fun b index out => (hreg b index out).toBesselPotentialSpace
      map_add' := by
        intro a b
        funext index out
        apply BesselPotentialSpace.ext
        exact congrArg (fun v => v index out) (D.map_add a b)
      map_smul' := by
        intro c b
        funext index out
        apply BesselPotentialSpace.ext
        exact congrArg (fun v => v index out) (D.map_smul c b) }
  have hA : Continuous A := by
    apply A.continuous_of_seq_closed_graph
    intro seq b v hb hv
    funext index out
    apply BesselPotentialSpace.ext
    have heval : Continuous (fun v : Y => v index out) :=
      (continuous_apply out).comp (continuous_apply index)
    have hv' := (((besselDistribution 0).continuous.comp
      heval).tendsto v).comp hv
    have hb' := (((continuous_apply out).comp
      ((continuous_apply index).comp D.continuous)).tendsto b).comp hb
    simp only [Function.comp_def,besselDistribution_apply,A,
      LinearMap.coe_mk,AddHom.coe_mk,MemSobolev.toBesselPotentialSpace_toDistr] at hv' hb' ⊢
    exact tendsto_nhds_unique hv' hb'
  refine ⟨⟨A,hA⟩,?_⟩
  intro b index out
  exact hd b index out

/-- The finite H0 output is the original L2 class, with no Fourier
potential remaining at order zero. This is the norm estimate consumed
by the actual compact-patch jet identification. -/
theorem exists_actualOrdinaryCovariantCoordinateL2Map (p k j : ℕ) (hj : j ≤ k) :
    ∃ R : ActualOrdinaryCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ)) →L[ℂ]
        ActualOrdinaryCoordinateArray (tensorRank p j) (Lp ℂ 2 (volume : Measure (Model 4))),
      (∀ b index out, (R b index out : 𝓢'(Model 4,ℂ)) =
        actualOrdinaryCovariantCoordinateIter S q U hU hsub chi p j
          (fun i o => (b i o).toDistr) index out) ∧
      ∀ b, ‖R b‖ ≤ ‖R‖*‖b‖ := by
  obtain ⟨A,hA⟩ := exists_actualOrdinaryCovariantCoordinateBesselMap S q U hU hsub chi p k j hj
  let R := (ContinuousLinearMap.pi fun index => ContinuousLinearMap.pi fun out =>
    ((BesselPotentialSpace.toLpₗᵢ (Model 4) ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (besselRowProjection (tensorRank p j) 0 index out)).comp A
  refine ⟨R,?_,R.le_opNorm⟩
  intro b index out
  change ((A b index out).toLp : 𝓢'(Model 4,ℂ)) = _
  have hz : ((A b index out).toLp : 𝓢'(Model 4,ℂ)) = (A b index out).toDistr := by
    simpa only [neg_zero,besselPotential_zero,ContinuousLinearMap.id_apply] using
      (BesselPotentialSpace.besselPotential_neg_toLp_eq (f := A b index out))
  exact hz.trans (hA b index out)

#print axioms actualOrdinaryCovariantCoordinateIter_memSobolev
#print axioms exists_actualOrdinaryCovariantCoordinateBesselMap
#print axioms exists_actualOrdinaryCovariantCoordinateL2Map
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantSobolevOperator
end
