import KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
import KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear

/-!
SOURCE_ONLY. The fixed ordinary counterpart of the already verified
normal finite-jet closed kernel. Only the ordinary connection and LC
coefficients are changed; the shared finite L2 array, cutoff distribution
and compact-test type are reused. All coefficients are those of the
original S on its actual common chart. No higher regularity, global jet
admission, or PDE identity is assumed of an actual completion element.

Reactivated only for the all-shift ordinary forcing consumer. The exact
original deferred source is retained in its 00_deferred snapshot. The
actual admission in the next module is limited to SAME smooth physical
tensors; the final caller uses original genuine target-core tensors.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution LineDeriv
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryJetGraphEstimate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev ASDDomains
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (q : ASDGeometry.Complement S.completion)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryJetPartial (p k : ℕ) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (ψ : Model 4 → ℝ) : ActualNormalJetCarrier p k →L[ℂ] 𝓢'(Model 4,ℂ) :=
  actualNormalJetCutoff p k j.succ (Fin.cons i index) out ψ -
    ∑ input : Fin coefficientDimension, actualNormalJetCutoff p k j.castSucc index input
      (fun z => ψ z*connectionCoefficient AdjointModel S.nativeAdjoint.val coefficientBasis q i out input z) +
    ∑ slot : Fin (tensorRank p j.val), ∑ l : Fin 4,
      actualNormalJetCutoff p k j.castSucc (Function.update index slot l) out
        (fun z => ψ z*christoffel S.metricData.metric q z l i (index slot))

def actualOrdinaryJetConstraint (p k : ℕ) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (ψ : Model 4 → ℝ) : ActualNormalJetCarrier p k →L[ℂ] 𝓢'(Model 4,ℂ) :=
  (lineDerivOpCLM ℂ 𝓢'(Model 4,ℂ) (EuclideanSpace.basisFun (Fin 4) ℝ i) ∘L
    actualNormalJetCutoff p k j.castSucc index out ψ) -
    (actualOrdinaryJetPartial S q p k j i index out ψ +
      actualNormalJetCutoff p k j.castSucc index out
        (fun z => fderiv ℝ ψ z (EuclideanSpace.basisFun (Fin 4) ℝ i)))

def actualOrdinaryJetConstraints (U : Set (Model 4)) (p k : ℕ) :
    ActualNormalJetCarrier p k →L[ℂ]
      ((j : Fin k) → (i : Fin 4) → (index : Fin (tensorRank p j.val) → Fin 4) →
        Fin coefficientDimension → ActualNormalCompactTest U → 𝓢'(Model 4,ℂ)) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun index => ContinuousLinearMap.pi fun out =>
      ContinuousLinearMap.pi fun ψ => actualOrdinaryJetConstraint S q p k j i index out ψ.fn

abbrev ActualOrdinaryJetDomain (U : Set (Model 4)) (p k : ℕ) :=
  (actualOrdinaryJetConstraints S q U p k).ker

theorem actualOrdinaryJetDomain_equation (U : Set (Model 4)) (p k : ℕ)
    (x : ActualOrdinaryJetDomain S q U p k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (ψ : ActualNormalCompactTest U) :
    ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i}
      (actualNormalJetCutoff p k j.castSucc index out ψ.fn x.val) =
      actualOrdinaryJetPartial S q p k j i index out ψ.fn x.val +
        actualNormalJetCutoff p k j.castSucc index out (ψ.derivative i).fn x.val := by
  have h := congrArg (fun f => f j i index out ψ) x.property
  change (∂_{EuclideanSpace.basisFun (Fin 4) ℝ i}
    (actualNormalJetCutoff p k j.castSucc index out ψ.fn x.val) -
    (actualOrdinaryJetPartial S q p k j i index out ψ.fn x.val +
      actualNormalJetCutoff p k j.castSucc index out (ψ.derivative i).fn x.val)) = 0 at h
  exact sub_eq_zero.mp h

private theorem ordinaryJetCutoff_memSobolev_zero
    (U : Set (Model 4)) (p k : ℕ) (x : ActualNormalJetCarrier p k)
    (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
    (out : Fin coefficientDimension) (ψ : ActualNormalCompactTest U) :
    MemSobolev 0 2 (actualNormalJetCutoff p k j index out ψ.fn x) := by
  have hzero : MemSobolev 0 2 (actualNormalJetValue p k j index out x) :=
    memSobolev_zero_iff.mpr ⟨x j index out,rfl⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ ψ.fn) := ψ.compact.comp_left rfl
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous (Complex.ofRealCLM.continuous.comp ψ.smooth.continuous)
  let v : H^{0}(Model 4,ℂ) := nativeBesselPhysicalValueZero (fun z => (ψ.fn z : ℂ)) ψ.complex_temperate
    C hC hzero.toBesselPotentialSpace
  change MemSobolev 0 2
    (smulLeftCLM ℂ (fun z => (ψ.fn z : ℂ)) (actualNormalJetValue p k j index out x))
  simpa only [v,nativeBesselPhysicalValueZero_toDistr,MemSobolev.toBesselPotentialSpace_toDistr]
    using v.memSobolev_toDistr

theorem actualOrdinaryJetDomain_local_sobolev
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (p k : ℕ) (x : ActualOrdinaryJetDomain S q U p k) (ell : ℕ) :
    ∀ (j : Fin (k+1)), j.val+ell ≤ k →
      ∀ (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
        (ψ : ActualNormalCompactTest U),
      MemSobolev (ell : ℝ) 2 (actualNormalJetCutoff p k j index out ψ.fn x.val) := by
  induction ell with
  | zero =>
      intro j hj index out ψ
      simpa only [Nat.cast_zero] using ordinaryJetCutoff_memSobolev_zero U p k x.val j index out ψ
  | succ ell ih =>
      intro j hj index out ψ
      let a : Fin k := ⟨j.val,by omega⟩
      have ha : a.castSucc = j := Fin.ext rfl
      have h0 := ih a.castSucc (by dsimp [a]; omega) index out ψ
      have hd (i : Fin 4) : MemSobolev (ell : ℝ) 2
          (∂_{EuclideanSpace.basisFun (Fin 4) ℝ i}
            (actualNormalJetCutoff p k a.castSucc index out ψ.fn x.val)) := by
        rw [actualOrdinaryJetDomain_equation S q U p k x a i index out ψ]
        have hnext := ih a.succ (by dsimp [a]; omega) (Fin.cons i index) out ψ
        have hconn (input : Fin coefficientDimension) := ih a.castSucc
          (by dsimp [a]; omega) index input
          (ψ.mulLocal hU (connectionCoefficient AdjointModel S.nativeAdjoint.val coefficientBasis q i out input)
            ((nativeConnectionCoefficient_contDiffOn AdjointModel S.nativeAdjoint.val coefficientBasis
              S.nativeAdjoint.property.1 q i out input).mono hsub))
        have hchrist (slot : Fin (tensorRank p a.val)) (l : Fin 4) := ih a.castSucc
          (by dsimp [a]; omega) (Function.update index slot l) out
          (ψ.mulLocal hU
            (fun z => christoffel S.metricData.metric q z l i (index slot))
            ((nativeChristoffel_contDiffOn S.metricData.metric q l i (index slot)).mono
              (hsub.trans inter_subset_left)))
        have hsumB := nativeSobolev_finsetSum Finset.univ (ell : ℝ)
          (fun input => actualNormalJetCutoff p k a.castSucc index input
            (fun z => ψ.fn z*connectionCoefficient AdjointModel S.nativeAdjoint.val coefficientBasis q i out input z) x.val) (fun input _ => hconn input)
        have hsumG := nativeSobolev_finsetSum Finset.univ (ell : ℝ)
          (fun slot => ∑ l : Fin 4, actualNormalJetCutoff p k a.castSucc
            (Function.update index slot l) out
            (fun z => ψ.fn z*christoffel S.metricData.metric q z l i (index slot)) x.val)
          (fun slot _ => nativeSobolev_finsetSum Finset.univ (ell : ℝ) _ (fun l _ => hchrist slot l))
        have hpsi := ih a.castSucc (by dsimp [a]; omega) index out (ψ.derivative i)
        simp only [actualOrdinaryJetPartial,ContinuousLinearMap.add_apply,
          ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply]
        convert (((hnext.sub hsumB).add hsumG).add hpsi) using 1 <;> rfl
      have hgain := nativeSobolev_gain_one_of_partials (EuclideanSpace.basisFun (Fin 4) ℝ)
        (ell : ℝ) (actualNormalJetCutoff p k a.castSucc index out ψ.fn x.val) h0 hd
      convert hgain using 1 <;> first | rfl | simp only [Nat.cast_add,Nat.cast_one]

private def besselToDistr (r : ℝ) : H^{r}(Model 4,ℂ) →L[ℂ] 𝓢'(Model 4,ℂ) :=
  besselPotential (Model 4) ℂ (-r) ∘L
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Model 4)) 2) ∘L
      (BesselPotentialSpace.toLpₗᵢ (Model 4) ℂ r 2).toContinuousLinearEquiv.toContinuousLinearMap

private theorem besselToDistr_apply (r : ℝ) (v : H^{r}(Model 4,ℂ)) :
    besselToDistr r v = v.toDistr := by simp [besselToDistr]

/-- The norm constant is selected in a fixed closed kernel depending
only on the original ordinary connection, metric, patch and cutoff.
No global norm is used. The actual canonical-jet admission is supplied
in the next module from the original weak derivative tests. -/
theorem actualOrdinaryJetDomain_cutoff_norm_bound
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (p k : ℕ) (χ : ActualNormalCompactTest U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ActualOrdinaryJetDomain S q U p k,
      ∃ v : (Fin p → Fin 4) → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ),
        (∀ index out, (v index out).toDistr = actualNormalJetCutoff p k 0 index out χ.fn x.val) ∧
        ‖v‖ ≤ M*‖x.val‖ := by
  let D := ActualOrdinaryJetDomain S q U p k
  let T := (Fin p → Fin 4) → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ)
  have hreg (x : D) (index : Fin p → Fin 4) (out : Fin coefficientDimension) :=
    actualOrdinaryJetDomain_local_sobolev S q U hU hsub p k x k 0 (by simp) index out χ
  let L : D →ₗ[ℂ] T :=
    { toFun := fun x index out => (hreg x index out).toBesselPotentialSpace
      map_add' := by
        intro x y
        funext index out
        apply BesselPotentialSpace.ext
        exact (actualNormalJetCutoff p k 0 index out χ.fn).map_add x.val y.val
      map_smul' := by
        intro c x
        funext index out
        apply BesselPotentialSpace.ext
        exact (actualNormalJetCutoff p k 0 index out χ.fn).map_smul c x.val }
  have hL : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro seq x y hx hy
    funext index out
    apply BesselPotentialSpace.ext
    have hcy : Continuous (fun y : T => besselToDistr (k : ℝ) (y index out)) :=
      (besselToDistr (k : ℝ)).continuous.comp ((continuous_apply out).comp (continuous_apply index))
    have hyi := (hcy.tendsto y).comp hy
    have hcx : Continuous (fun x : D => actualNormalJetCutoff p k 0 index out χ.fn x.val) :=
      (actualNormalJetCutoff p k 0 index out χ.fn).continuous.comp continuous_subtype_val
    have hxi := (hcx.tendsto x).comp hx
    simp only [Function.comp_def,besselToDistr_apply] at hyi hxi
    exact tendsto_nhds_unique hyi hxi
  let Lc : D →L[ℂ] T := ⟨L,hL⟩
  exact ⟨‖Lc‖,Lc.opNorm_nonneg,fun x => ⟨Lc x,(fun _ _ => rfl),Lc.le_opNorm x⟩⟩

#print axioms actualOrdinaryJetDomain_local_sobolev
#print axioms actualOrdinaryJetDomain_cutoff_norm_bound
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryJetGraphEstimate
end
