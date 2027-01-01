import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev
import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
SOURCE_ONLY until a matching complete kernel-on receipt exists.

The existing same-value closed-graph argument at the finite order needed
by the actual high-RHS pair. The complete source space and its bounded L2
readout are given independently of the desired high norm. Qualitative
membership then yields a bounded map to that same Sobolev distribution.
This supplies a local bound; it asserts no uniform translated-end bound,
global jet integrability, original core admission or physical lift.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory TemperedDistribution
open scoped Topology ContDiff BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.SameValueFiniteSobolevClosedGraph
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

private def finiteSobolevDistributionMap (k : ℕ) :
    H^{(k : ℝ)+1}(Model 4,ℂ) →L[ℂ] 𝓢'(Model 4,ℂ) :=
  (besselPotential (Model 4) ℂ (-((k : ℝ)+1))).comp
    ((Lp.toTemperedDistributionCLM ℂ volume 2).comp
      (BesselPotentialSpace.toLpₗᵢ (Model 4) ℂ ((k : ℝ)+1) 2).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem finiteSobolevDistributionMap_apply (k : ℕ)
    (v : H^{(k : ℝ)+1}(Model 4,ℂ)) :
    finiteSobolevDistributionMap k v = v.toDistr :=
  BesselPotentialSpace.besselPotential_neg_toLp_eq

/-- Closedness is checked through the original bounded L2 distribution,
so no high-norm estimate or completeness in the desired high norm is
assumed for X. The map is selected before its argument. -/
theorem exists_sameValueFiniteSobolevMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (k : ℕ) (F : X → Model 4 → ℝ)
    (L : X →L[ℝ] Lp ℂ 2 (volume : Measure (Model 4)))
    (hL : ∀ x, (L x : Model 4 → ℂ) =ᵐ[volume] (fun z => (F x z : ℂ)))
    (hm : ∀ x, MemLp (F x) 2 volume)
    (hH : ∀ x, MemSobolev ((k : ℝ)+1) 2 (nativeRealL2Distribution (F x) (hm x))) :
    ∃ R : X →L[ℝ] H^{(k : ℝ)+1}(Model 4,ℂ),
      ∀ x, (R x).toDistr = (L x : 𝓢'(Model 4,ℂ)) := by
  let R0 := fun x => (hH x).toBesselPotentialSpace
  let E := (finiteSobolevDistributionMap k).restrictScalars ℝ
  let D := (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Model 4)) 2).restrictScalars ℝ
  have hEi : Function.Injective E := by
    intro v w h
    apply BesselPotentialSpace.ext
    simpa only [E,ContinuousLinearMap.coe_restrictScalars',
      finiteSobolevDistributionMap_apply] using h
  have hv (x : X) : E (R0 x) = D (L x) := by
    have he : (hm x).ofReal.toLp (fun z => (F x z : ℂ)) = L x :=
      Lp.ext ((hm x).ofReal.coeFn_toLp.trans (hL x).symm)
    rw [show E (R0 x) = (R0 x).toDistr from finiteSobolevDistributionMap_apply k (R0 x)]
    change ((hm x).ofReal.toLp (fun z => (F x z : ℂ)) : 𝓢'(Model 4,ℂ)) = _
    rw [he]
    rfl
  let A : X →ₗ[ℝ] H^{(k : ℝ)+1}(Model 4,ℂ) :=
    { toFun := R0
      map_add' := by
        intro x y
        apply hEi
        rw [map_add,hv,hv,hv,map_add,map_add]
      map_smul' := by
        intro c x
        apply hEi
        simp only [RingHom.id_apply]
        rw [map_smul,hv,hv,map_smul,map_smul] }
  have hA : Continuous A := by
    apply A.continuous_of_seq_closed_graph
    intro seq x y hx hy
    apply hEi
    have hya := (E.continuous.tendsto y).comp hy
    have hxa := ((D.comp L).continuous.tendsto x).comp hx
    have he : (fun n => E (A (seq n))) = fun n => D (L (seq n)) :=
      funext (fun n => hv (seq n))
    change Tendsto (fun n => E (A (seq n))) atTop _ at hya
    rw [he] at hya
    change E y = E (R0 x)
    rw [hv]
    exact tendsto_nhds_unique hya hxa
  refine ⟨⟨A,hA⟩,?_⟩
  intro x
  change (R0 x).toDistr = (L x : 𝓢'(Model 4,ℂ))
  simpa only [E,D,ContinuousLinearMap.coe_restrictScalars',
    finiteSobolevDistributionMap_apply,Lp.toTemperedDistributionCLM_apply] using hv x

/-- The finite Sobolev map of a genuine compact cutoff retains the same
original L2 readout. Its operator norm is consequently a local estimate. -/
theorem exists_sameCutoffFiniteSobolevMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (k : ℕ) (F : X → Model 4 → ℝ) (U : Set (Model 4))
    (hF : ∀ x, nativeLocalFourierSobolev U (F x) ((k : ℝ)+1))
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hcpsi : HasCompactSupport psi)
    (hsub : tsupport psi ⊆ U)
    (L : X →L[ℝ] Lp ℂ 2 (volume : Measure (Model 4)))
    (hL : ∀ x, (L x : Model 4 → ℂ) =ᵐ[volume]
      (fun z => ((psi z*F x z : ℝ) : ℂ))) :
    ∃ R : X →L[ℝ] H^{(k : ℝ)+1}(Model 4,ℂ),
      (∀ x, (R x).toDistr = (L x : 𝓢'(Model 4,ℂ))) ∧
      ∀ x, ‖R x‖ ≤ ‖R‖*‖x‖ := by
  have hm (x) := nativeLocalFourierSobolev_cutoff_memLp (hF x) psi hpsi hcpsi hsub
  obtain ⟨R,hR⟩ := exists_sameValueFiniteSobolevMap k (fun x z => psi z*F x z)
    L hL hm (fun x => (hF x).2 psi hpsi hcpsi hsub (hm x))
  exact ⟨R,hR,R.le_opNorm⟩

#print axioms exists_sameValueFiniteSobolevMap
#print axioms exists_sameCutoffFiniteSobolevMap
end KnotHolonomy.ContractRevision20261030.SameValueFiniteSobolevClosedGraph
end
