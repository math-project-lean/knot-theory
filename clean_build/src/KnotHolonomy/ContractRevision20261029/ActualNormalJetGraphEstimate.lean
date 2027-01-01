import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalWeakPartials
import Mathlib.Analysis.Normed.Operator.Banach

/-!
A cutoff Sobolev norm bound for the closed kernel of the SAME original
normal B/LC jet equations. This analytic space contains no end shift.
Actual shifted tensors must be admitted using their proved full weak
equations; that admission is a separate actual caller.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution LineDeriv
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeModelScalarCoordinates
open NativeModelCovariantPartialBounds NativeCoverCoefficientCurvature NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261021.ASDDomains

structure ActualNormalCompactTest (U : Set (Model 4)) where
  fn : Model 4 → ℝ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn
  subset : tsupport fn ⊆ U

namespace ActualNormalCompactTest
variable {U : Set (Model 4)}

def mulLocal (ψ : ActualNormalCompactTest U) (hU : IsOpen U)
    (a : Model 4 → ℝ) (ha : ContDiffOn ℝ ∞ a U) : ActualNormalCompactTest U where
  fn := fun z => ψ.fn z*a z
  smooth := nativeLocalCutoff_contDiff U hU a ha ψ.fn ψ.smooth ψ.subset
  compact := ψ.compact.mul_right
  subset := tsupport_mul_subset_left.trans ψ.subset

def derivative (ψ : ActualNormalCompactTest U) (i : Fin 4) : ActualNormalCompactTest U where
  fn := fun z => fderiv ℝ ψ.fn z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  smooth := (ψ.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := ψ.compact.fderiv_apply (𝕜 := ℝ) _
  subset := (tsupport_fderiv_apply_subset ℝ _).trans ψ.subset

theorem complex_temperate (ψ : ActualNormalCompactTest U) :
    (fun z => (ψ.fn z : ℂ)).HasTemperateGrowth := by
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ ψ.fn) := ψ.compact.comp_left rfl
  exact hc.hasTemperateGrowth (Complex.ofRealCLM.contDiff.comp ψ.smooth)

end ActualNormalCompactTest

abbrev ActualNormalJetCarrier (p k : ℕ) :=
  (j : Fin (k+1)) → (Fin (tensorRank p j.val) → Fin 4) →
    Fin coefficientDimension → Lp ℂ 2 (volume : Measure (Model 4))

def actualNormalJetValue (p k : ℕ) (j : Fin (k+1))
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension) :
    ActualNormalJetCarrier p k →L[ℂ] 𝓢'(Model 4,ℂ) :=
  Lp.toTemperedDistributionCLM ℂ (volume : Measure (Model 4)) 2 ∘L
    ContinuousLinearMap.proj out ∘L ContinuousLinearMap.proj index ∘L ContinuousLinearMap.proj j

def actualNormalJetCutoff (p k : ℕ) (j : Fin (k+1))
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (ψ : Model 4 → ℝ) : ActualNormalJetCarrier p k →L[ℂ] 𝓢'(Model 4,ℂ) :=
  smulLeftCLM ℂ (fun z => (ψ z : ℂ)) ∘L actualNormalJetValue p k j index out

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (s : Completion.Surface d)

def actualNormalJetPartial (p k : ℕ) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (ψ : Model 4 → ℝ) : ActualNormalJetCarrier p k →L[ℂ] 𝓢'(Model 4,ℂ) :=
  actualNormalJetCutoff p k j.succ (Fin.cons i index) out ψ -
    ∑ input : Fin coefficientDimension, actualNormalJetCutoff p k j.castSucc index input
      (fun z => ψ z*nativeModelConnectionScalarCoefficient coefficientBasis
        (referenceCoverCoefficients S hS s) i out input z) +
    ∑ slot : Fin (tensorRank p j.val), ∑ l : Fin 4,
      actualNormalJetCutoff p k j.castSucc (Function.update index slot l) out
        (fun z => ψ z*christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z l i (index slot))

def actualNormalJetConstraint (p k : ℕ) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (ψ : Model 4 → ℝ) : ActualNormalJetCarrier p k →L[ℂ] 𝓢'(Model 4,ℂ) :=
  (lineDerivOpCLM ℂ 𝓢'(Model 4,ℂ) (EuclideanSpace.basisFun (Fin 4) ℝ i) ∘L
    actualNormalJetCutoff p k j.castSucc index out ψ) -
    (actualNormalJetPartial S hS s p k j i index out ψ +
      actualNormalJetCutoff p k j.castSucc index out
        (fun z => fderiv ℝ ψ z (EuclideanSpace.basisFun (Fin 4) ℝ i)))

def actualNormalJetConstraints (U : Set (Model 4)) (p k : ℕ) :
    ActualNormalJetCarrier p k →L[ℂ]
      ((j : Fin k) → (i : Fin 4) → (index : Fin (tensorRank p j.val) → Fin 4) →
        Fin coefficientDimension → ActualNormalCompactTest U → 𝓢'(Model 4,ℂ)) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun index => ContinuousLinearMap.pi fun out =>
      ContinuousLinearMap.pi fun ψ => actualNormalJetConstraint S hS s p k j i index out ψ.fn

abbrev ActualNormalJetDomain (U : Set (Model 4)) (p k : ℕ) :=
  (actualNormalJetConstraints S hS s U p k).ker

theorem actualNormalJetDomain_equation (U : Set (Model 4)) (p k : ℕ)
    (x : ActualNormalJetDomain S hS s U p k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (ψ : ActualNormalCompactTest U) :
    ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i}
      (actualNormalJetCutoff p k j.castSucc index out ψ.fn x.val) =
      actualNormalJetPartial S hS s p k j i index out ψ.fn x.val +
        actualNormalJetCutoff p k j.castSucc index out (ψ.derivative i).fn x.val := by
  have h := congrArg (fun f => f j i index out ψ) x.property
  change (∂_{EuclideanSpace.basisFun (Fin 4) ℝ i}
    (actualNormalJetCutoff p k j.castSucc index out ψ.fn x.val) -
    (actualNormalJetPartial S hS s p k j i index out ψ.fn x.val +
      actualNormalJetCutoff p k j.castSucc index out (ψ.derivative i).fn x.val)) = 0 at h
  exact sub_eq_zero.mp h

private theorem normalJetCutoff_memSobolev_zero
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

theorem actualNormalJetDomain_local_sobolev
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p k : ℕ) (x : ActualNormalJetDomain S hS s U p k) (ell : ℕ) :
    ∀ (j : Fin (k+1)), j.val+ell ≤ k →
      ∀ (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
        (ψ : ActualNormalCompactTest U),
      MemSobolev (ell : ℝ) 2 (actualNormalJetCutoff p k j index out ψ.fn x.val) := by
  have hB := (referenceCoverCoefficients_condition S hS s).1.mono hsub
  induction ell with
  | zero =>
      intro j hj index out ψ
      simpa only [Nat.cast_zero] using normalJetCutoff_memSobolev_zero U p k x.val j index out ψ
  | succ ell ih =>
      intro j hj index out ψ
      let a : Fin k := ⟨j.val,by omega⟩
      have ha : a.castSucc = j := Fin.ext rfl
      have h0 := ih a.castSucc (by dsimp [a]; omega) index out ψ
      have hd (i : Fin 4) : MemSobolev (ell : ℝ) 2
          (∂_{EuclideanSpace.basisFun (Fin 4) ℝ i}
            (actualNormalJetCutoff p k a.castSucc index out ψ.fn x.val)) := by
        rw [actualNormalJetDomain_equation S hS s U p k x a i index out ψ]
        have hnext := ih a.succ (by dsimp [a]; omega) (Fin.cons i index) out ψ
        have hconn (input : Fin coefficientDimension) := ih a.castSucc
          (by dsimp [a]; omega) index input
          (ψ.mulLocal hU (nativeModelConnectionScalarCoefficient coefficientBasis
            (referenceCoverCoefficients S hS s) i out input)
            (nativeModelConnectionScalarCoefficient_contDiffOn coefficientBasis
              (referenceCoverCoefficients S hS s) U hB i out input))
        have hchrist (slot : Fin (tensorRank p a.val)) (l : Fin 4) := ih a.castSucc
          (by dsimp [a]; omega) (Function.update index slot l) out
          (ψ.mulLocal hU
            (fun z => christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z l i (index slot))
            (actualModelChristoffel_contDiff (actualAtlasCoverSmoothMetric S hS s) l i (index slot)).contDiffOn)
        have hsumB := nativeSobolev_finsetSum Finset.univ (ell : ℝ)
          (fun input => actualNormalJetCutoff p k a.castSucc index input
            (fun z => ψ.fn z*nativeModelConnectionScalarCoefficient coefficientBasis
              (referenceCoverCoefficients S hS s) i out input z) x.val) (fun input _ => hconn input)
        have hsumG := nativeSobolev_finsetSum Finset.univ (ell : ℝ)
          (fun slot => ∑ l : Fin 4, actualNormalJetCutoff p k a.castSucc
            (Function.update index slot l) out
            (fun z => ψ.fn z*christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z l i (index slot)) x.val)
          (fun slot _ => nativeSobolev_finsetSum Finset.univ (ell : ℝ) _ (fun l _ => hchrist slot l))
        have hpsi := ih a.castSucc (by dsimp [a]; omega) index out (ψ.derivative i)
        simp only [actualNormalJetPartial,ContinuousLinearMap.add_apply,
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
only on the original normal B/LC, patch and cutoff. No shift occurs in
the space or constant. Actual transported data still need admission. -/
theorem actualNormalJetDomain_cutoff_norm_bound
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p k : ℕ) (χ : ActualNormalCompactTest U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ActualNormalJetDomain S hS s U p k,
      ∃ v : (Fin p → Fin 4) → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ),
        (∀ index out, (v index out).toDistr = actualNormalJetCutoff p k 0 index out χ.fn x.val) ∧
        ‖v‖ ≤ M*‖x.val‖ := by
  let D := ActualNormalJetDomain S hS s U p k
  let T := (Fin p → Fin 4) → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ)
  have hreg (x : D) (index : Fin p → Fin 4) (out : Fin coefficientDimension) :=
    actualNormalJetDomain_local_sobolev S hS s U hU hsub p k x k 0 (by simp) index out χ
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

#print axioms actualNormalJetDomain_local_sobolev
#print axioms actualNormalJetDomain_cutoff_norm_bound
end KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
end
