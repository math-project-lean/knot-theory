import KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate

/-!
The scalar L2 array is supplied by the SAME original canonical completed
tensor jets under actual end translation. A single norm constant is fixed
before every outward shift and before the original completed tensor.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetArray
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeCovariantCalculus NativeModelScalarCoordinates
open NativeCoverCoefficientCurvature NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261021.ASDDomains
open ActualTranslatedNormalTensorJet ActualTranslatedNormalWeakJets
open ActualTranslatedNormalWeakPartials ActualNormalJetGraphEstimate

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hQ hsub hend ht in
theorem actualTranslatedScalarJet_indicator_memLp
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1))
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension) :
    MemLp (Q.indicator (fun z => (actualTranslatedScalarJet S hS
      side anchor c hc q₀ s p k v j index out z : ℂ))) 2 volume := by
  rw [memLp_indicator_iff_restrict hQ.measurableSet]
  exact (actualTranslatedScalarJet_locallyL2 S hS
    side anchor q₀ s Q hsub hend ht c hc p k v j index out Q hQ subset_rfl).ofReal

/-- Zero extension on one fixed compact normal patch of the SAME actual
canonical jet coordinates. No independent array is given as input. -/
def actualTranslatedNormalJetArray
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) : ActualNormalJetCarrier p k :=
  fun j index out => (actualTranslatedScalarJet_indicator_memLp S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k v j index out).toLp _

theorem actualTranslatedNormalJetArray_ae
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1))
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension) :
    (actualTranslatedNormalJetArray S hS side anchor q₀ s Q hQ hsub hend ht c hc p k v j index out :
      Model 4 → ℂ) =ᵐ[volume]
      Q.indicator (fun z => (actualTranslatedScalarJet S hS
        side anchor c hc q₀ s p k v j index out z : ℂ)) :=
  MemLp.coeFn_toLp _

/-- The original unweighted whole-jet norm supplies the full scalar L2
array uniformly in every outward shift. The geometric constant is chosen
before c, v and every jet/component index. -/
theorem actualTranslatedNormalJetArray_norm_uniform (p k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k),
      ‖actualTranslatedNormalJetArray S hS side anchor q₀ s Q hQ hsub hend ht c hc p k v‖ ≤
        M * ‖v.val‖ := by
  obtain ⟨A,hA,hbound⟩ := actualTranslatedCanonicalWeakJet_L2_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht p k
  let D (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) : ℝ :=
    ‖nativeModelScalarTensorProjection coefficientBasis index out‖
  let R : ℝ := ∑ j, ∑ index, ∑ out, D j index out
  have hD (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) : 0 ≤ D j index out := by
    exact norm_nonneg (nativeModelScalarTensorProjection coefficientBasis index out)
  have hR : 0 ≤ R := Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun index _ => Finset.sum_nonneg (fun out _ => hD j index out)))
  have hDR (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) : D j index out ≤ R := by
    calc
      _ ≤ ∑ o : Fin coefficientDimension, D j index o :=
        Finset.single_le_sum (f := fun o => D j index o)
          (fun o _ => hD j index o) (Finset.mem_univ out)
      _ ≤ ∑ a : Fin (tensorRank p j.val) → Fin 4, ∑ o : Fin coefficientDimension, D j a o :=
        Finset.single_le_sum (f := fun a => ∑ o : Fin coefficientDimension, D j a o)
          (fun a _ => Finset.sum_nonneg (fun o _ => hD j a o)) (Finset.mem_univ index)
      _ ≤ R := Finset.single_le_sum
        (f := fun b : Fin (k+1) => ∑ a : Fin (tensorRank p b.val) → Fin 4,
          ∑ o : Fin coefficientDimension, D b a o)
        (fun b _ => Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun o _ => hD b a o)))
        (Finset.mem_univ j)
  refine ⟨R*A.toReal,mul_nonneg hR ENNReal.toReal_nonneg,?_⟩
  intro c hc v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hR ENNReal.toReal_nonneg)
    (norm_nonneg _))).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hR ENNReal.toReal_nonneg)
    (norm_nonneg _))).mpr
  intro index
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hR ENNReal.toReal_nonneg)
    (norm_nonneg _))).mpr
  intro out
  let F := actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j
  let f := actualTranslatedScalarJet S hS side anchor c hc q₀ s p k v j index out
  have hf : MemLp (fun z => (f z : ℂ)) 2 (volume.restrict Q) :=
    (nativeModelScalarTensorCoefficient_memLp coefficientBasis (volume.restrict Q)
      F (hbound c hc v j).1 index out).ofReal
  have he : eLpNorm (fun z => (f z : ℂ)) 2 (volume.restrict Q) ≤
      ENNReal.ofReal R * (A * ‖v.val‖ₑ) := by
    have hp (z : Model 4) : ‖(f z : ℂ)‖ ≤ R * ‖F z‖ := by
      change ‖(nativeModelScalarTensorProjection coefficientBasis index out (F z) : ℂ)‖ ≤ R * ‖F z‖
      rw [Complex.norm_real]
      exact (nativeModelScalarTensorProjection coefficientBasis index out).le_opNorm (F z) |>.trans
        (mul_le_mul_of_nonneg_right (hDR j index out) (norm_nonneg _))
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable
      (Eventually.of_forall hp) 2).trans
      (mul_le_mul le_rfl (hbound c hc v j).2 bot_le bot_le)
  have hfinite : ENNReal.ofReal R * (A * ‖v.val‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hA.ne enorm_ne_top)
  have hn := ENNReal.toReal_mono hfinite he
  simpa only [actualTranslatedNormalJetArray,Lp.norm_toLp,
    eLpNorm_indicator_eq_eLpNorm_restrict hQ.measurableSet,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hR,toReal_enorm,mul_assoc,f] using hn

#print axioms actualTranslatedNormalJetArray_norm_uniform
end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetArray
end
