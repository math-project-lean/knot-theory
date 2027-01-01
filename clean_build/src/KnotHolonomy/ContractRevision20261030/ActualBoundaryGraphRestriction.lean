import KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalGraphRellich
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPatchRellich

/-! L2 restrictions of the SAME actual suspension on the ORIGINAL maximal
graph.  The finite-cover argument is the existing compact-slab norm
domination argument, applied to this actual graph value map.  Local physical
compactness is supplied in the companion ordinary/normal callers.
SOURCE ONLY until a matching kernel-on verification receipt is available. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphRestriction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryPatchRellich
open KnotHolonomy.ContractRevision20261030.ActualBoundarySuspensionL2Map
open KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalGraphRellich

private theorem eLpNorm_le_finite_cover
    {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [Fintype ι]
    (μ : Measure X) (f : X → F) (hf : MemLp f 2 μ)
    (U : Set X) (hU : MeasurableSet U) (V : ι → Set X)
    (hV : ∀ i, MeasurableSet (V i)) (hcover : U ⊆ ⋃ i, V i) :
    eLpNorm f 2 (μ.restrict U) ≤ ∑ i, eLpNorm f 2 (μ.restrict (V i)) := by
  classical
  rw [←eLpNorm_indicator_eq_eLpNorm_restrict hU]
  calc
    _ ≤ eLpNorm (fun x => ∑ i, ‖(V i).indicator f x‖) 2 μ := by
      apply eLpNorm_mono (hf.indicator hU).aestronglyMeasurable
      intro x
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
      by_cases hx : x ∈ U
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover hx)
        rw [Set.indicator_of_mem hx]
        calc
          _ = ‖(V i).indicator f x‖ := by rw [Set.indicator_of_mem hi]
          _ ≤ _ := Finset.single_le_sum (fun l _ => norm_nonneg ((V l).indicator f x))
            (Finset.mem_univ i)
      · rw [Set.indicator_of_notMem hx,norm_zero]
        exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    _ ≤ ∑ i, eLpNorm (fun x => ‖(V i).indicator f x‖) 2 μ := by
      have he : (fun x => ∑ i, ‖(V i).indicator f x‖) =
          ∑ i, (fun x => ‖(V i).indicator f x‖) := by
        funext x
        simp only [Finset.sum_apply]
      rw [he]
      exact eLpNorm_sum_le (by norm_num)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [eLpNorm_norm ((V i).indicator f) (hf.indicator (hV i)).aestronglyMeasurable,
        eLpNorm_indicator_eq_eLpNorm_restrict (hV i)]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
  (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
  (hschi : tsupport chi ⊆ Ioi (1 : ℝ))

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

abbrev ActualBoundaryCoefficient :=
  EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension)

def actualBoundaryGraphSuspensionMap :
    ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ] ActualBoundaryPhysicalL2 S :=
  actualBoundarySuspensionL2Map S hS circle0 side anchor chi hchi hcchi hschi ∘L
    actualBoundaryMaximalValueMap S hS circle0 side

def actualBoundaryGraphSuspensionRestrict (V : Set (ASDGeometry.Complement S.completion)) :
    ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ]
      Lp ActualBoundaryCoefficient 2 (S.measure.restrict V) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self (μ := S.measure) (s := V)))) ∘L
      actualBoundaryGraphSuspensionMap S hS circle0 side anchor chi hchi hcchi hschi

theorem actualBoundaryGraphSuspensionMap_ae (x : ActualBoundaryMaximalGraph S hS circle0 side) :
    (actualBoundaryGraphSuspensionMap S hS circle0 side anchor chi hchi hcchi hschi x :
      ASDGeometry.Complement S.completion → _) =ᵐ[S.measure]
        actualBoundarySuspensionL2Coefficient S circle0 side anchor x.val.1 chi :=
  actualBoundarySuspensionL2Map_ae S hS circle0 side anchor chi hchi hcchi hschi x.val.1

theorem actualBoundaryGraphSuspensionRestrict_ae
    (V : Set (ASDGeometry.Complement S.completion))
    (x : ActualBoundaryMaximalGraph S hS circle0 side) :
    (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi hchi hcchi hschi V x :
      ASDGeometry.Complement S.completion → _) =ᵐ[S.measure.restrict V]
        actualBoundarySuspensionL2Coefficient S circle0 side anchor x.val.1 chi :=
  (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self (μ := S.measure) (s := V)))
    (actualBoundaryGraphSuspensionMap S hS circle0 side anchor chi hchi hcchi hschi x)).trans
      (ae_restrict_of_ae (actualBoundaryGraphSuspensionMap_ae S hS circle0 side anchor
        chi hchi hcchi hschi x))

theorem actualBoundaryGraphSuspensionRestrict_norm
    (V : Set (ASDGeometry.Complement S.completion))
    (x : ActualBoundaryMaximalGraph S hS circle0 side) :
    ‖actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi hchi hcchi hschi V x‖ =
      (eLpNorm (actualBoundarySuspensionL2Coefficient S circle0 side anchor x.val.1 chi)
        2 (S.measure.restrict V)).toReal := by
  rw [Lp.norm_def,eLpNorm_congr_ae (actualBoundaryGraphSuspensionRestrict_ae
    S hS circle0 side anchor chi hchi hcchi hschi V x)]

theorem actualBoundaryGraphSuspensionRestrict_isCompact_mono
    (U V : Set (ASDGeometry.Complement S.completion)) (hUV : U ⊆ V)
    (hV : IsCompactOperator
      (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi hchi hcchi hschi V)) :
    IsCompactOperator
      (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi hchi hcchi hschi U) := by
  apply isCompactOperator_of_norm_le_compact
    (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi hchi hcchi hschi V)
    _ hV 1 zero_le_one
  intro x
  rw [actualBoundaryGraphSuspensionRestrict_norm,actualBoundaryGraphSuspensionRestrict_norm,one_mul]
  exact ENNReal.toReal_mono
    ((actualBoundarySuspensionL2Coefficient_memLp S hS circle0 side anchor x.val.1 chi hchi hcchi).restrict V).ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set S.measure hUV))

theorem actualBoundaryGraphSuspensionRestrict_finite_cover_isCompact
    {ι : Type*} [Fintype ι]
    (U : Set (ASDGeometry.Complement S.completion)) (hU : MeasurableSet U)
    (V : ι → Set (ASDGeometry.Complement S.completion))
    (hV : ∀ i, MeasurableSet (V i)) (hcover : U ⊆ ⋃ i, V i)
    (hcompact : ∀ i, IsCompactOperator
      (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi hchi hcchi hschi (V i))) :
    IsCompactOperator
      (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi hchi hcchi hschi U) := by
  classical
  let L := fun i => actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor
    chi hchi hcchi hschi (V i)
  let D := ContinuousLinearMap.pi L
  have hDc : IsCompactOperator D := isCompactOperator_finite_pi L hcompact
  apply isCompactOperator_of_norm_le_compact D _ hDc (Fintype.card ι) (by positivity)
  intro x
  let f := actualBoundarySuspensionL2Coefficient S circle0 side anchor x.val.1 chi
  have hm : MemLp f 2 S.measure :=
    actualBoundarySuspensionL2Coefficient_memLp S hS circle0 side anchor x.val.1 chi hchi hcchi
  have hcoeff (i : ι) : eLpNorm f 2 (S.measure.restrict (V i)) ≤ ‖D x‖ₑ := by
    rw [←ENNReal.ofReal_toReal (hm.restrict (V i)).ne,
      ←actualBoundaryGraphSuspensionRestrict_norm S hS circle0 side anchor
        chi hchi hcchi hschi (V i) x,←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (D x) i)
  have hb := eLpNorm_le_finite_cover S.measure f hm U hU V hV hcover
  have hs : (∑ i, eLpNorm f 2 (S.measure.restrict (V i))) ≤
      (Fintype.card ι : ℝ≥0∞) * ‖D x‖ₑ := by
    calc
      _ ≤ ∑ _i : ι, ‖D x‖ₑ := Finset.sum_le_sum (fun i _ => hcoeff i)
      _ = _ := by simp
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) enorm_ne_top) (hb.trans hs)
  rw [actualBoundaryGraphSuspensionRestrict_norm]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,toReal_enorm] using hr

#print axioms actualBoundaryGraphSuspensionRestrict_ae
#print axioms actualBoundaryGraphSuspensionRestrict_finite_cover_isCompact
end KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphRestriction
end
