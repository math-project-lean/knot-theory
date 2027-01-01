import KnotHolonomy.ContractRevision20261030.ActualH0CompactCoefficientMaps
import KnotHolonomy.ContractRevision20261029.ActualCompactSlabRellich

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The same physical H0 restriction on a compact AMBIENT set is compact
whenever its actual ordinary and full-normal scalar readouts have the
local compact maps. Existing original metric/measure comparisons descend
the finite coefficient maps, and the ambient compact cover includes the
removed surface. The intermediate local suppliers are discharged in the
actual primal/adjoint callers; no compactness of the punctured complement
or global Sobolev regularity is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualH0CompactPhysicalRestriction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeRellich NativeNormalComplementChart
open NativeNormalCoverPatchCutoff NativeOriginalComplementAnchor
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualCanonicalCoverLinear ActualCanonicalCoverTensorRellich
open ActualPhysicalJetRestriction ActualOrdinaryPatchRellich ActualNormalPatchRellich
open KnotHolonomy.ContractRevision20261030
open ActualCanonicalChartL2Map ActualH0CompactCoefficientMaps FiniteLocalSameValueRellich

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance coverTensorNormedGroup (p : ℕ) : NormedAddCommGroup (CoverTensor p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance coverTensorNormedSpace (p : ℕ) : NormedSpace ℝ (CoverTensor p) :=
  ContinuousMultilinearMap.normedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (p : ℕ) (V : X →L[ℝ] OriginalTensorSobolevModule S p 0)

def actualH0PhysicalReadout (W : Set (ASDGeometry.Complement S.completion)) :=
  (actualPhysicalJetRestrict S p 0 0 W).comp V

theorem actualH0PhysicalReadout_norm
    (W : Set (ASDGeometry.Complement S.completion)) (x : X) :
    ‖actualH0PhysicalReadout S p V W x‖ =
      (eLpNorm ((V x).val 0) 2 (S.measure.restrict W)).toReal :=
  actualPhysicalJetRestrict_norm S p 0 0 W (V x)

theorem actualH0PhysicalReadout_isCompact_mono
    (U W : Set (ASDGeometry.Complement S.completion)) (hUW : U ⊆ W)
    (hW : IsCompactOperator (actualH0PhysicalReadout S p V W)) :
    IsCompactOperator (actualH0PhysicalReadout S p V U) := by
  apply isCompactOperator_of_norm_le_compact (actualH0PhysicalReadout S p V W)
    _ hW 1 zero_le_one
  intro x
  rw [actualH0PhysicalReadout_norm,actualH0PhysicalReadout_norm,one_mul]
  exact ENNReal.toReal_mono ((Lp.memLp ((V x).val 0)).restrict W).ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set S.measure hUW))

theorem actualH0PhysicalReadout_ordinaryChart_isCompact
    (hlocal : ActualH0OrdinaryLocalCompact S hS p V)
    (q : ASDGeometry.Complement S.completion)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    IsCompactOperator (actualH0PhysicalReadout S p V ((extChartAt (𝓡 4) q).symm '' C)) := by
  classical
  let L (i : CoverTensorIndex p) :=
    (actualCanonicalChartL2Map S hS q p 0 0 i.1 i.2 C hC hCU).comp V
  have hLc (i : CoverTensorIndex p) : IsCompactOperator (L i) :=
    actualH0OrdinaryScalar_isCompact S hS p V hlocal q i.1 i.2 C hC hCU
  let D := ContinuousLinearMap.pi L
  have hDc : IsCompactOperator D := isCompactOperator_finite_pi L hLc
  obtain ⟨B,hB,hbound⟩ := actualCanonicalChart_physical_L2_bound S hS q p 0 0 C hC hCU
  apply isCompactOperator_of_norm_le_compact D _ hDc
    (B.toReal*Fintype.card (CoverTensorIndex p)) (by positivity)
  intro x
  have hLn (i : CoverTensorIndex p) : ‖L i x‖ =
      (eLpNorm (actualCanonicalChartScalar S hS q p 0 0 i.1 i.2 (V x))
        2 (volume.restrict C)).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2)
      (actualCanonicalChartL2Map_ae S hS q p 0 0 i.1 i.2 C hC hCU (V x)))
  have hcoef (i : CoverTensorIndex p) :
      eLpNorm (actualCanonicalChartScalar S hS q p 0 0 i.1 i.2 (V x))
        2 (volume.restrict C) ≤ ‖D x‖ₑ := by
    rw [←ENNReal.ofReal_toReal
      (actualCanonicalChartScalar_memLp S hS q p 0 0 i.1 i.2 C hC hCU (V x)).ne,
      ←hLn i,←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (D x) i)
  have hsum : (∑ index : Fin p → Fin 4,
      ∑ out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension,
        eLpNorm (actualCanonicalChartScalar S hS q p 0 0 index out (V x))
          2 (volume.restrict C)) ≤
      (Fintype.card (CoverTensorIndex p) : ℝ≥0∞)*‖D x‖ₑ := by
    calc
      _ ≤ ∑ _index : Fin p → Fin 4,
          ∑ _out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension,
            ‖D x‖ₑ :=
        Finset.sum_le_sum (fun index _ => Finset.sum_le_sum (fun out _ => hcoef (index,out)))
      _ = _ := by simp [CoverTensorIndex,Fintype.card_prod,mul_assoc]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hB
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) enorm_ne_top))
    ((hbound (V x)).trans (_root_.mul_le_mul_right hsum B))
  rw [actualH0PhysicalReadout_norm]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,toReal_enorm,mul_assoc] using hr

theorem actualH0PhysicalReadout_normalPatch_isCompact
    (hlocal : ActualH0NormalLocalCompact S hS p V)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (W : Set (Model 4)) (hW : MeasurableSet W) (hWQ : W ⊆ Q)
    (hWsource : W ⊆ (actualNormalComplementChart S.completion (S.atlas.charts s).chart q0).source)
    (hpre : ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W ⊆ P) :
    IsCompactOperator (actualH0PhysicalReadout S p V
      (actualNormalComplementChart S.completion (S.atlas.charts s).chart q0 '' W)) := by
  let L := (actualCoverJetMap S hS q0 s P hP hPU p 0 0).comp V
  have hLc : IsCompactOperator L := actualH0CoverTensor_isCompact S hS p V hlocal q0 s P hP hPU
  obtain ⟨C,hC,hbound⟩ := actualCanonicalNormalPatch_eLpNorm_bound S hS q0 s p 0 0
    P hP hPU Q hQ W hW hWQ hWsource hpre
  apply isCompactOperator_of_norm_le_compact L _ hLc C.toReal ENNReal.toReal_nonneg
  intro x
  have hLnorm : ‖L x‖ =
      (eLpNorm (canonicalCoverTensor S hS s p 0 (V x) 0) 2 (volume.restrict P)).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2)
      (actualCoverJetMap_ae S hS q0 s P hP hPU p 0 0 (V x)))
  rw [actualH0PhysicalReadout_norm,hLnorm]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
    (canonicalCoverTensor_memLp S hS q0 s P hP hPU p 0 (V x) 0).ne) (hbound (V x))
  simpa only [ENNReal.toReal_mul] using hr

theorem actualH0_exists_compact_ordinary_neighborhood
    (hlocal : ActualH0OrdinaryLocalCompact S hS p V)
    (q : ASDGeometry.Complement S.completion) :
    ∃ A : Set (Completion.Ambient d), IsOpen A ∧ q.val ∈ A ∧
      IsCompactOperator (actualH0PhysicalReadout S p V (Subtype.val ⁻¹' A)) := by
  let e := extChartAt (𝓡 4) q
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q
  have hcenter : e q ∈ U := by
    refine ⟨mem_extChartAt_target q,?_⟩
    change e.symm (e q) ∈ (trivializationAt AdjointModel (Fiber S.bundle) q).baseSet
    rw [e.left_inv (mem_extChartAt_source q)]
    exact mem_baseSet_trivializationAt AdjointModel (Fiber S.bundle) q
  obtain ⟨C,hC,hqC,hCU⟩ := exists_compact_subset hU hcenter
  let W := e.source ∩ e ⁻¹' interior C
  have hW : IsOpen W := (continuousOn_extChartAt (I := 𝓡 4) q).isOpen_inter_preimage
    (isOpen_extChartAt_source q) isOpen_interior
  have hqW : q ∈ W := ⟨mem_extChartAt_source q,hqC⟩
  have hWC : W ⊆ e.symm '' C := by
    intro x hx
    exact ⟨e x,interior_subset hx.2,e.left_inv hx.1⟩
  let A := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) '' W
  have hA : IsOpen A := S.completion.complementOpen.isOpen.isOpenMap_subtype_val W hW
  have hpre : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' A = W :=
    Subtype.val_injective.preimage_image W
  refine ⟨A,hA,⟨q,hqW,rfl⟩,?_⟩
  rw [hpre]
  exact actualH0PhysicalReadout_isCompact_mono S p V W _ hWC
    (actualH0PhysicalReadout_ordinaryChart_isCompact S hS p V hlocal q C hC hCU)

theorem actualH0_exists_compact_normal_neighborhood
    (hlocal : ActualH0NormalLocalCompact S hS p V)
    (s : Completion.Surface d) :
    ∃ A : Set (Completion.Ambient d), IsOpen A ∧ Completion.surfaceMap d s ∈ A ∧
      IsCompactOperator (actualH0PhysicalReadout S p V (Subtype.val ⁻¹' A)) := by
  let q0 := nativeOriginalComplementAnchor S.completion
  have hpchart : Completion.surfaceMap d s ∈ (S.atlas.charts s).chart.chart.target := by
    rw [hS.atlasReduction.1 s]
    exact hS.metric.2.1.1 s
  obtain ⟨Q,hQ,hQsource,psi,hpsi,hcompact,hsub,houter,A,hA,hpA,hAe,hpsiOne⟩ :=
    actualNormalCover_ambient_patch_cutoff S.completion nu (S.atlas.charts s).chart q0
      (Completion.surfaceMap d s) hpchart univ isOpen_univ (mem_univ _)
  refine ⟨A,hA,hpA,?_⟩
  rw [hAe]
  apply actualH0PhysicalReadout_normalPatch_isCompact S hS p V hlocal q0 s
    (tsupport psi) hcompact hsub Q hQ
    (interior Q ∩ (actualNormalComplementChart S.completion (S.atlas.charts s).chart q0).source)
    (isOpen_interior.inter
      (actualNormalComplementChart S.completion (S.atlas.charts s).chart q0).open_source).measurableSet
    (fun _ hz => interior_subset hz.1) inter_subset_right
  intro z hz
  apply subset_tsupport psi
  change psi z ≠ 0
  rw [hpsiOne z hz]
  exact one_ne_zero

theorem actualH0PhysicalReadout_finite_cover_isCompact
    {I : Type*} [Fintype I]
    (U : Set (ASDGeometry.Complement S.completion)) (hU : MeasurableSet U)
    (W : I → Set (ASDGeometry.Complement S.completion))
    (hW : ∀ i, MeasurableSet (W i)) (hcover : U ⊆ ⋃ i, W i)
    (hcompact : ∀ i, IsCompactOperator (actualH0PhysicalReadout S p V (W i))) :
    IsCompactOperator (actualH0PhysicalReadout S p V U) := by
  classical
  let L := fun i => actualH0PhysicalReadout S p V (W i)
  let D := ContinuousLinearMap.pi L
  have hDc : IsCompactOperator D := isCompactOperator_finite_pi L hcompact
  apply isCompactOperator_of_norm_le_compact D _ hDc (Fintype.card I) (by positivity)
  intro x
  have hcoeff (i : I) : eLpNorm ((V x).val 0) 2 (S.measure.restrict (W i)) ≤ ‖D x‖ₑ := by
    rw [←ENNReal.ofReal_toReal ((Lp.memLp ((V x).val 0)).restrict (W i)).ne,
      ←actualH0PhysicalReadout_norm S p V (W i) x,←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (D x) i)
  have hb := restrictedLp_finite_cover S.measure ((V x).val 0) U hU
    ((Lp.memLp ((V x).val 0)).restrict U) W hW hcover
  have hs : (∑ i, eLpNorm ((V x).val 0) 2 (S.measure.restrict (W i))) ≤
      (Fintype.card I : ℝ≥0∞)*‖D x‖ₑ := by
    calc
      _ ≤ ∑ _i : I, ‖D x‖ₑ := Finset.sum_le_sum (fun i _ => hcoeff i)
      _ = _ := by simp
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) enorm_ne_top) (hb.trans hs)
  rw [actualH0PhysicalReadout_norm]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,toReal_enorm] using hr

/-- A finite ambient cover gives ONE compact physical observation.
The original H0 value is used at every step, including at the normal
patches whose ambient closures meet the removed surface. -/
theorem actualH0_ambientCompact_isCompact
    (hOrdinary : ActualH0OrdinaryLocalCompact S hS p V)
    (hNormal : ActualH0NormalLocalCompact S hS p V)
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    IsCompactOperator (actualH0PhysicalReadout S p V (Subtype.val ⁻¹' C)) := by
  classical
  letI := S.completion.ambientT2
  have hlocal (z : Completion.Ambient d) :
      ∃ A : Set (Completion.Ambient d), IsOpen A ∧ z ∈ A ∧
        IsCompactOperator (actualH0PhysicalReadout S p V (Subtype.val ⁻¹' A)) := by
    by_cases hz : z ∈ Set.range (Completion.surfaceMap d)
    · obtain ⟨s,rfl⟩ := hz
      exact actualH0_exists_compact_normal_neighborhood S hS p V hNormal s
    · exact actualH0_exists_compact_ordinary_neighborhood S hS p V hOrdinary ⟨z,hz⟩
  choose A hAo hzA hAc using (fun z : C => hlocal z.val)
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover A hAo (by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,hzA ⟨z,hz⟩⟩)
  let W (i : t) : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' A i.val
  have hW (i : t) : MeasurableSet (W i) := by
    have ho : IsOpen (W i) := (hAo i.val).preimage
      (continuous_subtype_val : Continuous
        (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d))
    exact ho.measurableSet
  have hcover : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' C ⊆
      ⋃ i : t, W i := by
    intro q hq
    obtain ⟨z,hzt,hz⟩ := Set.mem_iUnion₂.mp (ht hq)
    exact Set.mem_iUnion.mpr ⟨⟨z,hzt⟩,hz⟩
  let U : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' C
  have hUc : IsClosed U := hC.isClosed.preimage continuous_subtype_val
  have hUm : MeasurableSet U := hUc.measurableSet
  exact actualH0PhysicalReadout_finite_cover_isCompact S p V U hUm
    W hW hcover (fun i => hAc i.val)

#print axioms actualH0PhysicalReadout_ordinaryChart_isCompact
#print axioms actualH0PhysicalReadout_normalPatch_isCompact
#print axioms actualH0PhysicalReadout_finite_cover_isCompact
#print axioms actualH0_ambientCompact_isCompact
end KnotHolonomy.ContractRevision20261030.ActualH0CompactPhysicalRestriction
end
