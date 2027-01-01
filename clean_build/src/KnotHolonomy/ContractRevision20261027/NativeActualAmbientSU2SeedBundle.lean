import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeLocalGaugeRegularity
import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ContractRevision20261026.NativeActualReferencePrerequisitesBundle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Actual smooth SU(2) ambient connection on the original arbitrary E.
The literal complex, Hermitian and determinant laws are constructed.
ParallelReduction, prescribed EndReference and joint Raw remain separate duties. -/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.connection,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.connection_apply,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.connection_apply_finsum,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.connection_smooth,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.chartCoordinates,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.chartCoordinates_mdifferentiableAt,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.chartCoordinates_contMDiffOn,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.chartConnection,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.chartConnection_laws,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.chartConnection_smooth,
    `KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing.exists_smoothConnection,
    `KnotHolonomy.ContractRevision20261027.OriginalAmbientConnectionSeed.initialData,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.exists_smoothSection_nonzero,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.sectionAt,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.sectionAt_smooth,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.sectionAt_nonzero,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.domain,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.mem_domain_self,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.sectionAt_nonzero_on,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.frame,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.frame_inner,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.frame_determinant,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.frame_joint_smooth,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.coordinates_joint_smooth,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.domains_cover,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover.partitionData,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.coordinateMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.frameMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.frameMap_coordinateMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.coordinateMap_frameMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.coefficientSection,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.matrix,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.matrix_on_domain,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.matrix_contMDiffAt,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.coefficientSection_eq_matrix,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.coefficientSection_mdifferentiableAt,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.coefficientSection_contMDiffOn,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.localConnection,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.localConnection_laws,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.frameTotal_contMDiffOn,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.localConnection_smooth,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.globalConnection,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection.globalConnection_smooth,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.actual_mvfderiv_bilinear,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.actual_mvfderiv_congr,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.modelCoordinate,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.modelHermitian,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.modelHermitian_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.modelDeterminant,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.modelDeterminant_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.coordinateMap_inner,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.coordinateMap_determinant,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.coordinateMap_localConnection,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.localConnection_complexLeibniz,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.localConnection_hermitian,
    `KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility.localConnection_determinant,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.globalConnection_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.mem_domain_of_partition_support,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.globalConnection_complexLeibniz,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.physicalHermitian,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.physicalHermitian_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.physicalDeterminant,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.physicalDeterminant_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.realBilinear_weighted_sum,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.globalConnection_hermitian,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection.globalConnection_determinant,
    `KnotHolonomy.ContractRevision20261027.OriginalAmbientSU2ConnectionSeed.initialData
  ] do
    if env.contains name then
      throwError "Actual SU2 seed declaration already owned: {name}"

/- Exact frozen SOURCE-passed body: gluing006. -/
section

/-!
The actual locally finite affine sum of local connections on one fixed bundle.
The local connections are constructed by differentiating its own smooth bundle
trivializations. A subordinate smooth partition constructs a global smooth real
connection, specialized below to the original arbitrary ambient rank-two bundle.
SU(2) compatibility, parallel reduction, prescribed end behavior and analytic
transport remain the subsequent obligations of the reference construction.
-/
noncomputable section
open Bundle Function Filter Set
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing

universe uι uE uH uM uF uV
variable {ι : Type uι} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type uV} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (ρ : SmoothPartitionOfUnity ι I M) (U : ι → Set M)
  (hρ : ρ.IsSubordinate U)
  (cov : ι → (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x))
  (hcov : ∀ i, IsCovariantDerivativeOn F (cov i) (U i))

/-- The sum is taken in the original fiber Hom(TM,V), at every original point. -/
def connection : CovariantDerivative I F V where
  toFun σ x := ∑ i ∈ ρ.finsupport x, ρ i x • cov i σ x
  isCovariantDerivativeOnUniv := {
    add := by
      intro σ τ x hσ hτ hx
      change (∑ i ∈ ρ.finsupport x, ρ i x • cov i (σ + τ) x) = _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hxU : x ∈ U i := hρ i (subset_closure ((ρ.mem_finsupport x).mp hi))
      rw [(hcov i).add hσ hτ hxU, smul_add]
    leibniz := by
      intro σ g x hσ hg hx
      change (∑ i ∈ ρ.finsupport x, ρ i x • cov i (g • σ) x) = _
      calc
        _ = ∑ i ∈ ρ.finsupport x,
            (g x • (ρ i x • cov i σ x) +
              ρ i x • (d% g x).smulRight (σ x)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hxU : x ∈ U i := hρ i (subset_closure ((ρ.mem_finsupport x).mp hi))
          rw [(hcov i).leibniz hσ hg hxU, smul_add, smul_comm (ρ i x) (g x)]
        _ = g x • (∑ i ∈ ρ.finsupport x, ρ i x • cov i σ x) +
            (∑ i ∈ ρ.finsupport x, ρ i x) • (d% g x).smulRight (σ x) := by
          rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
        _ = _ := by rw [ρ.sum_finsupport x (mem_univ x), one_smul]
  }

theorem connection_apply (σ : Π x : M, V x) (x : M) :
    connection ρ U hρ cov hcov σ x =
      ∑ i ∈ ρ.finsupport x, ρ i x • cov i σ x := rfl

theorem connection_apply_finsum (σ : Π x : M, V x) (x : M) :
    connection ρ U hρ cov hcov σ x = ∑ᶠ i, ρ i x • cov i σ x := by
  exact ρ.sum_finsupport_smul_eq_finsum x (fun i (_ : M) => cov i σ x)

/-- Smoothness is proved on the same Hom bundle, using the genuine locally
finite support. No finite cover of the noncompact ends is substituted. -/
theorem connection_smooth (hU : ∀ i, IsOpen (U i))
    (hsm : ∀ i, ContMDiffCovariantDerivativeOn F ∞ (cov i) (U i)) :
    CovariantDerivative.ContMDiffCovariantDerivative (connection ρ U hρ cov hcov) ∞ := by
  refine ⟨⟨?_⟩⟩
  intro σ hσ
  have hterm (i : ι) :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun x => (⟨x, ρ i x • cov i σ x⟩ :
          TotalSpace (E →L[ℝ] F) (fun x => TangentSpace I x →L[ℝ] V x))) := by
    exact ((ρ i).contMDiff.contMDiffOn).smul_section_of_tsupport (hU i) (hρ i)
      ((hsm i).contMDiff (hσ.mono (subset_univ _)))
  have hfinite : LocallyFinite (fun i => {x : M | ρ i x • cov i σ x ≠ 0}) := by
    apply ρ.locallyFinite.subset
    intro i x hx
    by_contra hz
    exact hx (by simp [show ρ i x = 0 from notMem_support.mp hz])
  have hsum := ContMDiff.finsum_section_of_locallyFinite hfinite hterm
  apply hsum.contMDiffOn.congr
  intro x hx
  congr 1
  exact connection_apply_finsum ρ U hρ cov hcov σ x

section ActualChartConnections

variable (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
  [MemTrivializationAtlas e]

/-- Actual coordinates of a section, totalized by the original bundle map. -/
def chartCoordinates (σ : Π x : M, V x) (x : M) : F :=
  e.continuousLinearMapAt ℝ x (σ x)

theorem chartCoordinates_mdifferentiableAt (σ : Π x : M, V x) {x : M}
    (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (chartCoordinates e σ) x := by
  apply ((e.mdifferentiableAt_section_iff I σ hx).mp hσ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy (σ y)

theorem chartCoordinates_contMDiffOn (σ : Π x : M, V x)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) e.baseSet) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (chartCoordinates e σ) e.baseSet := by
  apply ((e.contMDiffOn_section_baseSet_iff (IB := I)).mp hσ).congr
  intro y hy
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy (σ y)

/-- Differentiate in the actual chart and return to the same original fiber. -/
def chartConnection (σ : Π x : M, V x) (x : M) :
    TangentSpace I x →L[ℝ] V x :=
  (e.symmL ℝ x).comp (mvfderiv I (chartCoordinates e σ) x)

theorem chartConnection_laws : IsCovariantDerivativeOn F (chartConnection (I := I) e)
    e.baseSet where
  add := by
    intro σ τ x hσ hτ hx
    have heq : chartCoordinates e (σ + τ) = chartCoordinates e σ + chartCoordinates e τ := by
      funext y
      exact map_add (e.continuousLinearMapAt ℝ y) (σ y) (τ y)
    simp only [chartConnection, heq,
      mvfderiv_add (chartCoordinates_mdifferentiableAt e σ hx hσ)
        (chartCoordinates_mdifferentiableAt e τ hx hτ), ContinuousLinearMap.comp_add]
  leibniz := by
    intro σ g x hσ hg hx
    have heq : chartCoordinates e (g • σ) = g • chartCoordinates e σ := by
      funext y
      exact map_smul (e.continuousLinearMapAt ℝ y) (g y) (σ y)
    simp only [chartConnection, heq,
      mvfderiv_smul hg (chartCoordinates_mdifferentiableAt e σ hx hσ)]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul]
    rw [show e.symmL ℝ x (chartCoordinates e σ x) = σ x from
      e.symmL_continuousLinearMapAt hx (σ x)]

end ActualChartConnections

section HomEvaluation

variable [FiniteDimensional ℝ E]

/-- A local smooth evaluation on the actual tangent bundle determines smoothness
of the same Hom(TM,V) section. Both source and target bundle charts are retained. -/
theorem homSection_contMDiffOn_of_evaluation (s : Set M) (hs : IsOpen s)
    (A : (x : M) → TangentSpace I x →L[ℝ] V x)
    (hA : ContMDiffOn I.tangent (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TangentBundle I M => (⟨z.proj, A z.proj z.2⟩ : TotalSpace F V))
      ((fun z : TangentBundle I M => z.proj) ⁻¹' s)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x => (⟨x, A x⟩ : TotalSpace (E →L[ℝ] F)
        (fun x => TangentSpace I x →L[ℝ] V x))) s := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
    (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace I) F V x y x y (A y)) x
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro w
  let et := trivializationAt E (TangentSpace I (M := M)) x
  have hxt : x ∈ et.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have he : ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent ∞
      et.toOpenPartialHomeomorph.symm (x, w) :=
    (et.contMDiffOn_symm (IB := I) (n := ∞)).contMDiffAt
      (et.open_target.mem_nhds (et.mem_target.mpr hxt))
  have hframe := he.comp x (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
  have hsopen : IsOpen ((fun z : TangentBundle I M => z.proj) ⁻¹' s) :=
    hs.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  have hmem : et.toOpenPartialHomeomorph.symm (x, w) ∈
      ((fun z : TangentBundle I M => z.proj) ⁻¹' s) := by
    have ht : (x, w) ∈ et.target := et.mem_target.mpr hxt
    simpa only [Set.mem_preimage, et.proj_symm_apply ht] using hx
  have hvalue := ((hA _ hmem).contMDiffAt (hsopen.mem_nhds hmem)).comp x hframe
  have hv : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, A y (et.symmL ℝ y w)⟩ : TotalSpace F V)) x := by
    apply hvalue.congr_of_eventuallyEq
    filter_upwards [et.open_baseSet.mem_nhds hxt] with y hy
    simpa only [Function.comp_apply, id_eq, et.symmL_apply hy] using
      congrArg (fun z : TangentBundle I M =>
        (⟨z.proj, A z.proj z.2⟩ : TotalSpace F V)) (et.mk_symm hy w)
  have hc := (Bundle.contMDiffAt_section x).mp hv
  apply hc.congr_of_eventuallyEq
  let ev := trivializationAt F V x
  have hxv : x ∈ ev.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  filter_upwards [ev.open_baseSet.mem_nhds hxv] with y hy
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ ev hy _

end HomEvaluation

section ActualSmoothConnection

variable [FiniteDimensional ℝ E]
  (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
  [MemTrivializationAtlas e]

theorem chartConnection_smooth :
    ContMDiffCovariantDerivativeOn F ∞ (chartConnection (I := I) e) e.baseSet := by
  refine ⟨?_⟩
  intro σ hσ
  have hc : ContMDiffOn I 𝓘(ℝ, F) ∞ (chartCoordinates e σ) e.baseSet :=
    chartCoordinates_contMDiffOn e σ (by simpa using hσ)
  have hd := KnotHolonomy.Dots.Development.FlatCorrespondence.native_mvfderiv_evaluation_contMDiffOn
    I e.baseSet e.open_baseSet (chartCoordinates e σ) hc
  have hp : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  have hpair := hp.contMDiffOn.prodMk hd
  have hs := (e.contMDiffOn_symm (IB := I) (n := ∞)).comp hpair (by
    intro z hz
    exact e.mem_target.mpr hz)
  apply homSection_contMDiffOn_of_evaluation e.baseSet e.open_baseSet
    (chartConnection (I := I) e σ)
  apply hs.congr
  intro z hz
  change (⟨z.proj, e.symmL ℝ z.proj (mvfderiv I (chartCoordinates e σ) z.proj z.2)⟩ :
    TotalSpace F V) = e.toOpenPartialHomeomorph.symm
      (z.proj, mvfderiv I (chartCoordinates e σ) z.proj z.2)
  rw [e.symmL_apply hz, e.mk_symm hz]

omit e [MemTrivializationAtlas e] in
/-- A smooth native connection on the given bundle, constructed from its own
smooth trivializations and a locally finite partition. This is existence of a
real connection only; SU(2) compatibility, prescribed ends and parallel reduction
remain distinct obligations of the reference construction. -/
theorem exists_smoothConnection [T2Space M] [SigmaCompactSpace M] :
    ∃ A : CovariantDerivative I F V,
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ := by
  let U : M → Set M := fun x => (trivializationAt F V x).baseSet
  have hU : ∀ x, IsOpen (U x) := fun x => (trivializationAt F V x).open_baseSet
  have hcover : (univ : Set M) ⊆ ⋃ x, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, FiberBundle.mem_baseSet_trivializationAt F V x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU hcover
  let cov := fun x => chartConnection (I := I) (trivializationAt F V x)
  have hcov : ∀ x, IsCovariantDerivativeOn F (cov x) (U x) :=
    fun x => chartConnection_laws (trivializationAt F V x)
  refine ⟨connection ρ U hρ cov hcov, ?_⟩
  exact connection_smooth ρ U hρ cov hcov hU
    (fun x => chartConnection_smooth (trivializationAt F V x))

end ActualSmoothConnection

end KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing

namespace KnotHolonomy.ContractRevision20261027.OriginalAmbientConnectionSeed
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open ASDSectors

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Actual smooth real connection on the original arbitrary ambient rank-two
bundle. No splitting or global trivialization is imposed. The remaining SU(2),
parallel-reduction and prescribed-end requirements are not claimed here. -/
def initialData (E : FramedSU2Bundle.{u} d G) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) _
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have hex := NativeSmoothConnectionGluing.exists_smoothConnection
    (I := 𝓡 4) (F := SU2Model) (V := E.AmbientFiber)
  exact (⟨Classical.choose hex, Classical.choose_spec hex⟩ :
    {A : ASDReference.AmbientConnection E //
      CovariantDerivative.ContMDiffCovariantDerivative A ∞})

end KnotHolonomy.ContractRevision20261027.OriginalAmbientConnectionSeed


end -- original noncomputable section
end -- isolated source body

/- Exact frozen SOURCE-passed body: cover003. -/
section

/-!
Actual unitary local frames covering the original arbitrary rank-two bundle.
At each original point, a bump of its own atlas frame gives a GLOBAL smooth
section nonzero at that point. Its actual nonzero locus carries the already
constructed determinant-one unitary coordinates. A locally finite partition
is then subordinate to these genuine domains. No global nonzero section,
global trivialization, or pre-existing connection is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualFramedEndProjectors NativeActualSectionUnitaryFrame
open NativeActualSectionUnitaryFrameRegularity

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M)

/-- A smooth section of the SAME bundle, nonzero at the prescribed point. -/
theorem exists_smoothSection_nonzero (x : M) :
    ∃ σ : (y : M) → B.Fiber y,
      ContMDiff (𝓡 4) IF ∞
        (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)) ∧ σ x ≠ 0 := by
  let e := trivializationAt SU2Model B.Fiber x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hd : Disjoint e.baseSetᶜ ({x} : Set M) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    exact hy (by simpa only [Set.mem_singleton_iff.mp hyx] using hx)
  obtain ⟨b, hbzero, hbone, hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      e.open_baseSet.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : M → ℝ) ⊆ e.baseSet := by
    intro y hy
    by_contra hout
    have he : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  let v : SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have hframe : ContMDiffOn (𝓡 4) IF ∞
      (fun y => (⟨y, e.symmL ℂ y v⟩ : TotalSpace SU2Model B.Fiber)) e.baseSet :=
    (actualFrameInverseTotal_contMDiffOn B e).comp
      (contMDiffOn_id.prodMk
        (contMDiffOn_const : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
          (fun _ : M => v) e.baseSet)) (fun y hy => hy)
  have hσ : ContMDiff (𝓡 4) IF ∞
      (fun y => (⟨y, b y • e.symmL ℂ y v⟩ : TotalSpace SU2Model B.Fiber)) :=
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn
      e.open_baseSet hbsupp hframe
  refine ⟨fun y => b y • e.symmL ℂ y v, hσ, ?_⟩
  have hone : ∀ᶠ y in 𝓝 x, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  change b x • e.symmL ℂ x v ≠ 0
  rw [hone.self_of_nhds, one_smul]
  intro hz
  have hv : v = 0 := by
    have h : e.continuousLinearMapAt ℂ x (e.symmL ℂ x v) = v :=
      e.continuousLinearMapAt_symmL hx v
    rw [hz, map_zero] at h
    exact h.symm
  exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0 hv

/-- Each choice is made from the proved bump construction, separately at x. -/
def sectionAt (x : M) (y : M) : B.Fiber y :=
  (exists_smoothSection_nonzero B x).choose y

theorem sectionAt_smooth (x : M) : ContMDiff (𝓡 4) IF ∞
    (fun y => (⟨y, sectionAt B x y⟩ : TotalSpace SU2Model B.Fiber)) :=
  (exists_smoothSection_nonzero B x).choose_spec.1

theorem sectionAt_nonzero (x : M) : sectionAt B x x ≠ 0 :=
  (exists_smoothSection_nonzero B x).choose_spec.2

/-- These domains use the original norm and actual sections. -/
def domain (x : M) : TopologicalSpace.Opens M :=
  ⟨{y | 0 < ‖sectionAt B x y‖ ^ 2},
    isOpen_lt continuous_const
      (B.normSquare_smooth.comp (sectionAt_smooth B x)).continuous⟩

theorem mem_domain_self (x : M) : x ∈ domain B x :=
  sq_pos_of_pos (norm_pos_iff.mpr (sectionAt_nonzero B x))

theorem sectionAt_nonzero_on (x : M) (q : domain B x) : sectionAt B x q.val ≠ 0 := by
  intro hz
  have h := q.property
  change 0 < ‖sectionAt B x q.val‖ ^ 2 at h
  simpa only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), lt_self_iff_false] using h

def coordinates (x : M) (q : domain B x) : B.Fiber q.val ≃ₗᵢ[ℂ] SU2Model :=
  actualNativeUnitCoordinates B q.val
    (actualNativeSectionWeight B (sectionAt B x) (domain B x) q • sectionAt B x q.val)
    (actualNativeSectionWeight_norm B (sectionAt B x) (domain B x)
      (sectionAt_nonzero_on B x) q)

def frame (x : M) (q : domain B x) : SU2Model ≃ₗᵢ[ℂ] B.Fiber q.val :=
  (coordinates B x q).symm

theorem frame_inner (x : M) (q : domain B x) (v w : SU2Model) :
    inner ℂ (frame B x q v) (frame B x q w) = inner ℂ v w :=
  (frame B x q).inner_map_map v w

theorem frame_determinant (x : M) (q : domain B x) (v w : SU2Model) :
    B.determinant q.val ![frame B x q v, frame B x q w] =
      v 0 * w 1 - v 1 * w 0 :=
  actualNativeUnitFrame_determinant B q.val _ _ v w

theorem frame_joint_smooth (x : M) :
    let U := domain B x
    let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
    ContMDiff IF IF ∞
      (fun z : U × SU2Model =>
        (⟨z.1, frame B x z.1 z.2⟩ : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber))) :=
  actualNativeSectionFrame_total_contMDiff B (sectionAt B x) (sectionAt_smooth B x)
    (domain B x) (sectionAt_nonzero_on B x)

theorem coordinates_joint_smooth (x : M) :
    let U := domain B x
    let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
    ContMDiff IF IF ∞
      (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
        (z.proj, coordinates B x z.proj z.snd)) :=
  actualNativeSectionCoordinates_total_contMDiff B (sectionAt B x) (sectionAt_smooth B x)
    (domain B x) (sectionAt_nonzero_on B x)

theorem domains_cover : (univ : Set M) ⊆ ⋃ x, (domain B x : Set M) := by
  intro y hy
  exact mem_iUnion.mpr ⟨y, mem_domain_self B y⟩

/-- A genuine locally finite partition on the whole original base. -/
def partitionData : {ρ : SmoothPartitionOfUnity M (𝓡 4) M //
    ρ.IsSubordinate (fun x => (domain B x : Set M))} := by
  have h := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ
    (fun x => (domain B x : Set M)) (fun x => (domain B x).isOpen) (domains_cover B)
  exact ⟨h.choose, h.choose_spec⟩

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientUnitaryCover

end -- original noncomputable section
end -- isolated source body

/- Exact frozen SOURCE-passed body: local003. -/
section

/-!
The local connections are the literal derivatives in the unitary frames which
were constructed on the same original bundle. Their domains and the locally
finite partition are actual outputs, not new reference-existence assumptions.
This file constructs the resulting native smooth real connection. Its complex,
Hermitian, determinant, reduction and prescribed-end laws are separate steps.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualSectionUnitaryFrame NativeActualSectionUnitaryFrameRegularity
open KnotHolonomy.ContractRevision20261027

namespace KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection
universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M)
open NativeActualAmbientUnitaryCover

/-- Totalized coefficient map; only interior-domain values are differentiated. -/
def coordinateMap (x y : M) : B.Fiber y →L[ℂ] SU2Model := by
  classical
  exact if hy : y ∈ domain B x then
    (coordinates B x ⟨y, hy⟩).toContinuousLinearEquiv.toContinuousLinearMap else 0

def frameMap (x y : M) : SU2Model →L[ℂ] B.Fiber y := by
  classical
  exact if hy : y ∈ domain B x then
    (frame B x ⟨y, hy⟩).toContinuousLinearEquiv.toContinuousLinearMap else 0

theorem frameMap_coordinateMap (x y : M) (hy : y ∈ domain B x) (v : B.Fiber y) :
    frameMap B x y (coordinateMap B x y v) = v := by
  simp only [frameMap, coordinateMap, dif_pos hy]
  exact (coordinates B x ⟨y, hy⟩).symm_apply_apply v

theorem coordinateMap_frameMap (x y : M) (hy : y ∈ domain B x) (v : SU2Model) :
    coordinateMap B x y (frameMap B x y v) = v := by
  simp only [frameMap, coordinateMap, dif_pos hy]
  exact (coordinates B x ⟨y, hy⟩).apply_symm_apply v

def coefficientSection (x : M) (σ : (y : M) → B.Fiber y) (y : M) : SU2Model :=
  coordinateMap B x y (σ y)

section Matrix
variable (x : M)
  (e : Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
  [MemTrivializationAtlas e]

/-- Coefficients in an actual original atlas chart, restricted to real scalars. -/
def matrix (y : M) : SU2Model →L[ℝ] SU2Model :=
  ((coordinateMap B x y).comp (e.symmL ℂ y)).restrictScalars ℝ

theorem matrix_on_domain (q : domain B x) :
    matrix B x e q.val = actualNativeSectionMatrix B (sectionAt B x) (domain B x) e q := by
  apply ContinuousLinearMap.ext
  intro v
  change coordinateMap B x q.val (e.symmL ℂ q.val v) =
    actualNativeDeterminantCoordinates B q.val
      (actualNativeSectionWeight B (sectionAt B x) (domain B x) q • sectionAt B x q.val)
      (e.symmL ℂ q.val v)
  rw [coordinateMap, dif_pos q.property]
  rfl

theorem matrix_contMDiffAt {y : M} (hy : y ∈ domain B x) (he : y ∈ e.baseSet) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞ (matrix B x e) y := by
  apply (contMDiffAt_subtype_iff (U := domain B x) (x := ⟨y, hy⟩)).mp
  have h := actualNativeSectionMatrix_contMDiffAt B (sectionAt B x)
    (sectionAt_smooth B x) (domain B x) (sectionAt_nonzero_on B x) e ⟨y, hy⟩ he
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (matrix_on_domain B x e)

theorem coefficientSection_eq_matrix (σ : (y : M) → B.Fiber y) {y : M}
    (he : y ∈ e.baseSet) :
    coefficientSection B x σ y = matrix B x e y (e (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)).2 := by
  change coordinateMap B x y (σ y) =
    coordinateMap B x y (e.symmL ℂ y (e (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)).2)
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e he (σ y),
    e.symmL_continuousLinearMapAt he (σ y)]

end Matrix

theorem coefficientSection_mdifferentiableAt (x : M) (σ : (y : M) → B.Fiber y)
    {y : M} (hy : y ∈ domain B x)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) y) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (coefficientSection B x σ) y := by
  let e := trivializationAt SU2Model B.Fiber y
  have he : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := (e.mdifferentiableAt_section_iff (𝓡 4) σ he).mp hσ
  have hA := (matrix_contMDiffAt B x e hy he).mdifferentiableAt (by simp)
  apply (hA.clm_apply hc).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with z hz
  exact coefficientSection_eq_matrix B x e σ hz

theorem coefficientSection_contMDiffOn (x : M) (σ : (y : M) → B.Fiber y)
    (hσ : ContMDiffOn (𝓡 4) IF ∞
      (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) (domain B x)) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (coefficientSection B x σ) (domain B x) := by
  intro y hy
  let e := trivializationAt SU2Model B.Fiber y
  have he : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hσat := (hσ y hy).contMDiffAt ((domain B x).isOpen.mem_nhds hy)
  have hc := ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber))
    (x₀ := y) (e.mem_source.mpr he)).mp hσat).2
  apply ContMDiffAt.contMDiffWithinAt
  apply ((matrix_contMDiffAt B x e hy he).clm_apply hc).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with z hz
  exact coefficientSection_eq_matrix B x e σ hz

/-- The literal flat derivative in the actual locally constructed unitary frame. -/
def localConnection (x : M) (σ : (y : M) → B.Fiber y) (y : M) :
    TangentSpace (𝓡 4) y →L[ℝ] B.Fiber y :=
  ((frameMap B x y).restrictScalars ℝ).comp (mvfderiv (𝓡 4) (coefficientSection B x σ) y)

theorem localConnection_laws (x : M) :
    IsCovariantDerivativeOn SU2Model (localConnection B x) (domain B x) where
  add := by
    intro σ τ y hσ hτ hy
    have heq : coefficientSection B x (σ + τ) =
        coefficientSection B x σ + coefficientSection B x τ := by
      funext z
      exact map_add (coordinateMap B x z) (σ z) (τ z)
    simp only [localConnection, heq,
      mvfderiv_add (coefficientSection_mdifferentiableAt B x σ hy hσ)
        (coefficientSection_mdifferentiableAt B x τ hy hτ), ContinuousLinearMap.comp_add]
  leibniz := by
    intro σ g y hσ hg hy
    have heq : coefficientSection B x (g • σ) = g • coefficientSection B x σ := by
      funext z
      exact map_smul ((coordinateMap B x z).restrictScalars ℝ) (g z) (σ z)
    simp only [localConnection, heq,
      mvfderiv_smul hg (coefficientSection_mdifferentiableAt B x σ hy hσ)]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul]
    change g y • frameMap B x y (mvfderiv (𝓡 4) (coefficientSection B x σ) y v) +
        (mvfderiv (𝓡 4) g y v) • frameMap B x y (coefficientSection B x σ y) =
      g y • frameMap B x y (mvfderiv (𝓡 4) (coefficientSection B x σ) y v) +
        (mvfderiv (𝓡 4) g y v) • σ y
    rw [show frameMap B x y (coefficientSection B x σ y) = σ y from
      frameMap_coordinateMap B x y hy (σ y)]

theorem frameTotal_contMDiffOn (x : M) :
    ContMDiffOn IF IF ∞
      (fun z : M × SU2Model => (⟨z.1, frameMap B x z.1 z.2⟩ : TotalSpace SU2Model B.Fiber))
      (Prod.fst ⁻¹' (domain B x : Set M)) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  let e := trivializationAt SU2Model B.Fiber z.1
  have he : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hC := matrix_contMDiffAt B x e hz he
  have hinvert : (matrix B x e z.1).IsInvertible := by
    rw [matrix_on_domain B x e ⟨z.1, hz⟩]
    exact actualNativeSectionMatrix_isInvertible B (sectionAt B x) (domain B x)
      (sectionAt_nonzero_on B x) e ⟨z.1, hz⟩ he
  have hi := hinvert.contDiffAt_map_inverse.contMDiffAt.comp z.1 hC
  have hcoord := (hi.comp z
    (contMDiffAt_fst : ContMDiffAt IF (𝓡 4) ∞ (Prod.fst : M × SU2Model → M) z)).clm_apply
      (contMDiffAt_snd : ContMDiffAt IF 𝓘(ℝ, SU2Model) ∞ (Prod.snd : M × SU2Model → SU2Model) z)
  apply (e.contMDiffAt_iff (IM := IF) (IB := 𝓡 4) (n := ∞)
    (f := fun r : M × SU2Model =>
      (⟨r.1, frameMap B x r.1 r.2⟩ : TotalSpace SU2Model B.Fiber))
    (x₀ := z) (e.mem_source.mpr he)).mpr
  refine ⟨contMDiffAt_fst, ?_⟩
  apply hcoord.congr_of_eventuallyEq
  have hU : ∀ᶠ r : M × SU2Model in 𝓝 z, r.1 ∈ domain B x :=
    ((domain B x).isOpen.preimage continuous_fst).mem_nhds hz
  have hE : ∀ᶠ r : M × SU2Model in 𝓝 z, r.1 ∈ e.baseSet :=
    (e.open_baseSet.preimage continuous_fst).mem_nhds he
  filter_upwards [hU, hE] with r hrU hrE
  change (e (⟨r.1, frameMap B x r.1 r.2⟩ : TotalSpace SU2Model B.Fiber)).2 =
    (matrix B x e r.1).inverse r.2
  rw [matrix_on_domain B x e ⟨r.1, hrU⟩]
  simp only [frameMap, dif_pos hrU]
  exact (actualNativeSectionMatrix_inverse_apply B (sectionAt B x) (domain B x)
    (sectionAt_nonzero_on B x) e ⟨r.1, hrU⟩ hrE r.2).symm

theorem localConnection_smooth (x : M) :
    ContMDiffCovariantDerivativeOn SU2Model ∞ (localConnection B x) (domain B x) := by
  refine ⟨?_⟩
  intro σ hσ
  have hc := coefficientSection_contMDiffOn B x σ (by simpa using hσ)
  have hd := KnotHolonomy.Dots.Development.FlatCorrespondence.native_mvfderiv_evaluation_contMDiffOn
    (𝓡 4) (domain B x) (domain B x).isOpen (coefficientSection B x σ) hc
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun z : TangentBundle (𝓡 4) M => z.proj) := Bundle.contMDiff_proj (TangentSpace (𝓡 4))
  have hs := (frameTotal_contMDiffOn B x).comp (hp.contMDiffOn.prodMk hd)
    (fun z hz => hz)
  apply NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation
    (domain B x) (domain B x).isOpen (localConnection B x σ)
  exact hs

def globalConnection : CovariantDerivative (𝓡 4) SU2Model B.Fiber :=
  NativeSmoothConnectionGluing.connection (partitionData B).val
    (fun x => (domain B x : Set M)) (partitionData B).property
    (localConnection B) (localConnection_laws B)

theorem globalConnection_smooth :
    CovariantDerivative.ContMDiffCovariantDerivative (globalConnection B) ∞ :=
  NativeSmoothConnectionGluing.connection_smooth (partitionData B).val
    (fun x => (domain B x : Set M)) (partitionData B).property
    (localConnection B) (localConnection_laws B) (fun x => (domain B x).isOpen)
    (localConnection_smooth B)

end KnotHolonomy.ContractRevision20261027.NativeActualUnitaryLocalConnection

end -- original noncomputable section
end -- isolated source body

/- Exact frozen SOURCE-passed body: compatibility005. -/
section

/-! Literal complex, Hermitian and determinant laws for the constructed local
connections, with the original norm, determinant and real tangent vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261027

namespace KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility
universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
open NativeActualAmbientUnitaryCover NativeActualUnitaryLocalConnection

theorem actual_mvfderiv_bilinear {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b : E →L[ℝ] F →L[ℝ] G) (f : M → E) (g : M → F) (y : M)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) f y)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) g y) (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => b (f z) (g z)) y v =
      b (f y) (mvfderiv (𝓡 4) g y v) + b (mvfderiv (𝓡 4) f y v) (g y) := by
  have hk := b.isBoundedBilinearMap.hasFDerivAt (f y, g y)
  have hc := mvfderiv_comp y hk.differentiableAt.mdifferentiableAt (hf.prodMk_space hg)
  rw [mvfderiv_eq_fderiv, hk.fderiv] at hc
  have hd := congrArg (fun L => L v) hc
  simp only [ContinuousLinearMap.comp_apply] at hd
  have hprod : mfderiv (𝓡 4) 𝓘(ℝ, E × F) (fun z => (f z, g z)) y =
      (mfderiv (𝓡 4) 𝓘(ℝ, E) f y).prod (mfderiv (𝓡 4) 𝓘(ℝ, F) g y) := by
    have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E × F) (fun z => (f z, g z)) y
        ((mfderiv (𝓡 4) 𝓘(ℝ, E) f y).prod (mfderiv (𝓡 4) 𝓘(ℝ, F) g y)) := by
      constructor
      · exact hf.continuousAt.prodMk hg.continuousAt
      · simpa using! hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2
    exact hp.mfderiv
  rw [hprod] at hd
  exact hd

theorem actual_mvfderiv_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} {y : M} (h : f =ᶠ[𝓝 y] g) :
    mvfderiv (𝓡 4) f y = mvfderiv (𝓡 4) g y := by
  unfold mvfderiv
  rw [h.mfderiv_eq, h.self_of_nhds]
  apply ContinuousLinearMap.ext
  intro v
  rfl

def modelCoordinate (i : Fin 2) : SU2Model →L[ℝ] ℂ :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).restrictScalars ℝ

def modelHermitian : SU2Model →L[ℝ] SU2Model →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (Complex.conjCLE.toContinuousLinearMap.comp (modelCoordinate 0)) (modelCoordinate 0) +
  (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (Complex.conjCLE.toContinuousLinearMap.comp (modelCoordinate 1)) (modelCoordinate 1)

theorem modelHermitian_apply (v w : SU2Model) : modelHermitian v w = inner ℂ v w := by
  simp [modelHermitian, modelCoordinate, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, mul_comm]

def modelDeterminant : SU2Model →L[ℝ] SU2Model →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (modelCoordinate 0) (modelCoordinate 1) -
  (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (modelCoordinate 1) (modelCoordinate 0)

theorem modelDeterminant_apply (v w : SU2Model) :
    modelDeterminant v w = v 0 * w 1 - v 1 * w 0 := rfl

variable (B : NativeSU2Bundle.{u} M)

theorem coordinateMap_inner (x y : M) (hy : y ∈ domain B x) (v w : B.Fiber y) :
    inner ℂ (coordinateMap B x y v) (coordinateMap B x y w) = inner ℂ v w := by
  simp only [coordinateMap, dif_pos hy]
  exact (coordinates B x ⟨y, hy⟩).inner_map_map v w

theorem coordinateMap_determinant (x y : M) (hy : y ∈ domain B x) (v w : B.Fiber y) :
    modelDeterminant (coordinateMap B x y v) (coordinateMap B x y w) =
      B.determinant y ![v, w] := by
  have h := frame_determinant B x ⟨y, hy⟩
    (coordinates B x ⟨y, hy⟩ v) (coordinates B x ⟨y, hy⟩ w)
  rw [modelDeterminant_apply]
  simp only [coordinateMap, dif_pos hy]
  change (coordinates B x ⟨y, hy⟩ v) 0 * (coordinates B x ⟨y, hy⟩ w) 1 -
    (coordinates B x ⟨y, hy⟩ v) 1 * (coordinates B x ⟨y, hy⟩ w) 0 = _
  simpa only [frame, LinearIsometryEquiv.symm_apply_apply] using h.symm

theorem coordinateMap_localConnection (x y : M) (hy : y ∈ domain B x)
    (σ : (z : M) → B.Fiber z) (v : TangentSpace (𝓡 4) y) :
    coordinateMap B x y (localConnection B x σ y v) =
      mvfderiv (𝓡 4) (coefficientSection B x σ) y v := by
  exact coordinateMap_frameMap B x y hy _

theorem localConnection_complexLeibniz (x y : M) (hy : y ∈ domain B x)
    (f : M → ℂ) (σ : (z : M) → B.Fiber z)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f y)
    (hσ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (v : TangentSpace (𝓡 4) y) :
    localConnection B x (fun z => f z • σ z) y v =
      f y • localConnection B x σ y v + (mvfderiv (𝓡 4) f y v) • σ y := by
  have heq : coefficientSection B x (fun z => f z • σ z) =
      fun z => f z • coefficientSection B x σ z := by
    funext z
    exact map_smul (coordinateMap B x z) (f z) (σ z)
  have hd := actual_mvfderiv_bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    f (coefficientSection B x σ) y hf
    (coefficientSection_mdifferentiableAt B x σ hy hσ) v
  simp only [ContinuousLinearMap.lsmul_apply] at hd
  change frameMap B x y (mvfderiv (𝓡 4) (coefficientSection B x (fun z => f z • σ z)) y v) = _
  rw [heq, hd, map_add, map_smul, map_smul]
  rw [show frameMap B x y (coefficientSection B x σ y) = σ y from
    frameMap_coordinateMap B x y hy (σ y)]
  rfl

theorem localConnection_hermitian (x y : M) (hy : y ∈ domain B x)
    (σ τ : (z : M) → B.Fiber z)
    (hσ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (hτ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, τ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => inner ℂ (σ z) (τ z)) y v =
      inner ℂ (localConnection B x σ y v) (τ y) + inner ℂ (σ y) (localConnection B x τ y v) := by
  have heq : (fun z => inner ℂ (σ z) (τ z)) =ᶠ[𝓝 y]
      (fun z => modelHermitian (coefficientSection B x σ z) (coefficientSection B x τ z)) := by
    filter_upwards [(domain B x).isOpen.mem_nhds hy] with z hz
    exact ((modelHermitian_apply _ _).trans (coordinateMap_inner B x z hz (σ z) (τ z))).symm
  rw [actual_mvfderiv_congr heq]
  have hd := actual_mvfderiv_bilinear modelHermitian
    (coefficientSection B x σ) (coefficientSection B x τ) y
    (coefficientSection_mdifferentiableAt B x σ hy hσ)
    (coefficientSection_mdifferentiableAt B x τ hy hτ) v
  rw [hd]
  rw [← coordinateMap_inner B x y hy (localConnection B x σ y v) (τ y),
    ← coordinateMap_inner B x y hy (σ y) (localConnection B x τ y v),
    coordinateMap_localConnection B x y hy σ v, coordinateMap_localConnection B x y hy τ v]
  simp only [modelHermitian_apply, coefficientSection]
  exact add_comm _ _

theorem localConnection_determinant (x y : M) (hy : y ∈ domain B x)
    (σ τ : (z : M) → B.Fiber z)
    (hσ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (hτ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, τ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => B.determinant z ![σ z, τ z]) y v =
      B.determinant y ![localConnection B x σ y v, τ y] +
        B.determinant y ![σ y, localConnection B x τ y v] := by
  have heq : (fun z => B.determinant z ![σ z, τ z]) =ᶠ[𝓝 y]
      (fun z => modelDeterminant (coefficientSection B x σ z) (coefficientSection B x τ z)) := by
    filter_upwards [(domain B x).isOpen.mem_nhds hy] with z hz
    exact (coordinateMap_determinant B x z hz (σ z) (τ z)).symm
  rw [actual_mvfderiv_congr heq]
  rw [actual_mvfderiv_bilinear modelDeterminant
    (coefficientSection B x σ) (coefficientSection B x τ) y
    (coefficientSection_mdifferentiableAt B x σ hy hσ)
    (coefficientSection_mdifferentiableAt B x τ hy hτ) v]
  rw [← coordinateMap_determinant B x y hy (localConnection B x σ y v) (τ y),
    ← coordinateMap_determinant B x y hy (σ y) (localConnection B x τ y v),
    coordinateMap_localConnection B x y hy σ v, coordinateMap_localConnection B x y hy τ v]
  exact add_comm _ _

end KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility

end -- original noncomputable section
end -- isolated source body

/- Exact frozen SOURCE-passed body: global001. -/
section

/-! Affine gluing preserves the three literal SU(2) connection laws on the
original arbitrary ambient bundle. The actual local data and partition are
the already constructed ones; reduction and prescribed ends remain separate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261027

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection
universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
open NativeActualAmbientUnitaryCover NativeActualUnitaryLocalConnection
open NativeActualUnitaryConnectionCompatibility

variable (B : NativeSU2Bundle.{u} M)

theorem globalConnection_apply (σ : (y : M) → B.Fiber y) (y : M)
    (v : TangentSpace (𝓡 4) y) :
    globalConnection B σ y v = ∑ i ∈ (partitionData B).val.finsupport y,
      (partitionData B).val i y • localConnection B i σ y v := by
  change (∑ i ∈ (partitionData B).val.finsupport y,
    (partitionData B).val i y • localConnection B i σ y) v = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

theorem mem_domain_of_partition_support {i y : M}
    (hi : i ∈ (partitionData B).val.finsupport y) : y ∈ domain B i :=
  (partitionData B).property i
    (subset_closure (((partitionData B).val.mem_finsupport y).mp hi))

theorem globalConnection_complexLeibniz (f : M → ℂ) (σ : (y : M) → B.Fiber y)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (hσ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)))
    (y : M) (v : TangentSpace (𝓡 4) y) :
    globalConnection B (fun z => f z • σ z) y v =
      f y • globalConnection B σ y v + (mvfderiv (𝓡 4) f y v) • σ y := by
  rw [globalConnection_apply, globalConnection_apply]
  calc
    _ = ∑ i ∈ (partitionData B).val.finsupport y,
        (partitionData B).val i y •
          (f y • localConnection B i σ y v + (mvfderiv (𝓡 4) f y v) • σ y) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [localConnection_complexLeibniz B i y (mem_domain_of_partition_support B hi)
        f σ (hf.mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp)) v]
    _ = f y • (∑ i ∈ (partitionData B).val.finsupport y,
          (partitionData B).val i y • localConnection B i σ y v) +
        (∑ i ∈ (partitionData B).val.finsupport y, (partitionData B).val i y) •
          ((mvfderiv (𝓡 4) f y v) • σ y) := by
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact smul_comm _ _ _
    _ = _ := by rw [(partitionData B).val.sum_finsupport y (mem_univ y), one_smul]

def physicalHermitian (y : M) : B.Fiber y →L[ℝ] B.Fiber y →L[ℝ] ℂ :=
  modelHermitian.bilinearComp ((coordinateMap B y y).restrictScalars ℝ)
    ((coordinateMap B y y).restrictScalars ℝ)

theorem physicalHermitian_apply (y : M) (v w : B.Fiber y) :
    physicalHermitian B y v w = inner ℂ v w :=
  (modelHermitian_apply _ _).trans
    (coordinateMap_inner B y y (mem_domain_self B y) v w)

def physicalDeterminant (y : M) : B.Fiber y →L[ℝ] B.Fiber y →L[ℝ] ℂ :=
  modelDeterminant.bilinearComp ((coordinateMap B y y).restrictScalars ℝ)
    ((coordinateMap B y y).restrictScalars ℝ)

theorem physicalDeterminant_apply (y : M) (v w : B.Fiber y) :
    physicalDeterminant B y v w = B.determinant y ![v, w] :=
  coordinateMap_determinant B y y (mem_domain_self B y) v w

omit B in
theorem realBilinear_weighted_sum {ι F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b : F →L[ℝ] F →L[ℝ] G) (s : Finset ι) (ρ : ι → ℝ)
    (a c : ι → F) (v w : F) :
    b (∑ i ∈ s, ρ i • a i) w + b v (∑ i ∈ s, ρ i • c i) =
      ∑ i ∈ s, ρ i • (b (a i) w + b v (c i)) := by
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact (smul_add _ _ _).symm

theorem globalConnection_hermitian (σ τ : (y : M) → B.Fiber y)
    (hσ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)))
    (hτ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, τ y⟩ : TotalSpace SU2Model B.Fiber)))
    (y : M) (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => inner ℂ (σ z) (τ z)) y v =
      inner ℂ (globalConnection B σ y v) (τ y) + inner ℂ (σ y) (globalConnection B τ y v) := by
  symm
  rw [← physicalHermitian_apply B y, ← physicalHermitian_apply B y,
    globalConnection_apply, globalConnection_apply, realBilinear_weighted_sum]
  calc
    _ = ∑ i ∈ (partitionData B).val.finsupport y,
        (partitionData B).val i y • (mvfderiv (𝓡 4) (fun z => inner ℂ (σ z) (τ z)) y v) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [physicalHermitian_apply, physicalHermitian_apply,
        ← localConnection_hermitian B i y (mem_domain_of_partition_support B hi) σ τ
          (hσ.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp)) v]
    _ = _ := by rw [← Finset.sum_smul, (partitionData B).val.sum_finsupport y (mem_univ y), one_smul]

theorem globalConnection_determinant (σ τ : (y : M) → B.Fiber y)
    (hσ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)))
    (hτ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, τ y⟩ : TotalSpace SU2Model B.Fiber)))
    (y : M) (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => B.determinant z ![σ z, τ z]) y v =
      B.determinant y ![globalConnection B σ y v, τ y] +
        B.determinant y ![σ y, globalConnection B τ y v] := by
  symm
  rw [← physicalDeterminant_apply B y, ← physicalDeterminant_apply B y,
    globalConnection_apply, globalConnection_apply, realBilinear_weighted_sum]
  calc
    _ = ∑ i ∈ (partitionData B).val.finsupport y,
        (partitionData B).val i y • (mvfderiv (𝓡 4) (fun z => B.determinant z ![σ z, τ z]) y v) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [physicalDeterminant_apply, physicalDeterminant_apply,
        ← localConnection_determinant B i y (mem_domain_of_partition_support B hi) σ τ
          (hσ.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp)) v]
    _ = _ := by rw [← Finset.sum_smul, (partitionData B).val.sum_finsupport y (mem_univ y), one_smul]

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection

namespace KnotHolonomy.ContractRevision20261027.OriginalAmbientSU2ConnectionSeed
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Actual ambient SU(2) connection on the original arbitrary E. ParallelReduction
and EndReference are not part of this seed and must still be constructed. -/
def initialData (E : FramedSU2Bundle.{u} d G) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) _
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let A : ASDReference.AmbientConnection E := NativeActualUnitaryLocalConnection.globalConnection E.bundle
  have hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞ :=
    NativeActualUnitaryLocalConnection.globalConnection_smooth E.bundle
  have hSU : ASDReference.AmbientSU2Condition E A := by
    refine ⟨?_, ?_, ?_⟩
    · intro f σ hf hσ y v
      exact NativeActualAmbientSU2Connection.globalConnection_complexLeibniz E.bundle f σ hf hσ y v
    · intro σ τ hσ hτ y v
      exact NativeActualAmbientSU2Connection.globalConnection_hermitian E.bundle σ τ hσ hτ y v
    · intro σ τ hσ hτ y v
      exact NativeActualAmbientSU2Connection.globalConnection_determinant E.bundle σ τ hσ hτ y v
  exact (⟨A, hA, hSU⟩ : {A : ASDReference.AmbientConnection E //
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧ ASDReference.AmbientSU2Condition E A})

end KnotHolonomy.ContractRevision20261027.OriginalAmbientSU2ConnectionSeed

end -- original noncomputable section
end -- isolated source body
