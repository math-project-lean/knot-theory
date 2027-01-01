import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage03Bundle

/-! E26 canonical reference exact-body qualification stage. Only import headers and anonymous scope boundaries differ. No claim of qualification or adoption before actual native gates. -/

/- BEGIN EXACT BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalUnitRegularity -/
section

/-!
The actual local projected unit of an ARBITRARY original NormalReduction is
smooth in the SAME physical ambient total-space topology on its actual open
nonzero domain. Its norm is derived from the original NativeSU2Bundle quadratic
field in the original frame. No compact-side unitarity of that frame is assumed.

These actual local unit sections are intended for the original induced reduced
line topology; no replacement total-space topology or global nonzero section
is chosen. The global reduced atlas and its gluing remain subsequent work.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalUnitRegularity
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
local instance actualGenericAmbientModelProductTopology : TopologicalSpace (Ambient d × SU2Model) :=
  @instTopologicalSpaceProd (Ambient d) SU2Model inferInstance inferInstance
local instance actualGenericSurfaceModelProductTopology : TopologicalSpace (Surface d × SU2Model) :=
  @instTopologicalSpaceProd (Surface d) SU2Model inferInstance inferInstance

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

theorem actualGenericReducedModelVector_inverse (j : Fin 2) (p : Surface d)
    (hp : surfaceMap d p ∈ e.baseSet) :
    e.symmL ℂ (surfaceMap d p) (actualGenericReducedModelVector G E R e j p) =
      actualGenericReducedProjectedVector G E R e j p := by
  rw [actualGenericReducedModelVector_eq,
    ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hp,
    e.symmL_continuousLinearMapAt hp]

/-- The actual physical quadratic norm, derived through the SAME given
Hermitian metric. The original frame is not assumed unitary off the ends. -/
theorem actualGenericReducedProjectedNormSquared_smoothOn (j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞
      (fun p : Surface d => ‖actualGenericReducedProjectedVector G E R e j p‖ ^ 2)
      {p | surfaceMap d p ∈ e.baseSet} := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have h := (actualFrameQuadratic_contMDiffOn E.bundle e).comp
    (G.surfaceEmbedding.contMDiff.contMDiffOn.prodMk
      (actualGenericReducedModelVector_smoothOn G E R e j)) (fun p hp => hp)
  apply h.congr
  intro p hp
  change ‖actualGenericReducedProjectedVector G E R e j p‖ ^ 2 =
    ‖e.symmL ℂ (surfaceMap d p) (actualGenericReducedModelVector G E R e j p)‖ ^ 2
  rw [actualGenericReducedModelVector_inverse G E R e j p hp]

/-- Smoothness of the actual positive norm at a point of the supplied nonzero
locus; square-root smoothness is invoked only at a strictly positive square. -/
theorem actualGenericReducedProjectedNorm_smoothAt (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞
      (fun q : Surface d => ‖actualGenericReducedProjectedVector G E R e j q‖) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hbase : IsOpen {q : Surface d | surfaceMap d q ∈ e.baseSet} :=
    e.open_baseSet.preimage G.surfaceEmbedding.isEmbedding.continuous
  have hQ := (actualGenericReducedProjectedNormSquared_smoothOn G E R e j).contMDiffAt
    (hbase.mem_nhds hp.1)
  have hn : ‖actualGenericReducedProjectedVector G E R e j p‖ ≠ 0 := norm_ne_zero_iff.mpr hp.2
  have hs := (Real.contDiffAt_sqrt (pow_ne_zero 2 hn)).contMDiffAt.comp p hQ
  apply hs.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun q => (Real.sqrt_sq (norm_nonneg
    (actualGenericReducedProjectedVector G E R e j q))).symm)

/-- Actual coordinates of the positive normalized physical vector. -/
def actualGenericReducedUnitModel (j : Fin 2) (p : Surface d) : SU2Model :=
  (‖actualGenericReducedProjectedVector G E R e j p‖ : ℂ)⁻¹ •
    actualGenericReducedModelVector G E R e j p

theorem actualGenericReducedUnitModel_inverse (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) :
    e.symmL ℂ (surfaceMap d p) (actualGenericReducedUnitModel G E R e j p) =
      actualGenericReducedLocalUnit G E R e j p := by
  rw [actualGenericReducedUnitModel, map_smul,
    actualGenericReducedModelVector_inverse G E R e j p hp.1]
  rfl

theorem actualGenericReducedUnitModel_smoothAt (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt (𝓡 2) 𝓘(ℝ, SU2Model) ∞ (actualGenericReducedUnitModel G E R e j) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_smul (𝕜 := ℝ) (n := ∞)).contMDiff
  letI : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨fun _ hz => (contDiffAt_inv ℝ hz).contMDiffAt⟩
  have hbase : IsOpen {q : Surface d | surfaceMap d q ∈ e.baseSet} :=
    e.open_baseSet.preimage G.surfaceEmbedding.isEmbedding.continuous
  have hV := (actualGenericReducedModelVector_smoothOn G E R e j).contMDiffAt
    (hbase.mem_nhds hp.1)
  have hn := actualGenericReducedProjectedNorm_smoothAt G E R e j p hp
  have hcast := Complex.ofRealCLM.contMDiff.contMDiffAt.comp p hn
  have hne : (‖actualGenericReducedProjectedVector G E R e j p‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hp.2)
  exact (hcast.inv₀ hne).smul hV

theorem actualGenericReducedUnitModel_smoothOn (j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, SU2Model) ∞ (actualGenericReducedUnitModel G E R e j)
      (actualGenericReducedFrameDomain G E R e j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp
  exact (actualGenericReducedUnitModel_smoothAt G E R e j p hp).contMDiffWithinAt

/-- The actual physical local unit section is smooth into the ORIGINAL ambient
total space; its base is exactly the original surfaceMap. -/
theorem actualGenericReducedLocalUnit_total_smoothOn (j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.AmbientFiber)
    ContMDiffOn (𝓡 2) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : Surface d => (TotalSpace.mk' SU2Model (surfaceMap d p)
        (actualGenericReducedLocalUnit G E R e j p) : TotalSpace SU2Model E.AmbientFiber))
      (actualGenericReducedFrameDomain G E R e j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  have h := (actualFrameInverseTotal_contMDiffOn E.bundle e).comp
    (G.surfaceEmbedding.contMDiff.contMDiffOn.prodMk
      (actualGenericReducedUnitModel_smoothOn G E R e j)) (fun p hp => hp.1)
  apply h.congr
  intro p hp
  exact congrArg (fun v => (TotalSpace.mk' SU2Model (surfaceMap d p) v :
    TotalSpace SU2Model E.AmbientFiber))
      (actualGenericReducedUnitModel_inverse G E R e j p hp).symm

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalUnitRegularity
end
end

/- BEGIN EXACT BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTopology -/
section

/-!
Actual local line trivializations for EVERY original NormalReduction, on the
predetermined ReducedFiber and its exact original induced total-space topology.
The forward scalar is the physical pairing with the actually projected unit;
the inverse is scalar multiplication by that SAME unit inside the original
projection range. Both continuity directions are proved through the original
pullback inclusion. No topology is installed by transporting a new atlas.

These are genuine local complex/real linear trivializations on the supplied
open nonzero loci. Selecting the full actual atlas and proving its smooth
transition laws are subsequent construction steps.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalUnitRegularity

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTopology
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
local instance actualGenericLineBaseProductTopology : TopologicalSpace (Surface d × ℂ) :=
  @instTopologicalSpaceProd (Surface d) ℂ inferInstance inferInstance
local instance actualGenericLineAmbientModelTopology : TopologicalSpace (Ambient d × SU2Model) :=
  @instTopologicalSpaceProd (Ambient d) SU2Model inferInstance inferInstance
local instance actualGenericLineAmbientPairTopology : TopologicalSpace (Ambient d × (SU2Model × SU2Model)) :=
  @instTopologicalSpaceProd (Ambient d) (SU2Model × SU2Model) inferInstance inferInstance

/-- The literal inclusion that DEFINES the original reduced total topology. -/
def actualGenericReducedTotalInclusion :
    TotalSpace ℂ (ReducedFiber E R) → TotalSpace SU2Model (SurfaceFiber E) :=
  fun z => ⟨z.proj, (z.snd : E.AmbientFiber (surfaceMap d z.proj))⟩

theorem actualGenericReducedTotalInclusion_isInducing :
    IsInducing (actualGenericReducedTotalInclusion G E R) := ⟨rfl⟩

theorem actualGenericReducedTotalInclusion_continuous :
    Continuous (actualGenericReducedTotalInclusion G E R) :=
  (actualGenericReducedTotalInclusion_isInducing G E R).continuous

theorem actualGenericReducedTotalProjection_continuous :
    Continuous (fun z : TotalSpace ℂ (ReducedFiber E R) => z.proj) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (Pullback.continuous_proj SU2Model E.AmbientFiber (surfaceInclusion (G := G))).comp
    (actualGenericReducedTotalInclusion_continuous G E R)

def actualGenericReducedTotalAmbientLift :
    TotalSpace ℂ (ReducedFiber E R) → TotalSpace SU2Model E.AmbientFiber :=
  fun z => ⟨surfaceMap d z.proj, (z.snd : E.AmbientFiber (surfaceMap d z.proj))⟩

theorem actualGenericReducedTotalAmbientLift_continuous :
    Continuous (actualGenericReducedTotalAmbientLift G E R) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (Pullback.continuous_lift SU2Model E.AmbientFiber (surfaceInclusion (G := G))).comp
    (actualGenericReducedTotalInclusion_continuous G E R)

/-- Each actual fiber carries exactly its inherited original subspace topology. -/
theorem actualGenericReducedTotalSpaceMk_isInducing (p : Surface d) :
    IsInducing (TotalSpace.mk p : ReducedFiber E R p → TotalSpace ℂ (ReducedFiber E R)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have h : IsInducing ((actualGenericReducedTotalInclusion G E R) ∘
      (TotalSpace.mk p : ReducedFiber E R p → TotalSpace ℂ (ReducedFiber E R))) :=
    (FiberBundle.totalSpaceMk_isInducing SU2Model (SurfaceFiber E) p).comp IsInducing.subtypeVal
  exact (actualGenericReducedTotalInclusion_isInducing G E R).of_comp_iff.mp h

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The actual scalar, without any extension choice. -/
def actualGenericReducedTotalLocalCoordinates (j : Fin 2) :
    TotalSpace ℂ (ReducedFiber E R) → Surface d × ℂ :=
  fun z => (z.proj, inner ℂ (actualGenericReducedLocalUnit G E R e j z.proj)
    (z.snd : E.AmbientFiber (surfaceMap d z.proj)))

/-- This formula is defined even where the projected vector vanishes: the
zero vector still lies in the ORIGINAL range. Local inverses are claimed only
on the actual nonzero domain. -/
def actualGenericReducedTotalLocalFrame (j : Fin 2) :
    Surface d × ℂ → TotalSpace ℂ (ReducedFiber E R) :=
  fun z => ⟨z.1, ⟨z.2 • actualGenericReducedLocalUnit G E R e j z.1,
    (LinearMap.range (surfaceProjection E R z.1).toLinearMap).smul_mem z.2
      (actualGenericReducedLocalUnit_mem G E R e j z.1)⟩⟩

theorem actualGenericReducedTotalLocalCoordinates_continuousOn (j : Fin 2) :
    ContinuousOn (actualGenericReducedTotalLocalCoordinates G E R e j)
      ((TotalSpace.proj : TotalSpace ℂ (ReducedFiber E R) → Surface d) ⁻¹'
        actualGenericReducedFrameDomain G E R e j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  let S : Set (TotalSpace ℂ (ReducedFiber E R)) :=
    TotalSpace.proj ⁻¹' actualGenericReducedFrameDomain G E R e j
  have hproj := actualGenericReducedTotalProjection_continuous G E R
  have hb : ContinuousOn (fun z : TotalSpace ℂ (ReducedFiber E R) => surfaceMap d z.proj) S :=
    (G.surfaceEmbedding.isEmbedding.continuous.comp hproj).continuousOn
  have hu : ContinuousOn (fun z : TotalSpace ℂ (ReducedFiber E R) =>
      actualGenericReducedUnitModel G E R e j z.proj) S :=
    (actualGenericReducedUnitModel_smoothOn G E R e j).continuousOn.comp hproj.continuousOn
      (fun z hz => hz)
  have hv : ContinuousOn (fun z : TotalSpace ℂ (ReducedFiber E R) =>
      (e (actualGenericReducedTotalAmbientLift G E R z)).2) S :=
    (e.continuousOn.comp (actualGenericReducedTotalAmbientLift_continuous G E R).continuousOn
      (fun z hz => e.mem_source.mpr hz.1)).snd
  have hpair := (actualFrameHermitianPairing_contMDiffOn E.bundle e).continuousOn.comp
    (hb.prodMk (hu.prodMk hv)) (fun z hz => hz.1)
  have hc : ContinuousOn (fun z : TotalSpace ℂ (ReducedFiber E R) =>
      inner ℂ (actualGenericReducedLocalUnit G E R e j z.proj)
        (z.snd : E.AmbientFiber (surfaceMap d z.proj))) S := by
    apply hpair.congr
    intro z hz
    change inner ℂ (actualGenericReducedLocalUnit G E R e j z.proj)
        (z.snd : E.AmbientFiber (surfaceMap d z.proj)) =
      inner ℂ (e.symmL ℂ (surfaceMap d z.proj) (actualGenericReducedUnitModel G E R e j z.proj))
        (e.symmL ℂ (surfaceMap d z.proj)
          (e (TotalSpace.mk' SU2Model (surfaceMap d z.proj)
            (z.snd : E.AmbientFiber (surfaceMap d z.proj)))).2)
    rw [actualGenericReducedUnitModel_inverse G E R e j z.proj hz,
      ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hz.1,
      e.symmL_continuousLinearMapAt hz.1]
  exact hproj.continuousOn.prodMk hc

theorem actualGenericReducedTotalLocalFrame_continuousOn (j : Fin 2) :
    ContinuousOn (actualGenericReducedTotalLocalFrame G E R e j)
      (actualGenericReducedFrameDomain G E R e j ×ˢ univ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  let T : Set (Surface d × ℂ) := actualGenericReducedFrameDomain G E R e j ×ˢ univ
  have hu : ContinuousOn (fun z : Surface d × ℂ =>
      actualGenericReducedUnitModel G E R e j z.1) T :=
    (actualGenericReducedUnitModel_smoothOn G E R e j).continuousOn.comp
      continuous_fst.continuousOn (fun z hz => hz.1)
  have hv : ContinuousOn (fun z : Surface d × ℂ =>
      z.2 • actualGenericReducedUnitModel G E R e j z.1) T :=
    continuous_snd.continuousOn.smul hu
  have hb : ContinuousOn (fun z : Surface d × ℂ => surfaceMap d z.1) T :=
    (G.surfaceEmbedding.isEmbedding.continuous.comp continuous_fst).continuousOn
  have hF := (actualFrameInverseTotal_contMDiffOn E.bundle e).continuousOn.comp
    (hb.prodMk hv) (fun z hz => hz.1.1)
  have ha : ContinuousOn (fun z : Surface d × ℂ =>
      (TotalSpace.mk' SU2Model (surfaceMap d z.1)
        (z.2 • actualGenericReducedLocalUnit G E R e j z.1) :
          TotalSpace SU2Model E.AmbientFiber)) T := by
    apply hF.congr
    intro z hz
    apply congrArg (fun v => (TotalSpace.mk' SU2Model (surfaceMap d z.1) v :
      TotalSpace SU2Model E.AmbientFiber))
    rw [map_smul, actualGenericReducedUnitModel_inverse G E R e j z.1 hz.1]
  apply (actualGenericReducedTotalInclusion_isInducing G E R).continuousOn_iff.mpr
  apply (inducing_pullbackTotalSpaceEmbedding SU2Model E.AmbientFiber
    (surfaceInclusion (G := G))).continuousOn_iff.mpr
  change ContinuousOn (fun z : Surface d × ℂ =>
    (z.1, (TotalSpace.mk' SU2Model (surfaceMap d z.1)
      (z.2 • actualGenericReducedLocalUnit G E R e j z.1) :
        TotalSpace SU2Model E.AmbientFiber))) T
  exact continuous_fst.continuousOn.prodMk ha

theorem actualGenericReducedLocal_left_inv (j : Fin 2) (z : TotalSpace ℂ (ReducedFiber E R))
    (hz : z.proj ∈ actualGenericReducedFrameDomain G E R e j) :
    actualGenericReducedTotalLocalFrame G E R e j
      (actualGenericReducedTotalLocalCoordinates G E R e j z) = z := by
  apply congrArg (fun v : ReducedFiber E R z.proj => TotalSpace.mk' ℂ z.proj v)
  apply Subtype.ext
  change inner ℂ (actualGenericReducedLocalUnit G E R e j z.proj)
    (z.snd : E.AmbientFiber (surfaceMap d z.proj)) •
      actualGenericReducedLocalUnit G E R e j z.proj = (z.snd : E.AmbientFiber (surfaceMap d z.proj))
  rw [← actualGenericReducedLocalCoordinates_apply G E R e j z.proj hz z.snd]
  exact actualGenericReducedLocalCoordinates_smul_unit G E R e j z.proj hz z.snd

theorem actualGenericReducedLocal_right_inv (j : Fin 2) (z : Surface d × ℂ)
    (hz : z.1 ∈ actualGenericReducedFrameDomain G E R e j) :
    actualGenericReducedTotalLocalCoordinates G E R e j
      (actualGenericReducedTotalLocalFrame G E R e j z) = z := by
  apply Prod.ext
  · rfl
  · change inner ℂ (actualGenericReducedLocalUnit G E R e j z.1)
      (z.2 • actualGenericReducedLocalUnit G E R e j z.1) = z.2
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K,
      actualGenericReducedLocalUnit_norm G E R e j z.1 hz]
    simp

/-- A genuine local trivialization of the ORIGINAL induced total topology. -/
def actualGenericReducedLocalTrivialization (j : Fin 2) :
    Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ (ReducedFiber E R) → Surface d) where
  toFun := actualGenericReducedTotalLocalCoordinates G E R e j
  invFun := actualGenericReducedTotalLocalFrame G E R e j
  source := TotalSpace.proj ⁻¹' actualGenericReducedFrameDomain G E R e j
  target := actualGenericReducedFrameDomain G E R e j ×ˢ univ
  map_source' := by
    intro z hz
    exact ⟨hz, mem_univ _⟩
  map_target' := by
    intro z hz
    exact hz.1
  left_inv' := by
    intro z hz
    exact actualGenericReducedLocal_left_inv G E R e j z hz
  right_inv' := by
    intro z hz
    exact actualGenericReducedLocal_right_inv G E R e j z hz.1
  open_source := (actualGenericReducedFrameDomain_isOpen G E R e j).preimage
    (actualGenericReducedTotalProjection_continuous G E R)
  open_target := (actualGenericReducedFrameDomain_isOpen G E R e j).prod isOpen_univ
  continuousOn_toFun := actualGenericReducedTotalLocalCoordinates_continuousOn G E R e j
  continuousOn_invFun := actualGenericReducedTotalLocalFrame_continuousOn G E R e j
  baseSet := actualGenericReducedFrameDomain G E R e j
  open_baseSet := actualGenericReducedFrameDomain_isOpen G E R e j
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ => rfl

theorem actualGenericReducedLocalTrivialization_apply (j : Fin 2)
    (z : TotalSpace ℂ (ReducedFiber E R)) :
    actualGenericReducedLocalTrivialization G E R e j z =
      (z.proj, inner ℂ (actualGenericReducedLocalUnit G E R e j z.proj)
        (z.snd : E.AmbientFiber (surfaceMap d z.proj))) := rfl

instance actualGenericReducedLocalTrivialization_complexLinear (j : Fin 2) :
    (actualGenericReducedLocalTrivialization G E R e j).IsLinear ℂ where
  linear p hp := by
    change p ∈ actualGenericReducedFrameDomain G E R e j at hp
    have hc (v : ReducedFiber E R p) :
        (actualGenericReducedLocalTrivialization G E R e j ⟨p, v⟩).2 =
          actualGenericReducedLocalCoordinates G E R e j p hp v :=
      (actualGenericReducedLocalCoordinates_apply G E R e j p hp v).symm
    refine ⟨?_, ?_⟩
    · intro v w
      simp only [hc, map_add]
    · intro c v
      simp only [hc, map_smul]

instance actualGenericReducedLocalTrivialization_realLinear (j : Fin 2) :
    (actualGenericReducedLocalTrivialization G E R e j).IsLinear ℝ where
  linear p hp := by
    change p ∈ actualGenericReducedFrameDomain G E R e j at hp
    have hc (v : ReducedFiber E R p) :
        (actualGenericReducedLocalTrivialization G E R e j ⟨p, v⟩).2 =
          actualGenericReducedLocalCoordinates G E R e j p hp v :=
      (actualGenericReducedLocalCoordinates_apply G E R e j p hp v).symm
    refine ⟨?_, ?_⟩
    · intro v w
      simp only [hc, map_add]
    · intro c v
      simp only [hc]
      exact (actualGenericReducedLocalCoordinates G E R e j p hp).toLinearEquiv.toLinearMap.map_smul_of_tower c v

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTopology
end
end

/- BEGIN EXACT BODY 3: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTransition -/
section

/-!
The actual transition between any two projected-column line charts of the
ORIGINAL arbitrary reduction is multiplication by their SAME physical unit
pairing. Smoothness uses the actual ambient Hermitian field in an original
ambient chart, including the actual chart coordinates of the other unit.
No global nonzero section, replaced projection or topology is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalUnitRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTopology

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTransition
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
local instance actualGenericTransitionAmbientPairTopology :
    TopologicalSpace (Ambient d × (SU2Model × SU2Model)) :=
  @instTopologicalSpaceProd (Ambient d) (SU2Model × SU2Model) inferInstance inferInstance

variable (e f : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]
variable [f.IsLinear ℂ] [MemTrivializationAtlas f]
variable (j k : Fin 2)

/-- Source-chart unit expressed in the target-chart unit, in the same original
physical fiber. The order matches Trivialization.coordChangeL exactly. -/
def actualGenericReducedTransitionScalar (p : Surface d) : ℂ :=
  inner ℂ (actualGenericReducedLocalUnit G E R f k p)
    (actualGenericReducedLocalUnit G E R e j p)

theorem actualGenericReducedTransitionScalar_norm (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j ∩
      actualGenericReducedFrameDomain G E R f k) :
    ‖actualGenericReducedTransitionScalar G E R e f j k p‖ = 1 := by
  let u : ReducedFiber E R p := ⟨actualGenericReducedLocalUnit G E R e j p,
    actualGenericReducedLocalUnit_mem G E R e j p⟩
  calc
    ‖actualGenericReducedTransitionScalar G E R e f j k p‖ =
        ‖actualGenericReducedLocalCoordinates G E R f k p hp.2 u‖ := by
      rw [actualGenericReducedLocalCoordinates_apply]
      rfl
    _ = ‖u‖ := (actualGenericReducedLocalCoordinates G E R f k p hp.2).norm_map u
    _ = 1 := actualGenericReducedLocalUnit_norm G E R e j p hp.1

/-- Actual C-infinity overlap scalar, derived without treating either original
ambient frame as unitary on the compact side. -/
theorem actualGenericReducedTransitionScalar_smoothOn :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (actualGenericReducedTransitionScalar G E R e f j k)
      (actualGenericReducedFrameDomain G E R e j ∩
        actualGenericReducedFrameDomain G E R f k) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  let U : Set (Surface d) := actualGenericReducedFrameDomain G E R e j ∩
    actualGenericReducedFrameDomain G E R f k
  let V : Surface d → TotalSpace SU2Model E.AmbientFiber := fun p =>
    ⟨surfaceMap d p, actualGenericReducedLocalUnit G E R f k p⟩
  have hV : ContMDiffOn (𝓡 2) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ V U :=
    (actualGenericReducedLocalUnit_total_smoothOn G E R f k).mono (fun p hp => hp.2)
  have hsource : MapsTo V U e.source := by
    intro p hp
    exact e.mem_source.mpr hp.1.1
  have hv := ((e.contMDiffOn_iff (IM := 𝓡 2) (IB := 𝓡 4)
    (n := ∞) hsource).mp hV).2
  have hu : ContMDiffOn (𝓡 2) 𝓘(ℝ, SU2Model) ∞
      (actualGenericReducedUnitModel G E R e j) U :=
    (actualGenericReducedUnitModel_smoothOn G E R e j).mono (fun p hp => hp.1)
  have hpair := (actualFrameHermitianPairing_contMDiffOn E.bundle e).comp
    (G.surfaceEmbedding.contMDiff.contMDiffOn.prodMk (hv.prodMk hu))
      (fun p hp => hp.1.1)
  apply hpair.congr
  intro p hp
  change inner ℂ (actualGenericReducedLocalUnit G E R f k p)
      (actualGenericReducedLocalUnit G E R e j p) =
    inner ℂ (e.symmL ℂ (surfaceMap d p)
      (e (TotalSpace.mk' SU2Model (surfaceMap d p)
        (actualGenericReducedLocalUnit G E R f k p))).2)
      (e.symmL ℂ (surfaceMap d p) (actualGenericReducedUnitModel G E R e j p))
  rw [actualGenericReducedUnitModel_inverse G E R e j p hp.1,
    ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hp.1.1,
    e.symmL_continuousLinearMapAt hp.1.1]

theorem actualGenericReducedCoordChange_complex_apply (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j ∩
      actualGenericReducedFrameDomain G E R f k) (c : ℂ) :
    (actualGenericReducedLocalTrivialization G E R e j).coordChangeL ℂ
      (actualGenericReducedLocalTrivialization G E R f k) p c =
        actualGenericReducedTransitionScalar G E R e f j k p * c := by
  rw [Trivialization.coordChangeL_apply' _ _ hp c]
  change inner ℂ (actualGenericReducedLocalUnit G E R f k p)
      (c • actualGenericReducedLocalUnit G E R e j p) = _
  rw [inner_smul_right]
  exact mul_comm c _

theorem actualGenericReducedCoordChange_real_apply (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j ∩
      actualGenericReducedFrameDomain G E R f k) (c : ℂ) :
    (actualGenericReducedLocalTrivialization G E R e j).coordChangeL ℝ
      (actualGenericReducedLocalTrivialization G E R f k) p c =
        actualGenericReducedTransitionScalar G E R e f j k p * c := by
  rw [Trivialization.coordChangeL_apply' _ _ hp c]
  change inner ℂ (actualGenericReducedLocalUnit G E R f k p)
      (c • actualGenericReducedLocalUnit G E R e j p) = _
  rw [inner_smul_right]
  exact mul_comm c _

theorem actualGenericReducedCoordChange_complex_eq (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j ∩
      actualGenericReducedFrameDomain G E R f k) :
    ((actualGenericReducedLocalTrivialization G E R e j).coordChangeL ℂ
      (actualGenericReducedLocalTrivialization G E R f k) p : ℂ →L[ℂ] ℂ) =
        ContinuousLinearMap.lsmul ℂ ℂ (actualGenericReducedTransitionScalar G E R e f j k p) := by
  apply ContinuousLinearMap.ext
  intro c
  exact actualGenericReducedCoordChange_complex_apply G E R e f j k p hp c

theorem actualGenericReducedCoordChange_real_eq (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j ∩
      actualGenericReducedFrameDomain G E R f k) :
    ((actualGenericReducedLocalTrivialization G E R e j).coordChangeL ℝ
      (actualGenericReducedLocalTrivialization G E R f k) p : ℂ →L[ℝ] ℂ) =
        ContinuousLinearMap.lsmul ℝ ℂ (actualGenericReducedTransitionScalar G E R e f j k p) := by
  ext c
  exact actualGenericReducedCoordChange_real_apply G E R e f j k p hp c

theorem actualGenericReducedCoordChange_complex_continuousOn :
    ContinuousOn (fun p : Surface d =>
      ((actualGenericReducedLocalTrivialization G E R e j).coordChangeL ℂ
        (actualGenericReducedLocalTrivialization G E R f k) p : ℂ →L[ℂ] ℂ))
      (actualGenericReducedFrameDomain G E R e j ∩
        actualGenericReducedFrameDomain G E R f k) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have h := (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] (ℂ →L[ℂ] ℂ)).continuous.comp_continuousOn
    (actualGenericReducedTransitionScalar_smoothOn G E R e f j k).continuousOn
  exact h.congr (fun p hp => actualGenericReducedCoordChange_complex_eq G E R e f j k p hp)

theorem actualGenericReducedCoordChange_real_smoothOn :
    letI := G.surfaceCharts
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun p : Surface d =>
      ((actualGenericReducedLocalTrivialization G E R e j).coordChangeL ℝ
        (actualGenericReducedLocalTrivialization G E R f k) p : ℂ →L[ℝ] ℂ))
      (actualGenericReducedFrameDomain G E R e j ∩
        actualGenericReducedFrameDomain G E R f k) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have h := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)).contMDiff.comp_contMDiffOn
    (actualGenericReducedTransitionScalar_smoothOn G E R e f j k)
  exact h.congr (fun p hp => actualGenericReducedCoordChange_real_eq G E R e f j k p hp)

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTransition
end
end

/- BEGIN EXACT BODY 4: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry -/
section

/-!
The ORIGINAL arbitrary NormalReduction produces its literal ReducedLineGeometry.
The atlas consists of all actual projected-column local charts coming from the
original ambient bundle atlas. It covers by the actual rank-one range proof;
its complex and real transitions are the actually proved physical unit
pairings. Fiber and total-space topology remain exactly the original ones.

There is no chosen global nonzero section. End frames and compatible reference
connections are separate subsequent construction outputs.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTransition

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

/-- Only actual original ambient atlas members, together with an actual column. -/
structure ActualGenericReducedChartIndex where
  ambient : Trivialization SU2Model
    (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d)
  atlas : MemTrivializationAtlas ambient
  column : Fin 2

/-- The already constructed chart on the prescribed induced topology. -/
def actualGenericReducedChart (i : ActualGenericReducedChartIndex G E) :
    Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ (ReducedFiber E R) → Surface d) := by
  letI := G.ambientCharts
  letI := i.atlas
  exact actualGenericReducedLocalTrivialization G E R i.ambient i.column

instance actualGenericReducedChart_complexLinear (i : ActualGenericReducedChartIndex G E) :
    (actualGenericReducedChart G E R i).IsLinear ℂ := by
  letI := G.ambientCharts
  letI := i.atlas
  change (actualGenericReducedLocalTrivialization G E R i.ambient i.column).IsLinear ℂ
  infer_instance

instance actualGenericReducedChart_realLinear (i : ActualGenericReducedChartIndex G E) :
    (actualGenericReducedChart G E R i).IsLinear ℝ := by
  letI := G.ambientCharts
  letI := i.atlas
  change (actualGenericReducedLocalTrivialization G E R i.ambient i.column).IsLinear ℝ
  infer_instance

theorem actualGenericReducedChart_baseSet (i : ActualGenericReducedChartIndex G E) :
    letI := G.ambientCharts
    letI := i.atlas
    (actualGenericReducedChart G E R i).baseSet =
      NativeActualGenericReducedLineLocalCoordinates.actualGenericReducedFrameDomain
        G E R i.ambient i.column := rfl

/-- Actual rank-one coverage, with no global triviality assumption. -/
theorem actualGenericReducedChart_exists (p : Surface d) :
    ∃ i : ActualGenericReducedChartIndex G E,
      p ∈ (actualGenericReducedChart G E R i).baseSet := by
  letI := G.ambientCharts
  let e := trivializationAt SU2Model E.AmbientFiber (surfaceMap d p)
  have hp : surfaceMap d p ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  obtain ⟨j, hj⟩ := actualGenericReducedFrameDomain_cover G E R e p hp
  exact ⟨⟨e, inferInstance, j⟩, hj⟩

def actualGenericReducedChartIndexAt (p : Surface d) : ActualGenericReducedChartIndex G E :=
  Classical.choose (actualGenericReducedChart_exists G E R p)

theorem actualGenericReducedChartIndexAt_mem (p : Surface d) :
    p ∈ (actualGenericReducedChart G E R (actualGenericReducedChartIndexAt G E R p)).baseSet :=
  Classical.choose_spec (actualGenericReducedChart_exists G E R p)

/-- Original topology, actual all-chart atlas and the actual pointwise cover. -/
def actualGenericReducedFiberBundle : FiberBundle ℂ (ReducedFiber E R) where
  totalSpaceMk_isInducing' := actualGenericReducedTotalSpaceMk_isInducing G E R
  trivializationAtlas' := range (actualGenericReducedChart G E R)
  trivializationAt' := fun p => actualGenericReducedChart G E R (actualGenericReducedChartIndexAt G E R p)
  mem_baseSet_trivializationAt' := actualGenericReducedChartIndexAt_mem G E R
  trivialization_mem_atlas' := fun p => ⟨actualGenericReducedChartIndexAt G E R p, rfl⟩

theorem actualGenericReducedComplexVectorBundle :
    letI := actualGenericReducedFiberBundle G E R
    VectorBundle ℂ ℂ (ReducedFiber E R) := by
  letI := G.ambientCharts
  letI := actualGenericReducedFiberBundle G E R
  refine { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }
  · rintro f ⟨hf⟩
    change f ∈ range (actualGenericReducedChart G E R) at hf
    obtain ⟨i, rfl⟩ := hf
    infer_instance
  · rintro f g ⟨hf⟩ ⟨hg⟩
    change f ∈ range (actualGenericReducedChart G E R) at hf
    change g ∈ range (actualGenericReducedChart G E R) at hg
    obtain ⟨i, rfl⟩ := hf
    obtain ⟨j, rfl⟩ := hg
    letI := i.atlas
    letI := j.atlas
    exact actualGenericReducedCoordChange_complex_continuousOn G E R
      i.ambient j.ambient i.column j.column

theorem actualGenericReducedRealVectorBundle :
    letI := actualGenericReducedFiberBundle G E R
    VectorBundle ℝ ℂ (ReducedFiber E R) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  letI := actualGenericReducedFiberBundle G E R
  refine { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }
  · rintro f ⟨hf⟩
    change f ∈ range (actualGenericReducedChart G E R) at hf
    obtain ⟨i, rfl⟩ := hf
    infer_instance
  · rintro f g ⟨hf⟩ ⟨hg⟩
    change f ∈ range (actualGenericReducedChart G E R) at hf
    change g ∈ range (actualGenericReducedChart G E R) at hg
    obtain ⟨i, rfl⟩ := hf
    obtain ⟨j, rfl⟩ := hg
    letI := i.atlas
    letI := j.atlas
    exact (actualGenericReducedCoordChange_real_smoothOn G E R
      i.ambient j.ambient i.column j.column).continuousOn

theorem actualGenericReducedSmoothVectorBundle :
    letI := G.surfaceCharts
    letI := actualGenericReducedFiberBundle G E R
    letI := actualGenericReducedRealVectorBundle G E R
    ContMDiffVectorBundle ∞ ℂ (ReducedFiber E R) (𝓡 2) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  letI := actualGenericReducedFiberBundle G E R
  letI := actualGenericReducedRealVectorBundle G E R
  refine { contMDiffOn_coordChangeL := ?_ }
  rintro f g ⟨hf⟩ ⟨hg⟩
  change f ∈ range (actualGenericReducedChart G E R) at hf
  change g ∈ range (actualGenericReducedChart G E R) at hg
  obtain ⟨i, rfl⟩ := hf
  obtain ⟨j, rfl⟩ := hg
  letI := i.atlas
  letI := j.atlas
  exact actualGenericReducedCoordChange_real_smoothOn G E R
    i.ambient j.ambient i.column j.column

/-- Literal original ReducedLineGeometry for every original R. -/
def actualGenericReducedLineGeometry : ReducedLineGeometry E R where
  fiberBundle := actualGenericReducedFiberBundle G E R
  complexBundle := actualGenericReducedComplexVectorBundle G E R
  realBundle := actualGenericReducedRealVectorBundle G E R
  smoothBundle := actualGenericReducedSmoothVectorBundle G E R

/-- Every supplied actual chart belongs to the actual atlas, including charts
coming from the original outer and inner ambient framings. -/
theorem actualGenericReducedChart_memAtlas (i : ActualGenericReducedChartIndex G E) :
    letI := (actualGenericReducedLineGeometry G E R).fiberBundle
    MemTrivializationAtlas (actualGenericReducedChart G E R i) := by
  letI := (actualGenericReducedLineGeometry G E R).fiberBundle
  exact ⟨⟨i, rfl⟩⟩

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
end
end

/- BEGIN EXACT BODY 5: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedPrescribedUnits -/
section

/-!
For EVERY original R satisfying the literal original ReductionEndCondition,
the actual projected-column local unit agrees with the original prescribed
first frame vector on BOTH ENTIRE original ends, including time zero.
The original unitary end fields prove its physical norm is one. Thus the
actual nonzero local domains cover both original end images, without assuming
compact-side unitarity or a global nonzero section of the reduced line.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedPrescribedUnits
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

private theorem originalOuterFirst_norm_of_eq (q : Ambient d) (p : UnitS3 × EndTime)
    (hq : q = outerEnd d p) :
    letI := G.ambientCharts
    ‖E.outer.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ = 1 := by
  letI := G.ambientCharts
  subst q
  let f : SU2Model →ₗᵢ[ℂ] E.AmbientFiber (outerEnd d p) :=
    (E.outer.symmL ℂ (outerEnd d p)).toLinearMap.isometryOfInner (E.outer_unitary p)
  exact (f.norm_map (EuclideanSpace.basisFun (Fin 2) ℂ 0)).trans (by simp)

private theorem originalInnerFirst_norm_of_eq (q : Ambient d) (p : UnitS3 × EndTime)
    (hq : q = innerEndMap d p) :
    letI := G.ambientCharts
    ‖E.inner.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ = 1 := by
  letI := G.ambientCharts
  subst q
  let f : SU2Model →ₗᵢ[ℂ] E.AmbientFiber (innerEndMap d p) :=
    (E.inner.symmL ℂ (innerEndMap d p)).toLinearMap.isometryOfInner (E.inner_unitary p)
  exact (f.norm_map (EuclideanSpace.basisFun (Fin 2) ℂ 0)).trans (by simp)

theorem actualGenericReducedProjectedVector_outerEnd_norm
    (hR : ReductionEndCondition E R) (p : Circle × EndTime) :
    letI := G.ambientCharts
    ‖actualGenericReducedProjectedVector G E R E.outer 0 (outerSurfaceEnd d p)‖ = 1 := by
  letI := G.ambientCharts
  rw [actualGenericReducedProjectedVector_outerEnd G E R hR p]
  exact originalOuterFirst_norm_of_eq G E _ (K p.1, p.2) (surfaceMap_outerEnd d p)

theorem actualGenericReducedProjectedVector_innerEnd_norm
    (hR : ReductionEndCondition E R) (p : Circle × EndTime) :
    letI := G.ambientCharts
    ‖actualGenericReducedProjectedVector G E R E.inner 0 (innerSurfaceEnd d p)‖ = 1 := by
  letI := G.ambientCharts
  rw [actualGenericReducedProjectedVector_innerEnd G E R hR p]
  exact originalInnerFirst_norm_of_eq G E _ (unknotRepresentative p.1, p.2) (surfaceMap_innerEnd d p)

/-- The actual nonzero-column outer chart contains every original end point. -/
theorem actualGenericReducedFrameDomain_outerEnd
    (hR : ReductionEndCondition E R) (p : Circle × EndTime) :
    letI := G.ambientCharts
    outerSurfaceEnd d p ∈ actualGenericReducedFrameDomain G E R E.outer 0 := by
  letI := G.ambientCharts
  refine ⟨(hR.1 p).1, ?_⟩
  intro hz
  have h := actualGenericReducedProjectedVector_outerEnd_norm G E R hR p
  rw [hz, norm_zero] at h
  exact zero_ne_one h

theorem actualGenericReducedFrameDomain_innerEnd
    (hR : ReductionEndCondition E R) (p : Circle × EndTime) :
    letI := G.ambientCharts
    innerSurfaceEnd d p ∈ actualGenericReducedFrameDomain G E R E.inner 0 := by
  letI := G.ambientCharts
  refine ⟨(hR.2 p).1, ?_⟩
  intro hz
  have h := actualGenericReducedProjectedVector_innerEnd_norm G E R hR p
  rw [hz, norm_zero] at h
  exact zero_ne_one h

/-- Literal same prescribed physical vector, with no change of boundary phase. -/
theorem actualGenericReducedLocalUnit_outerEnd
    (hR : ReductionEndCondition E R) (p : Circle × EndTime) :
    letI := G.ambientCharts
    actualGenericReducedLocalUnit G E R E.outer 0 (outerSurfaceEnd d p) =
      E.outer.symmL ℂ (surfaceMap d (outerSurfaceEnd d p))
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  rw [actualGenericReducedLocalUnit,
    actualGenericReducedProjectedVector_outerEnd_norm G E R hR p,
    Complex.ofReal_one, inv_one, one_smul,
    actualGenericReducedProjectedVector_outerEnd G E R hR p]

theorem actualGenericReducedLocalUnit_innerEnd
    (hR : ReductionEndCondition E R) (p : Circle × EndTime) :
    letI := G.ambientCharts
    actualGenericReducedLocalUnit G E R E.inner 0 (innerSurfaceEnd d p) =
      E.inner.symmL ℂ (surfaceMap d (innerSurfaceEnd d p))
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  rw [actualGenericReducedLocalUnit,
    actualGenericReducedProjectedVector_innerEnd_norm G E R hR p,
    Complex.ofReal_one, inv_one, one_smul,
    actualGenericReducedProjectedVector_innerEnd G E R hR p]

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedPrescribedUnits
end
end

/- BEGIN EXACT BODY 6: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedBoundaryFraming -/
section

/-!
The literal original ReducedBoundaryFraming for every original R with its
original prescribed end behavior. Its charts are the actual projected first
columns of the given outer/inner frames in the already constructed actual
atlas. Both entire original EndTime images and their original physical first
vectors are retained exactly, including time zero. No new phase is chosen.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedPrescribedUnits

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedBoundaryFraming
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

theorem actualGenericReducedChart_symmL (i : ActualGenericReducedChartIndex G E)
    (p : Surface d) (hp : p ∈ (actualGenericReducedChart G E R i).baseSet) (c : ℂ) :
    letI := G.ambientCharts
    letI := i.atlas
    letI := (actualGenericReducedLineGeometry G E R).fiberBundle
    (actualGenericReducedChart G E R i).symmL ℂ p c =
      actualGenericReducedLocalFrame G E R i.ambient i.column p hp c := by
  letI := G.ambientCharts
  letI := i.atlas
  letI := (actualGenericReducedLineGeometry G E R).fiberBundle
  let e := actualGenericReducedChart G E R i
  rw [Trivialization.symmL_apply e hp c]
  have hc : (e (TotalSpace.mk' ℂ p
      (actualGenericReducedLocalFrame G E R i.ambient i.column p hp c))).2 = c := by
    change inner ℂ (actualGenericReducedLocalUnit G E R i.ambient i.column p)
      ((actualGenericReducedLocalFrame G E R i.ambient i.column p hp c) :
        E.AmbientFiber (surfaceMap d p)) = c
    rw [actualGenericReducedLocalFrame_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, actualGenericReducedLocalUnit_norm G E R i.ambient i.column p hp]
    simp
  have h := e.symm_apply_apply_mk hp
    (actualGenericReducedLocalFrame G E R i.ambient i.column p hp c)
  rwa [hc] at h

theorem actualGenericReducedChart_symmL_real (i : ActualGenericReducedChartIndex G E)
    (p : Surface d) (hp : p ∈ (actualGenericReducedChart G E R i).baseSet) (c : ℂ) :
    letI := G.ambientCharts
    letI := i.atlas
    letI := (actualGenericReducedLineGeometry G E R).fiberBundle
    (actualGenericReducedChart G E R i).symmL ℝ p c =
      actualGenericReducedLocalFrame G E R i.ambient i.column p hp c := by
  letI := G.ambientCharts
  letI := i.atlas
  letI := (actualGenericReducedLineGeometry G E R).fiberBundle
  rw [Trivialization.symmL_apply _ hp c,
    ← Trivialization.symmL_apply (R := ℂ) _ hp c]
  exact actualGenericReducedChart_symmL G E R i p hp c

def actualGenericReducedOuterChartIndex : ActualGenericReducedChartIndex G E := by
  letI := G.ambientCharts
  exact ⟨E.outer, inferInstance, 0⟩

def actualGenericReducedInnerChartIndex : ActualGenericReducedChartIndex G E := by
  letI := G.ambientCharts
  exact ⟨E.inner, inferInstance, 0⟩

/-- No replacement unit: the chart's inverse at one is the original prescribed
physical first vector on every original end point. -/
def actualGenericReducedBoundaryFraming (hR : ReductionEndCondition E R) :
    ReducedBoundaryFraming E (actualGenericReducedLineGeometry G E R) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  letI := (actualGenericReducedLineGeometry G E R).fiberBundle
  refine {
    outer := actualGenericReducedChart G E R (actualGenericReducedOuterChartIndex G E)
    inner := actualGenericReducedChart G E R (actualGenericReducedInnerChartIndex G E)
    outerAtlas := actualGenericReducedChart_memAtlas G E R (actualGenericReducedOuterChartIndex G E)
    innerAtlas := actualGenericReducedChart_memAtlas G E R (actualGenericReducedInnerChartIndex G E)
    outer_end := ?_
    inner_end := ?_
    outer_unit := ?_
    inner_unit := ?_
  }
  · rintro q ⟨p, rfl⟩
    exact actualGenericReducedFrameDomain_outerEnd G E R hR p
  · rintro q ⟨p, rfl⟩
    exact actualGenericReducedFrameDomain_innerEnd G E R hR p
  · intro p
    rw [actualGenericReducedChart_symmL G E R (actualGenericReducedOuterChartIndex G E)
      (outerSurfaceEnd d p) (actualGenericReducedFrameDomain_outerEnd G E R hR p) 1,
      actualGenericReducedLocalFrame_apply, one_smul]
    exact actualGenericReducedLocalUnit_outerEnd G E R hR p
  · intro p
    rw [actualGenericReducedChart_symmL G E R (actualGenericReducedInnerChartIndex G E)
      (innerSurfaceEnd d p) (actualGenericReducedFrameDomain_innerEnd G E R hR p) 1,
      actualGenericReducedLocalFrame_apply, one_smul]
    exact actualGenericReducedLocalUnit_innerEnd G E R hR p

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedBoundaryFraming
end
end

/- BEGIN EXACT BODY 7: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalConnection -/
section

/-!
Actual Hermitian local connections on the SAME arbitrary original reduced line.
The local operators are the native chart connections of the actual unit atlas.
Their original real laws and smoothness are supplied by the verified generic
chart constructor; their complex and Hermitian laws are derived from the actual
physical unit-coordinate isometry. The same actual chart units are parallel.
No global triviality or flatness of the generic reduced line is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedBoundaryFraming
open KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalConnection
private def scalarHermitian : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).bilinearComp Complex.conjCLE.toContinuousLinearMap
    (ContinuousLinearMap.id ℝ ℂ)
private theorem scalarHermitian_apply (z w : ℂ) : scalarHermitian z w = inner ℂ z w := by
  simp [scalarHermitian, RCLike.inner_apply, mul_comm]

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (i : ActualGenericReducedChartIndex G E)
local notation "L" => ReducedFiber E R
local notation "H" => actualGenericReducedLineGeometry G E R
local notation "e" => actualGenericReducedChart G E R i

def actualGenericReducedLocalCoefficient (s : (p : Surface d) → L p) (p : Surface d) : ℂ := by
  letI := G.ambientCharts
  letI := i.atlas
  exact inner ℂ (actualGenericReducedLocalUnit G E R i.ambient i.column p)
    (s p : E.AmbientFiber (surfaceMap d p))

theorem actualGenericReducedLocalUnit_zero_of_notMem (p : Surface d) (hp : p ∉ (e).baseSet) :
    letI := G.ambientCharts
    letI := i.atlas
    actualGenericReducedLocalUnit G E R i.ambient i.column p = 0 := by
  letI := G.ambientCharts
  letI := i.atlas
  change p ∉ actualGenericReducedFrameDomain G E R i.ambient i.column at hp
  have hz : actualGenericReducedProjectedVector G E R i.ambient i.column p = 0 := by
    by_cases hb : surfaceMap d p ∈ i.ambient.baseSet
    · by_contra hn
      exact hp ⟨hb, hn⟩
    · simp only [actualGenericReducedProjectedVector,
        Trivialization.symmL_apply_of_notMem _ hb, map_zero]
  simp only [actualGenericReducedLocalUnit, hz, smul_zero]

theorem actualGenericReducedChartCoordinates_eq (s : (p : Surface d) → L p) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := (H).fiberBundle
    letI := (H).realBundle
    letI := (H).smoothBundle
    letI := actualGenericReducedChart_memAtlas G E R i
    chartCoordinates e s = actualGenericReducedLocalCoefficient G E R i s := by
  classical
  letI := G.ambientCharts
  letI := i.atlas
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  letI := actualGenericReducedChart_memAtlas G E R i
  funext p
  change (e).linearMapAt ℝ p (s p) = _
  rw [Trivialization.linearMapAt_apply]
  by_cases hp : p ∈ (e).baseSet
  · rw [if_pos hp]
    rfl
  · rw [if_neg hp]
    change 0 = inner ℂ (actualGenericReducedLocalUnit G E R i.ambient i.column p)
      (s p : E.AmbientFiber (surfaceMap d p))
    rw [actualGenericReducedLocalUnit_zero_of_notMem G E R i p hp, inner_zero_left]

def actualGenericReducedLocalConnection (s : (p : Surface d) → L p) (p : Surface d) :
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] L p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  letI := actualGenericReducedChart_memAtlas G E R i
  exact chartConnection (I := 𝓡 2) e s p

theorem actualGenericReducedLocalConnection_laws :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := (H).fiberBundle
    letI := (H).realBundle
    IsCovariantDerivativeOn ℂ (actualGenericReducedLocalConnection G E R i) (e).baseSet := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  letI := actualGenericReducedChart_memAtlas G E R i
  exact chartConnection_laws (I := 𝓡 2) e

theorem actualGenericReducedLocalConnection_smooth :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := (H).fiberBundle
    letI := (H).realBundle
    ContMDiffCovariantDerivativeOn ℂ ∞
      (actualGenericReducedLocalConnection G E R i) (e).baseSet := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  letI := actualGenericReducedChart_memAtlas G E R i
  exact chartConnection_smooth (I := 𝓡 2) e

theorem actualGenericReducedLocalCoefficient_smoothOn
    (s : (p : Surface d) → L p) (hs : SmoothReducedSection E H s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (actualGenericReducedLocalCoefficient G E R i s) (e).baseSet := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  letI := actualGenericReducedChart_memAtlas G E R i
  have h := chartCoordinates_contMDiffOn (I := 𝓡 2) e s hs.contMDiffOn
  rw [actualGenericReducedChartCoordinates_eq G E R i s] at h
  exact h

theorem actualGenericReducedLocalConnection_apply (s : (p : Surface d) → L p)
    (p : Surface d) (hp : p ∈ (e).baseSet) :
    letI := G.ambientCharts
    letI := i.atlas
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    actualGenericReducedLocalConnection G E R i s p v =
      actualGenericReducedLocalFrame G E R i.ambient i.column p hp
        (mvfderiv (𝓡 2) (actualGenericReducedLocalCoefficient G E R i s) p v) := by
  letI := G.ambientCharts
  letI := i.atlas
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  letI := actualGenericReducedChart_memAtlas G E R i
  intro v
  change (e).symmL ℝ p (mvfderiv (𝓡 2) (chartCoordinates e s) p v) = _
  rw [actualGenericReducedChartCoordinates_eq G E R i s,
    actualGenericReducedChart_symmL_real G E R i p hp]

theorem actualGenericReducedLocalConnection_coordinates (s : (p : Surface d) → L p)
    (p : Surface d) (hp : p ∈ (e).baseSet) :
    letI := G.ambientCharts
    letI := i.atlas
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    actualGenericReducedLocalCoordinates G E R i.ambient i.column p hp
        (actualGenericReducedLocalConnection G E R i s p v) =
      mvfderiv (𝓡 2) (actualGenericReducedLocalCoefficient G E R i s) p v := by
  letI := G.ambientCharts
  letI := i.atlas
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  rw [actualGenericReducedLocalConnection_apply G E R i s p hp]
  exact (actualGenericReducedLocalFrame G E R i.ambient i.column p hp).symm_apply_apply _

theorem actualGenericReducedLocalCoefficient_complex_smul
    (f : Surface d → ℂ) (s : (p : Surface d) → L p) :
    actualGenericReducedLocalCoefficient G E R i (fun p => f p • s p) =
      fun p => f p • actualGenericReducedLocalCoefficient G E R i s p := by
  letI := G.ambientCharts
  letI := i.atlas
  funext p
  change inner ℂ (actualGenericReducedLocalUnit G E R i.ambient i.column p)
    (f p • (s p : E.AmbientFiber (surfaceMap d p))) = _
  rw [inner_smul_right]
  rfl

theorem actualGenericReducedLocalCoefficient_eq_coordinates
    (s : (p : Surface d) → L p) (p : Surface d) (hp : p ∈ (e).baseSet) :
    letI := G.ambientCharts
    letI := i.atlas
    actualGenericReducedLocalCoefficient G E R i s p =
      actualGenericReducedLocalCoordinates G E R i.ambient i.column p hp (s p) := by
  letI := G.ambientCharts
  letI := i.atlas
  exact (actualGenericReducedLocalCoordinates_apply G E R i.ambient i.column p hp (s p)).symm

theorem actualGenericReducedLocalConnection_complexLeibniz
    (f : Surface d → ℂ) (s : (p : Surface d) → L p)
    (hf : letI := G.surfaceCharts; ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hs : SmoothReducedSection E H s) (p : Surface d) (hp : p ∈ (e).baseSet) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    actualGenericReducedLocalConnection G E R i (fun q => f q • s q) p v =
      f p • actualGenericReducedLocalConnection G E R i s p v +
        (mvfderiv (𝓡 2) f p v) • s p := by
  letI := G.ambientCharts
  letI := i.atlas
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  have hc := (actualGenericReducedLocalCoefficient_smoothOn G E R i s hs).contMDiffAt
    ((e).open_baseSet.mem_nhds hp)
  have hd := local_mvfderiv_bilinear (𝓡 2)
    (F := ℂ) (G := ℂ) (R := ℂ) (ContinuousLinearMap.lsmul ℝ ℂ)
    f (actualGenericReducedLocalCoefficient G E R i s) p
    (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) v
  simp only [ContinuousLinearMap.lsmul_apply] at hd
  rw [actualGenericReducedLocalConnection_apply G E R i _ p hp,
    actualGenericReducedLocalCoefficient_complex_smul, hd, map_add, map_smul, map_smul,
    actualGenericReducedLocalConnection_apply G E R i s p hp,
    actualGenericReducedLocalCoefficient_eq_coordinates G E R i s p hp]
  change _ + _ • ((actualGenericReducedLocalFrame G E R i.ambient i.column p hp)
    ((actualGenericReducedLocalFrame G E R i.ambient i.column p hp).symm (s p))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem actualGenericReducedLocalConnection_hermitian
    (s t : (p : Surface d) → L p)
    (hs : SmoothReducedSection E H s) (ht : SmoothReducedSection E H t)
    (p : Surface d) (hp : p ∈ (e).baseSet) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    mvfderiv (𝓡 2) (fun q => inner ℂ (s q) (t q)) p v =
      inner ℂ (actualGenericReducedLocalConnection G E R i s p v) (t p) +
        inner ℂ (s p) (actualGenericReducedLocalConnection G E R i t p v) := by
  letI := G.ambientCharts
  letI := i.atlas
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  have hsc := (actualGenericReducedLocalCoefficient_smoothOn G E R i s hs).contMDiffAt
    ((e).open_baseSet.mem_nhds hp)
  have htc := (actualGenericReducedLocalCoefficient_smoothOn G E R i t ht).contMDiffAt
    ((e).open_baseSet.mem_nhds hp)
  have he : (fun q => inner ℂ (s q) (t q)) =ᶠ[𝓝 p]
      (fun q => scalarHermitian (actualGenericReducedLocalCoefficient G E R i s q)
        (actualGenericReducedLocalCoefficient G E R i t q)) := by
    filter_upwards [(e).open_baseSet.mem_nhds hp] with q hq
    rw [scalarHermitian_apply, actualGenericReducedLocalCoefficient_eq_coordinates G E R i s q hq,
      actualGenericReducedLocalCoefficient_eq_coordinates G E R i t q hq]
    exact ((actualGenericReducedLocalCoordinates G E R i.ambient i.column q hq).inner_map_map
      (s q) (t q)).symm
  have hd := local_mvfderiv_bilinear (𝓡 2)
    (F := ℂ) (G := ℂ) (R := ℂ) scalarHermitian
    (actualGenericReducedLocalCoefficient G E R i s)
    (actualGenericReducedLocalCoefficient G E R i t) p
    (hsc.mdifferentiableAt (by simp)) (htc.mdifferentiableAt (by simp)) v
  have heD : mvfderiv (𝓡 2) (fun q => inner ℂ (s q) (t q)) p =
      mvfderiv (𝓡 2) (fun q =>
        scalarHermitian (actualGenericReducedLocalCoefficient G E R i s q)
          (actualGenericReducedLocalCoefficient G E R i t q)) p := by
    simp only [mvfderiv]
    rw [he.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℂ)), he.eq_of_nhds]
    apply ContinuousLinearMap.ext
    intro w
    rfl
  rw [heD, hd]
  rw [← (actualGenericReducedLocalCoordinates G E R i.ambient i.column p hp).inner_map_map
      (actualGenericReducedLocalConnection G E R i s p v) (t p),
    ← (actualGenericReducedLocalCoordinates G E R i.ambient i.column p hp).inner_map_map
      (s p) (actualGenericReducedLocalConnection G E R i t p v),
    actualGenericReducedLocalConnection_coordinates G E R i s p hp,
    actualGenericReducedLocalConnection_coordinates G E R i t p hp,
    scalarHermitian_apply, scalarHermitian_apply,
    actualGenericReducedLocalCoefficient_eq_coordinates G E R i s p hp,
    actualGenericReducedLocalCoefficient_eq_coordinates G E R i t p hp]
  exact add_comm _ _

theorem actualGenericReducedLocalConnection_parallel (c : ℂ)
    (p : Surface d) (hp : p ∈ (e).baseSet) :
    letI := (H).fiberBundle
    actualGenericReducedLocalConnection G E R i
      (fun q => (e).symmL ℂ q c) p = 0 := by
  letI := G.ambientCharts
  letI := i.atlas
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  letI := actualGenericReducedChart_memAtlas G E R i
  have he : actualGenericReducedLocalCoefficient G E R i (fun q => (e).symmL ℂ q c) =ᶠ[𝓝 p]
      (fun _ => c) := by
    filter_upwards [(e).open_baseSet.mem_nhds hp] with q hq
    rw [actualGenericReducedLocalCoefficient_eq_coordinates G E R i _ q hq,
      actualGenericReducedChart_symmL G E R i q hq c]
    exact (actualGenericReducedLocalFrame G E R i.ambient i.column q hq).symm_apply_apply c
  have hzero : mvfderiv (𝓡 2)
      (actualGenericReducedLocalCoefficient G E R i (fun q => (e).symmL ℂ q c)) p = 0 := by
    simp only [mvfderiv]
    rw [he.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℂ)), mfderiv_const]
    simp only [ContinuousLinearMap.comp_zero]
  apply ContinuousLinearMap.ext
  intro v
  rw [actualGenericReducedLocalConnection_apply G E R i _ p hp, hzero]
  simp

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalConnection
end
end

/- BEGIN EXACT BODY 8: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedHermitianSeed -/
section

/-!
An actual global smooth Hermitian connection on EVERY original reduced line.
The genuine locally finite smooth partition is constructed subordinate to the
actual unit atlas already built on the original inclusion-induced topology.
Its finite sums use only actual local unit connections; complex Leibniz and
physical Hermitian compatibility follow from their proved local laws and the
partition sum equal to one. No global nonzero section or flatness is assumed.
The prescribed compact end patch is a subsequent construction step.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalConnection
open KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedHermitianSeed
private def scalarHermitian : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).bilinearComp Complex.conjCLE.toContinuousLinearMap
    (ContinuousLinearMap.id ℝ ℂ)
private theorem scalarHermitian_apply (z w : ℂ) : scalarHermitian z w = inner ℂ z w := by
  simp [scalarHermitian, RCLike.inner_apply, mul_comm]

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
local notation "L" => ReducedFiber E R
local notation "H" => actualGenericReducedLineGeometry G E R

def actualGenericReducedUnitDomain (q : Surface d) : Set (Surface d) :=
  (actualGenericReducedChart G E R (actualGenericReducedChartIndexAt G E R q)).baseSet

def actualGenericReducedUnitPartitionData :
    letI := G.surfaceCharts
    {ρ : SmoothPartitionOfUnity (Surface d) (𝓡 2) (Surface d) //
      ρ.IsSubordinate (actualGenericReducedUnitDomain G E R)} := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI : LocallyCompactSpace (Surface d) := ChartedSpace.locallyCompactSpace (Model 2) _
  have hU : ∀ q, IsOpen (actualGenericReducedUnitDomain G E R q) := fun q =>
    (actualGenericReducedChart G E R (actualGenericReducedChartIndexAt G E R q)).open_baseSet
  have hcover : (univ : Set (Surface d)) ⊆ ⋃ q, actualGenericReducedUnitDomain G E R q := by
    intro p hp
    exact mem_iUnion.mpr ⟨p, actualGenericReducedChartIndexAt_mem G E R p⟩
  have h := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ
    (actualGenericReducedUnitDomain G E R) hU hcover
  exact ⟨h.choose, h.choose_spec⟩

def actualGenericReducedUnitPartition :
    letI := G.surfaceCharts
    SmoothPartitionOfUnity (Surface d) (𝓡 2) (Surface d) :=
  (actualGenericReducedUnitPartitionData G E R).val

theorem actualGenericReducedUnitPartition_subordinate :
    letI := G.surfaceCharts
    (actualGenericReducedUnitPartition G E R).IsSubordinate (actualGenericReducedUnitDomain G E R) :=
  (actualGenericReducedUnitPartitionData G E R).property

local notation "ρ" => actualGenericReducedUnitPartition G E R
local notation "U" => actualGenericReducedUnitDomain G E R

def actualGenericReducedHermitianSeed : ReducedConnection E H := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  let cov := fun q => actualGenericReducedLocalConnection G E R (actualGenericReducedChartIndexAt G E R q)
  have hcov : ∀ q, IsCovariantDerivativeOn ℂ (cov q) (U q) := fun q =>
    actualGenericReducedLocalConnection_laws G E R (actualGenericReducedChartIndexAt G E R q)
  exact connection ρ U (actualGenericReducedUnitPartition_subordinate G E R) cov hcov

theorem actualGenericReducedHermitianSeed_smooth :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := (H).fiberBundle
    letI := (H).realBundle
    CovariantDerivative.ContMDiffCovariantDerivative (actualGenericReducedHermitianSeed G E R) ∞ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  let cov := fun q => actualGenericReducedLocalConnection G E R (actualGenericReducedChartIndexAt G E R q)
  have hcov : ∀ q, IsCovariantDerivativeOn ℂ (cov q) (U q) := fun q =>
    actualGenericReducedLocalConnection_laws G E R (actualGenericReducedChartIndexAt G E R q)
  exact connection_smooth ρ U (actualGenericReducedUnitPartition_subordinate G E R) cov hcov
    (fun q => (actualGenericReducedChart G E R (actualGenericReducedChartIndexAt G E R q)).open_baseSet)
    (fun q => actualGenericReducedLocalConnection_smooth G E R (actualGenericReducedChartIndexAt G E R q))

theorem actualGenericReducedHermitianSeed_apply (s : (p : Surface d) → L p) (p : Surface d) :
    letI := G.surfaceCharts
    ∀ v : TangentSpace (𝓡 2) p,
    actualGenericReducedHermitianSeed G E R s p v =
      ∑ q ∈ (ρ).finsupport p, ρ q p •
        actualGenericReducedLocalConnection G E R (actualGenericReducedChartIndexAt G E R q) s p v := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  intro v
  change (∑ q ∈ (ρ).finsupport p, ρ q p •
    actualGenericReducedLocalConnection G E R (actualGenericReducedChartIndexAt G E R q) s p) v = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

theorem actualGenericReducedUnitPartition_mem_domain {q p : Surface d} :
    letI := G.surfaceCharts
    q ∈ (ρ).finsupport p → p ∈ U q := by
  letI := G.surfaceCharts
  intro hq
  exact actualGenericReducedUnitPartition_subordinate G E R q
    (subset_closure (((ρ).mem_finsupport p).mp hq))

theorem actualGenericReducedHermitianSeed_complexLeibniz
    (f : Surface d → ℂ) (s : (p : Surface d) → L p)
    (hf : letI := G.surfaceCharts; ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hs : SmoothReducedSection E H s) (p : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    actualGenericReducedHermitianSeed G E R (fun z => f z • s z) p v =
      f p • actualGenericReducedHermitianSeed G E R s p v + (mvfderiv (𝓡 2) f p v) • s p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  rw [actualGenericReducedHermitianSeed_apply, actualGenericReducedHermitianSeed_apply]
  calc
    _ = ∑ q ∈ (ρ).finsupport p, ρ q p •
        (f p • actualGenericReducedLocalConnection G E R (actualGenericReducedChartIndexAt G E R q) s p v +
          (mvfderiv (𝓡 2) f p v) • s p) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [actualGenericReducedLocalConnection_complexLeibniz G E R
        (actualGenericReducedChartIndexAt G E R q) f s hf hs p
        (actualGenericReducedUnitPartition_mem_domain G E R hq) v]
    _ = f p • (∑ q ∈ (ρ).finsupport p, ρ q p •
          actualGenericReducedLocalConnection G E R (actualGenericReducedChartIndexAt G E R q) s p v) +
        (∑ q ∈ (ρ).finsupport p, ρ q p) • ((mvfderiv (𝓡 2) f p v) • s p) := by
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      exact smul_comm _ _ _
    _ = _ := by rw [(ρ).sum_finsupport p (mem_univ p), one_smul]

/-- A pointwise real bilinear representation of the SAME physical Hermitian
pairing; no regularity of the pointwise chart selector is asserted or needed. -/
def actualGenericReducedPhysicalHermitian (p : Surface d) : L p →L[ℝ] L p →L[ℝ] ℂ := by
  letI := G.ambientCharts
  let i := actualGenericReducedChartIndexAt G E R p
  letI := i.atlas
  let C := (actualGenericReducedLocalCoordinates G E R i.ambient i.column p
    (actualGenericReducedChartIndexAt_mem G E R p)).toContinuousLinearEquiv.toContinuousLinearMap
  exact scalarHermitian.bilinearComp (C.restrictScalars ℝ) (C.restrictScalars ℝ)

theorem actualGenericReducedPhysicalHermitian_apply (p : Surface d) (v w : L p) :
    actualGenericReducedPhysicalHermitian G E R p v w = inner ℂ v w := by
  letI := G.ambientCharts
  let i := actualGenericReducedChartIndexAt G E R p
  letI := i.atlas
  change scalarHermitian
    (actualGenericReducedLocalCoordinates G E R i.ambient i.column p
      (actualGenericReducedChartIndexAt_mem G E R p) v)
    (actualGenericReducedLocalCoordinates G E R i.ambient i.column p
      (actualGenericReducedChartIndexAt_mem G E R p) w) = _
  rw [scalarHermitian_apply]
  exact (actualGenericReducedLocalCoordinates G E R i.ambient i.column p
    (actualGenericReducedChartIndexAt_mem G E R p)).inner_map_map v w

theorem actualGenericReducedHermitianSeed_hermitian
    (s t : (p : Surface d) → L p) (hs : SmoothReducedSection E H s) (ht : SmoothReducedSection E H t)
    (p : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    mvfderiv (𝓡 2) (fun z => inner ℂ (s z) (t z)) p v =
      inner ℂ (actualGenericReducedHermitianSeed G E R s p v) (t p) +
        inner ℂ (s p) (actualGenericReducedHermitianSeed G E R t p v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  symm
  rw [← actualGenericReducedPhysicalHermitian_apply G E R p,
    ← actualGenericReducedPhysicalHermitian_apply G E R p,
    actualGenericReducedHermitianSeed_apply, actualGenericReducedHermitianSeed_apply,
    realBilinear_weighted_sum]
  calc
    _ = ∑ q ∈ (ρ).finsupport p, ρ q p •
        (mvfderiv (𝓡 2) (fun z => inner ℂ (s z) (t z)) p v) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [actualGenericReducedPhysicalHermitian_apply, actualGenericReducedPhysicalHermitian_apply,
        ← actualGenericReducedLocalConnection_hermitian G E R
          (actualGenericReducedChartIndexAt G E R q) s t hs ht p
          (actualGenericReducedUnitPartition_mem_domain G E R hq) v]
    _ = _ := by rw [← Finset.sum_smul, (ρ).sum_finsupport p (mem_univ p), one_smul]

/-- The literal original compatibility predicate is the OUTPUT of the actual
locally finite construction, for every original R on the same metric line. -/
theorem actualGenericReducedHermitianSeed_compatible :
    ReducedCompatible E H (actualGenericReducedHermitianSeed G E R) := by
  refine ⟨actualGenericReducedHermitianSeed_smooth G E R, ?_, ?_⟩
  · intro f s hf hs p v
    exact actualGenericReducedHermitianSeed_complexLeibniz G E R f s hf hs p v
  · intro s t hs ht p v
    exact actualGenericReducedHermitianSeed_hermitian G E R s t hs ht p v

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedHermitianSeed
end
end

/- BEGIN EXACT BODY 9: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedReferenceCutoff -/
section

/-!
Actual smooth cutoffs for every original R satisfying its exact prescribed end
condition. Their supports lie in the actual nonzero projected-column domains
and the pullbacks of the two disjoint ORIGINAL ambient seams. They are one on
both ENTIRE original ends and on an actually supplied common positive-width
compact source collar. The only compactness input is the actual source Circle.
No line reference or compact-side raw-frame unit norm is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedPrescribedUnits

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedReferenceCutoff
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

/-- Literal original source-boundary parametrizations. -/
def actualGenericSourceEndBoundary (side : Bool) : Circle → SourceBoundary d :=
  match side with
  | false => innerSourceBoundary d
  | true => outerSourceBoundary d

def actualGenericSourceEndWithZero (side : Bool) (p : Circle × EndTime) : Surface d :=
  surfaceEnd d (actualGenericSourceEndBoundary (d := d) side p.1, p.2)

def actualGenericSourceCollar (side : Bool) :
    Circle × CollarTime (globalCollarWidth d) → PuncturedSource d :=
  match side with
  | false => restrictedInnerSourceCollar d
  | true => restrictedOuterSourceCollar d

theorem actualGenericSourceEndBoundary_continuous (side : Bool) :
    Continuous (fun c : Circle => (actualGenericSourceEndBoundary (d := d) side c).val) := by
  cases side
  · change Continuous (innerSourceCircle d)
    have h := (restrictedInnerSourceCollar_smooth d).continuous.comp
      (continuous_id.prodMk (continuous_const (y := globalCollarTimeZero d)))
    change Continuous (fun c : Circle =>
      restrictedInnerSourceCollar d (c, globalCollarTimeZero d)) at h
    simpa only [restrictedInnerSourceCollar_zero] using h
  · change Continuous (outerSourceCircle d)
    have h := (restrictedOuterSourceCollar_smooth d).continuous.comp
      (continuous_id.prodMk (continuous_const (y := globalCollarTimeZero d)))
    change Continuous (fun c : Circle =>
      restrictedOuterSourceCollar d (c, globalCollarTimeZero d)) at h
    simpa only [restrictedOuterSourceCollar_zero] using h

def actualGenericSourceClosedEnd (side : Bool) : Set (Surface d) :=
  attachCollapse (SourceBoundary d) ⁻¹'
    range (fun c : Circle => (actualGenericSourceEndBoundary (d := d) side c).val)

theorem actualGenericSourceClosedEnd_eq_range (side : Bool) :
    actualGenericSourceClosedEnd (d := d) side =
      range (actualGenericSourceEndWithZero (d := d) side) :=
  attachCollapse_preimage_boundary_range (SourceBoundary d)
    (actualGenericSourceEndBoundary (d := d) side)

theorem actualGenericSourceClosedEnd_isClosed (side : Bool) :
    IsClosed (actualGenericSourceClosedEnd (d := d) side) := by
  have hc := isCompact_range (actualGenericSourceEndBoundary_continuous (d := d) side)
  exact hc.isClosed.preimage (attachCollapse_continuous (SourceBoundary d))

/-- The actual local projected first-column domain on the corresponding side. -/
def actualGenericReducedEndFrameDomain (side : Bool) : Set (Surface d) := by
  letI := G.ambientCharts
  exact match side with
    | false => actualGenericReducedFrameDomain G E R E.inner 0
    | true => actualGenericReducedFrameDomain G E R E.outer 0

theorem actualGenericReducedEndFrameDomain_isOpen (side : Bool) :
    IsOpen (actualGenericReducedEndFrameDomain G E R side) := by
  letI := G.ambientCharts
  cases side
  · exact actualGenericReducedFrameDomain_isOpen G E R E.inner 0
  · exact actualGenericReducedFrameDomain_isOpen G E R E.outer 0

theorem actualGenericReducedEndFrameDomain_contains_end
    (hR : ReductionEndCondition E R) (side : Bool) :
    actualGenericSourceClosedEnd (d := d) side ⊆ actualGenericReducedEndFrameDomain G E R side := by
  letI := G.ambientCharts
  rw [actualGenericSourceClosedEnd_eq_range]
  rintro x ⟨p, rfl⟩
  cases side
  · exact actualGenericReducedFrameDomain_innerEnd G E R hR p
  · exact actualGenericReducedFrameDomain_outerEnd G E R hR p

theorem actualGenericSourceClosedEnd_mapsTo_seam (side : Bool) :
    MapsTo (surfaceMap d) (actualGenericSourceClosedEnd (d := d) side)
      (originalSeamOpen G side) := by
  rw [actualGenericSourceClosedEnd_eq_range]
  rintro x ⟨p, rfl⟩
  apply originalClosedEnd_subset_seam G side
  rw [originalClosedEnd_eq_range]
  cases side
  · exact ⟨(unknotRepresentative p.1, p.2), (surfaceMap_innerEnd d p).symm⟩
  · exact ⟨(K p.1, p.2), (surfaceMap_outerEnd d p).symm⟩

private theorem compactSourceCollar_zero_mem_end (side : Bool) (c : Circle) :
    surfaceCore d (actualGenericSourceCollar (d := d) side (c, globalCollarTimeZero d)) ∈
      actualGenericSourceClosedEnd (d := d) side := by
  change attachCollapse (SourceBoundary d)
    (core (SourceBoundary d) (actualGenericSourceCollar (d := d) side
      (c, globalCollarTimeZero d))) ∈
        range (fun z : Circle => (actualGenericSourceEndBoundary (d := d) side z).val)
  rw [attachCollapse_core]
  refine ⟨c, ?_⟩
  cases side
  · exact (restrictedInnerSourceCollar_zero d c).symm
  · exact (restrictedOuterSourceCollar_zero d c).symm

structure ActualGenericReducedReferenceEndCutoffData (side : Bool) where
  toFun : Surface d → ℝ
  smooth : letI := G.surfaceCharts; letI := G.surfaceManifold
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ toFun
  bounds : ∀ p, toFun p ∈ Icc (0 : ℝ) 1
  support : tsupport toFun ⊆ actualGenericReducedEndFrameDomain G E R side ∩
    (surfaceMap d ⁻¹' (originalSeamOpen G side : Set (Ambient d)))
  originalEnd : ∀ p : Circle × EndTime,
    toFun (actualGenericSourceEndWithZero (d := d) side p) = 1
  radius : ℝ
  radius_pos : 0 < radius
  compact : ∀ p : Circle × CollarTime (globalCollarWidth d), p.2.val < radius →
    toFun (surfaceCore d (actualGenericSourceCollar (d := d) side p)) = 1

theorem exists_actualGenericReducedReferenceEndCutoffData
    (hR : ReductionEndCondition E R) (side : Bool) :
    Nonempty (ActualGenericReducedReferenceEndCutoffData G E R side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI : LocallyCompactSpace (Surface d) := ChartedSpace.locallyCompactSpace (Model 2) _
  let U := actualGenericReducedEndFrameDomain G E R side ∩
    (surfaceMap d ⁻¹' (originalSeamOpen G side : Set (Ambient d)))
  have hU : IsOpen U := (actualGenericReducedEndFrameDomain_isOpen G E R side).inter
    ((originalSeamOpen G side).isOpen.preimage G.surfaceEmbedding.isEmbedding.continuous)
  have hAU : actualGenericSourceClosedEnd (d := d) side ⊆ U := fun p hp =>
    ⟨actualGenericReducedEndFrameDomain_contains_end G E R hR side hp,
      actualGenericSourceClosedEnd_mapsTo_seam G side hp⟩
  have hdis : Disjoint Uᶜ (actualGenericSourceClosedEnd (d := d) side) :=
    Set.disjoint_left.mpr (fun p hp hA => hp (hAU hA))
  obtain ⟨b, hbzero, hbone, hbound⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2)
      hU.isClosed_compl (actualGenericSourceClosedEnd_isClosed (d := d) side) hdis (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : Surface d → ℝ) ⊆ U := by
    intro p hp
    by_contra hout
    have he : (b : Surface d → ℝ) =ᶠ[𝓝 p] (0 : Surface d → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hp
  let g : Circle × CollarTime (globalCollarWidth d) → Surface d :=
    fun p => surfaceCore d (actualGenericSourceCollar (d := d) side p)
  have hg : Continuous g := by
    cases side
    · exact G.surfaceCore_smooth.continuous.comp (restrictedInnerSourceCollar_smooth d).continuous
    · exact G.surfaceCore_smooth.continuous.comp (restrictedOuterSourceCollar_smooth d).continuous
  have hnear : actualGenericSourceClosedEnd (d := d) side ⊆ interior {p | b p = 1} := by
    intro p hp
    exact mem_interior_iff_mem_nhds.mpr (hbone.filter_mono (nhds_le_nhdsSet hp))
  have hzero : (univ : Set Circle) ×ˢ {globalCollarTimeZero d} ⊆
      g ⁻¹' interior {p | b p = 1} := by
    rintro ⟨c, t⟩ ⟨_, ht⟩
    rcases Set.mem_singleton_iff.mp ht with rfl
    exact hnear (compactSourceCollar_zero_mem_end side c)
  obtain ⟨V, T, _, hT, hVall, hTzero, hVT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (isOpen_interior.preimage hg) hzero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hT.mem_nhds (hTzero (Set.mem_singleton (globalCollarTimeZero d))))
  have hcompact : ∀ p : Circle × CollarTime (globalCollarWidth d), p.2.val < r →
      b (g p) = 1 := by
    intro p hp
    have hdist : dist p.2 (globalCollarTimeZero d) < r := by
      change dist (p.2 : ℝ) (0 : ℝ) < r
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg p.2.property.1] using hp
    have hp' : g p ∈ interior {q : Surface d | b q = 1} :=
      hVT ⟨hVall (Set.mem_univ p.1), hball hdist⟩
    exact (interior_subset : interior {q : Surface d | b q = 1} ⊆ {q | b q = 1}) hp'
  refine ⟨{
    toFun := b
    smooth := b.contMDiff
    bounds := hbound
    support := hbsupp
    originalEnd := ?_
    radius := r
    radius_pos := hr
    compact := hcompact
  }⟩
  intro p
  apply hbone.self_of_nhdsSet
  rw [actualGenericSourceClosedEnd_eq_range]
  exact ⟨p, rfl⟩

def actualGenericReducedReferenceEndCutoffData (hR : ReductionEndCondition E R) (side : Bool) :
    ActualGenericReducedReferenceEndCutoffData G E R side :=
  Classical.choice (exists_actualGenericReducedReferenceEndCutoffData G E R hR side)

def actualGenericReducedReferenceEndCutoff (hR : ReductionEndCondition E R) (side : Bool) :
    Surface d → ℝ := (actualGenericReducedReferenceEndCutoffData G E R hR side).toFun

def actualGenericReducedReferenceCommonWidth (hR : ReductionEndCondition E R) : ℝ :=
  min (actualGenericReducedReferenceEndCutoffData G E R hR false).radius
    (actualGenericReducedReferenceEndCutoffData G E R hR true).radius

theorem actualGenericReducedReferenceCommonWidth_pos (hR : ReductionEndCondition E R) :
    0 < actualGenericReducedReferenceCommonWidth G E R hR :=
  lt_min (actualGenericReducedReferenceEndCutoffData G E R hR false).radius_pos
    (actualGenericReducedReferenceEndCutoffData G E R hR true).radius_pos

theorem actualGenericReducedReferenceEndCutoff_smooth (hR : ReductionEndCondition E R) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (actualGenericReducedReferenceEndCutoff G E R hR side) :=
  (actualGenericReducedReferenceEndCutoffData G E R hR side).smooth

theorem actualGenericReducedReferenceEndCutoff_support_disjoint (hR : ReductionEndCondition E R) :
    Disjoint (tsupport (actualGenericReducedReferenceEndCutoff G E R hR false))
      (tsupport (actualGenericReducedReferenceEndCutoff G E R hR true)) := by
  apply Set.disjoint_left.mpr
  intro p hi ho
  exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d)
    ((actualGenericReducedReferenceEndCutoffData G E R hR true).support ho).2
    ((actualGenericReducedReferenceEndCutoffData G E R hR false).support hi).2

theorem actualGenericReducedReferenceEndCutoff_compact
    (hR : ReductionEndCondition E R) (side : Bool)
    (p : Circle × CollarTime (globalCollarWidth d))
    (hp : p.2.val < actualGenericReducedReferenceCommonWidth G E R hR) :
    actualGenericReducedReferenceEndCutoff G E R hR side
        (surfaceCore d (actualGenericSourceCollar (d := d) side p)) = 1 ∧
      surfaceCore d (actualGenericSourceCollar (d := d) side p) ∈
        actualGenericReducedEndFrameDomain G E R side := by
  have hle : actualGenericReducedReferenceCommonWidth G E R hR ≤
      (actualGenericReducedReferenceEndCutoffData G E R hR side).radius := by
    cases side
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hone := (actualGenericReducedReferenceEndCutoffData G E R hR side).compact p (hp.trans_le hle)
  refine ⟨hone, ?_⟩
  apply ((actualGenericReducedReferenceEndCutoffData G E R hR side).support ?_).1
  apply subset_tsupport
  change (actualGenericReducedReferenceEndCutoffData G E R hR side).toFun
    (surfaceCore d (actualGenericSourceCollar (d := d) side p)) ≠ 0
  rw [hone]
  exact one_ne_zero

theorem actualGenericReducedReferenceEndCutoff_originalEnd
    (hR : ReductionEndCondition E R) (side : Bool) (p : Circle × EndTime) :
    actualGenericReducedReferenceEndCutoff G E R hR side
      (actualGenericSourceEndWithZero (d := d) side p) = 1 :=
  (actualGenericReducedReferenceEndCutoffData G E R hR side).originalEnd p

theorem actualGenericReducedReferenceEndCutoff_sum_le_one
    (hR : ReductionEndCondition E R) (p : Surface d) :
    actualGenericReducedReferenceEndCutoff G E R hR true p +
      actualGenericReducedReferenceEndCutoff G E R hR false p ≤ 1 := by
  by_cases ho : actualGenericReducedReferenceEndCutoff G E R hR true p = 0
  · rw [ho, zero_add]
    exact ((actualGenericReducedReferenceEndCutoffData G E R hR false).bounds p).2
  · have hts : p ∈ tsupport (actualGenericReducedReferenceEndCutoff G E R hR true) :=
      subset_tsupport _ ho
    have hi : actualGenericReducedReferenceEndCutoff G E R hR false p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h =>
        Set.disjoint_left.mp (actualGenericReducedReferenceEndCutoff_support_disjoint G E R hR) h hts)
    rw [hi, add_zero]
    exact ((actualGenericReducedReferenceEndCutoffData G E R hR true).bounds p).2

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedReferenceCutoff
end
end

/- BEGIN EXACT BODY 10: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedGlobalConnection -/
section

/-!
The actual original reduced-line connection with the SAME constructed unit
atlas, Hermitian seed, prescribed framing, and original two cutoff functions.
The three native operators are glued by their actual smooth weights. The
constructed connection equals the corresponding native chart operator on
both whole original ends and on genuine positive-width compact source collars.
The compatibility proof and literal ReducedFramedReference assembly follow
in a separate module; no such desired conclusion is an input here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedBoundaryFraming
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalConnection
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedHermitianSeed
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedReferenceCutoff
open KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedGlobalConnection
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (hR : ReductionEndCondition E R)
local notation "L" => ReducedFiber E R
local notation "H" => actualGenericReducedLineGeometry G E R
local notation "F" => actualGenericReducedBoundaryFraming G E R hR
local notation "χ" => actualGenericReducedReferenceEndCutoff G E R hR

def actualGenericReducedReferenceWeight (i : Fin 3) :
    letI := G.surfaceCharts
    C^∞⟮𝓡 2, Surface d; 𝓘(ℝ), ℝ⟯ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact ![⟨fun p => 1 - χ false p - χ true p,
      (contMDiff_const.sub (actualGenericReducedReferenceEndCutoff_smooth G E R hR false)).sub
        (actualGenericReducedReferenceEndCutoff_smooth G E R hR true)⟩,
    ⟨χ false, actualGenericReducedReferenceEndCutoff_smooth G E R hR false⟩,
    ⟨χ true, actualGenericReducedReferenceEndCutoff_smooth G E R hR true⟩] i

theorem actualGenericReducedReferenceWeight_sum (p : Surface d) :
    letI := G.surfaceCharts
    (∑ i : Fin 3, actualGenericReducedReferenceWeight G E R hR i p) = 1 := by
  letI := G.surfaceCharts
  simp only [actualGenericReducedReferenceWeight, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  change (1 - χ false p - χ true p) + (χ false p + χ true p) = 1
  ring

def actualGenericReducedReferencePartition :
    letI := G.surfaceCharts
    SmoothPartitionOfUnity (Fin 3) (𝓡 2) (Surface d) := by
  letI := G.surfaceCharts
  exact {
    toFun := actualGenericReducedReferenceWeight G E R hR
    locallyFinite' := locallyFinite_of_finite _
    nonneg' := by
      intro i p
      fin_cases i
      · change 0 ≤ 1 - χ false p - χ true p
        have h := actualGenericReducedReferenceEndCutoff_sum_le_one G E R hR p
        linarith
      · change 0 ≤ (actualGenericReducedReferenceEndCutoffData G E R hR false).toFun p
        exact ((actualGenericReducedReferenceEndCutoffData G E R hR false).bounds p).1
      · change 0 ≤ (actualGenericReducedReferenceEndCutoffData G E R hR true).toFun p
        exact ((actualGenericReducedReferenceEndCutoffData G E R hR true).bounds p).1
    sum_eq_one' := by
      intro p hp
      rw [finsum_eq_sum_of_fintype]
      exact actualGenericReducedReferenceWeight_sum G E R hR p
    sum_le_one' := by
      intro p
      simpa only [finsum_eq_sum_of_fintype] using
        (actualGenericReducedReferenceWeight_sum G E R hR p).le
  }

def actualGenericReducedReferenceDomains : Fin 3 → Set (Surface d) :=
  ![univ, actualGenericReducedEndFrameDomain G E R false,
    actualGenericReducedEndFrameDomain G E R true]

theorem actualGenericReducedReferenceDomains_isOpen (i : Fin 3) :
    IsOpen (actualGenericReducedReferenceDomains G E R i) := by
  fin_cases i
  · exact isOpen_univ
  · exact actualGenericReducedEndFrameDomain_isOpen G E R false
  · exact actualGenericReducedEndFrameDomain_isOpen G E R true

theorem actualGenericReducedReferencePartition_subordinate :
    letI := G.surfaceCharts
    (actualGenericReducedReferencePartition G E R hR).IsSubordinate
      (actualGenericReducedReferenceDomains G E R) := by
  letI := G.surfaceCharts
  intro i
  fin_cases i
  · exact subset_univ _
  · exact fun p hp => ((actualGenericReducedReferenceEndCutoffData G E R hR false).support hp).1
  · exact fun p hp => ((actualGenericReducedReferenceEndCutoffData G E R hR true).support hp).1

def actualGenericReducedReferenceOperators (i : Fin 3)
    (s : (p : Surface d) → L p) (p : Surface d) :
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] L p := by
  letI := G.surfaceCharts
  exact ![actualGenericReducedHermitianSeed G E R s p,
    actualGenericReducedLocalConnection G E R (actualGenericReducedInnerChartIndex G E) s p,
    actualGenericReducedLocalConnection G E R (actualGenericReducedOuterChartIndex G E) s p] i

theorem actualGenericReducedReferenceOperators_laws (i : Fin 3) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := (H).fiberBundle
    letI := (H).realBundle
    IsCovariantDerivativeOn ℂ (actualGenericReducedReferenceOperators G E R i)
      (actualGenericReducedReferenceDomains G E R i) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  fin_cases i
  · exact (actualGenericReducedHermitianSeed G E R).isCovariantDerivativeOnUniv
  · exact actualGenericReducedLocalConnection_laws G E R (actualGenericReducedInnerChartIndex G E)
  · exact actualGenericReducedLocalConnection_laws G E R (actualGenericReducedOuterChartIndex G E)

theorem actualGenericReducedReferenceOperators_smooth (i : Fin 3) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := (H).fiberBundle
    letI := (H).realBundle
    ContMDiffCovariantDerivativeOn ℂ ∞ (actualGenericReducedReferenceOperators G E R i)
      (actualGenericReducedReferenceDomains G E R i) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  fin_cases i
  · exact (actualGenericReducedHermitianSeed_smooth G E R).contMDiff
  · exact actualGenericReducedLocalConnection_smooth G E R (actualGenericReducedInnerChartIndex G E)
  · exact actualGenericReducedLocalConnection_smooth G E R (actualGenericReducedOuterChartIndex G E)

def actualGenericReducedGlobalConnection : ReducedConnection E H := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  exact connection (actualGenericReducedReferencePartition G E R hR)
    (actualGenericReducedReferenceDomains G E R)
    (actualGenericReducedReferencePartition_subordinate G E R hR)
    (actualGenericReducedReferenceOperators G E R) (actualGenericReducedReferenceOperators_laws G E R)

theorem actualGenericReducedGlobalConnection_smooth :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := (H).fiberBundle
    letI := (H).realBundle
    CovariantDerivative.ContMDiffCovariantDerivative (actualGenericReducedGlobalConnection G E R hR) ∞ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  exact connection_smooth (actualGenericReducedReferencePartition G E R hR)
    (actualGenericReducedReferenceDomains G E R)
    (actualGenericReducedReferencePartition_subordinate G E R hR)
    (actualGenericReducedReferenceOperators G E R) (actualGenericReducedReferenceOperators_laws G E R)
    (actualGenericReducedReferenceDomains_isOpen G E R) (actualGenericReducedReferenceOperators_smooth G E R)

theorem actualGenericReducedGlobalConnection_apply
    (s : (p : Surface d) → L p) (p : Surface d) :
    letI := G.surfaceCharts
    actualGenericReducedGlobalConnection G E R hR s p =
      (1 - χ false p - χ true p) • actualGenericReducedHermitianSeed G E R s p +
      χ false p • actualGenericReducedLocalConnection G E R (actualGenericReducedInnerChartIndex G E) s p +
      χ true p • actualGenericReducedLocalConnection G E R (actualGenericReducedOuterChartIndex G E) s p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  rw [actualGenericReducedGlobalConnection, connection_apply_finsum, finsum_eq_sum_of_fintype]
  simp only [actualGenericReducedReferencePartition, actualGenericReducedReferenceWeight,
    actualGenericReducedReferenceOperators, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  exact (add_assoc _ _ _).symm

theorem actualGenericReducedGlobalConnection_apply_finsupport
    (s : (p : Surface d) → L p) (p : Surface d) :
    letI := G.surfaceCharts
    ∀ v : TangentSpace (𝓡 2) p,
    actualGenericReducedGlobalConnection G E R hR s p v =
      ∑ i ∈ (actualGenericReducedReferencePartition G E R hR).finsupport p,
        actualGenericReducedReferencePartition G E R hR i p •
          actualGenericReducedReferenceOperators G E R i s p v := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  letI := (H).smoothBundle
  intro v
  change (∑ i ∈ (actualGenericReducedReferencePartition G E R hR).finsupport p,
    actualGenericReducedReferencePartition G E R hR i p •
      actualGenericReducedReferenceOperators G E R i s p) v = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

theorem actualGenericReducedReference_mem_domain {i : Fin 3} {p : Surface d} :
    letI := G.surfaceCharts
    i ∈ (actualGenericReducedReferencePartition G E R hR).finsupport p →
      p ∈ actualGenericReducedReferenceDomains G E R i := by
  letI := G.surfaceCharts
  intro hi
  exact actualGenericReducedReferencePartition_subordinate G E R hR i
    (subset_closure (((actualGenericReducedReferencePartition G E R hR).mem_finsupport p).mp hi))

theorem actualGenericReducedGlobalConnection_eq_outer (p : Surface d)
    (hp : χ true p = 1) (s : (q : Surface d) → L q) :
    actualGenericReducedGlobalConnection G E R hR s p =
      actualGenericReducedLocalConnection G E R (actualGenericReducedOuterChartIndex G E) s p := by
  have hi : χ false p = 0 := by
    have h := actualGenericReducedReferenceEndCutoff_sum_le_one G E R hR p
    have hn : 0 ≤ χ false p :=
      ((actualGenericReducedReferenceEndCutoffData G E R hR false).bounds p).1
    rw [hp] at h
    linarith
  rw [actualGenericReducedGlobalConnection_apply, hp, hi]
  simp

theorem actualGenericReducedGlobalConnection_eq_inner (p : Surface d)
    (hp : χ false p = 1) (s : (q : Surface d) → L q) :
    actualGenericReducedGlobalConnection G E R hR s p =
      actualGenericReducedLocalConnection G E R (actualGenericReducedInnerChartIndex G E) s p := by
  have ho : χ true p = 0 := by
    have h := actualGenericReducedReferenceEndCutoff_sum_le_one G E R hR p
    have hn : 0 ≤ χ true p :=
      ((actualGenericReducedReferenceEndCutoffData G E R hR true).bounds p).1
    rw [hp] at h
    linarith
  rw [actualGenericReducedGlobalConnection_apply, hp, ho]
  simp

/-- The width comes from the actual compact source-boundary argument. The
parallel sections are exactly those of the SAME original ReducedBoundaryFraming. -/
theorem actualGenericReducedGlobalConnection_compact_parallel :
    letI := (H).fiberBundle
    ∃ r : ℝ, 0 < r ∧
      (∀ p : Circle × CollarTime (globalCollarWidth d), p.2.val < r →
        surfaceCore d (restrictedOuterSourceCollar d p) ∈ (F).outer.baseSet ∧
        actualGenericReducedGlobalConnection G E R hR (fun q => (F).outer.symmL ℂ q 1)
          (surfaceCore d (restrictedOuterSourceCollar d p)) = 0) ∧
      (∀ p : Circle × CollarTime (globalCollarWidth d), p.2.val < r →
        surfaceCore d (restrictedInnerSourceCollar d p) ∈ (F).inner.baseSet ∧
        actualGenericReducedGlobalConnection G E R hR (fun q => (F).inner.symmL ℂ q 1)
          (surfaceCore d (restrictedInnerSourceCollar d p)) = 0) := by
  letI := (H).fiberBundle
  refine ⟨actualGenericReducedReferenceCommonWidth G E R hR,
    actualGenericReducedReferenceCommonWidth_pos G E R hR, ?_, ?_⟩
  · intro p hp
    have h := actualGenericReducedReferenceEndCutoff_compact G E R hR true p hp
    refine ⟨h.2, ?_⟩
    exact (actualGenericReducedGlobalConnection_eq_outer G E R hR _ h.1
      (fun q => (F).outer.symmL ℂ q 1)).trans
        (actualGenericReducedLocalConnection_parallel G E R (actualGenericReducedOuterChartIndex G E)
          1 _ h.2)
  · intro p hp
    have h := actualGenericReducedReferenceEndCutoff_compact G E R hR false p hp
    refine ⟨h.2, ?_⟩
    exact (actualGenericReducedGlobalConnection_eq_inner G E R hR _ h.1
      (fun q => (F).inner.symmL ℂ q 1)).trans
        (actualGenericReducedLocalConnection_parallel G E R (actualGenericReducedInnerChartIndex G E)
          1 _ h.2)

/-- A property of this constructed b, on every original time including zero. -/
theorem actualGenericReducedGlobalConnection_outerEnd_parallel (p : Circle × EndTime) :
    letI := (H).fiberBundle
    actualGenericReducedGlobalConnection G E R hR (fun q => (F).outer.symmL ℂ q 1)
      (outerSurfaceEnd d p) = 0 := by
  letI := (H).fiberBundle
  exact (actualGenericReducedGlobalConnection_eq_outer G E R hR _
    (actualGenericReducedReferenceEndCutoff_originalEnd G E R hR true p)
    (fun q => (F).outer.symmL ℂ q 1)).trans
      (actualGenericReducedLocalConnection_parallel G E R (actualGenericReducedOuterChartIndex G E)
        1 _ ((F).outer_end ⟨p, rfl⟩))

theorem actualGenericReducedGlobalConnection_innerEnd_parallel (p : Circle × EndTime) :
    letI := (H).fiberBundle
    actualGenericReducedGlobalConnection G E R hR (fun q => (F).inner.symmL ℂ q 1)
      (innerSurfaceEnd d p) = 0 := by
  letI := (H).fiberBundle
  exact (actualGenericReducedGlobalConnection_eq_inner G E R hR _
    (actualGenericReducedReferenceEndCutoff_originalEnd G E R hR false p)
    (fun q => (F).inner.symmL ℂ q 1)).trans
      (actualGenericReducedLocalConnection_parallel G E R (actualGenericReducedInnerChartIndex G E)
        1 _ ((F).inner_end ⟨p, rfl⟩))

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedGlobalConnection
end
end

/- BEGIN EXACT BODY 11: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedFramedReference -/
section

/-!
Literal original ReducedFramedReference for EVERY original R satisfying the
original end condition. Compatibility is derived for the actual three-operator
connection from the original Hermitian seed, the actual local unit connections,
and the actual cutoff partition. The SAME actual H/F/b and original positive
compact source collars are used throughout. No reference property, characteristic
integer, global triviality, or global parallel unit is supplied as an assumption.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedBoundaryFraming
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLocalConnection
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedHermitianSeed
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedGlobalConnection
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2Connection

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedFramedReference
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
local notation "L" => ReducedFiber E R
local notation "H" => actualGenericReducedLineGeometry G E R

theorem actualGenericReducedReferenceOperators_complexLeibniz (i : Fin 3)
    (f : Surface d → ℂ) (s : (p : Surface d) → L p)
    (hf : letI := G.surfaceCharts; ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hs : SmoothReducedSection E H s) (p : Surface d)
    (hp : p ∈ actualGenericReducedReferenceDomains G E R i) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    actualGenericReducedReferenceOperators G E R i (fun q => f q • s q) p v =
      f p • actualGenericReducedReferenceOperators G E R i s p v +
        (mvfderiv (𝓡 2) f p v) • s p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  fin_cases i
  · exact actualGenericReducedHermitianSeed_complexLeibniz G E R f s hf hs p v
  · exact actualGenericReducedLocalConnection_complexLeibniz G E R
      (actualGenericReducedInnerChartIndex G E) f s hf hs p hp v
  · exact actualGenericReducedLocalConnection_complexLeibniz G E R
      (actualGenericReducedOuterChartIndex G E) f s hf hs p hp v

theorem actualGenericReducedReferenceOperators_hermitian (i : Fin 3)
    (s t : (p : Surface d) → L p) (hs : SmoothReducedSection E H s)
    (ht : SmoothReducedSection E H t) (p : Surface d)
    (hp : p ∈ actualGenericReducedReferenceDomains G E R i) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    mvfderiv (𝓡 2) (fun q => inner ℂ (s q) (t q)) p v =
      inner ℂ (actualGenericReducedReferenceOperators G E R i s p v) (t p) +
        inner ℂ (s p) (actualGenericReducedReferenceOperators G E R i t p v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  fin_cases i
  · exact actualGenericReducedHermitianSeed_hermitian G E R s t hs ht p v
  · exact actualGenericReducedLocalConnection_hermitian G E R
      (actualGenericReducedInnerChartIndex G E) s t hs ht p hp v
  · exact actualGenericReducedLocalConnection_hermitian G E R
      (actualGenericReducedOuterChartIndex G E) s t hs ht p hp v

variable (hR : ReductionEndCondition E R)
local notation "ρ" => actualGenericReducedReferencePartition G E R hR
local notation "F" => actualGenericReducedBoundaryFraming G E R hR
local notation "b" => actualGenericReducedGlobalConnection G E R hR

theorem actualGenericReducedGlobalConnection_complexLeibniz
    (f : Surface d → ℂ) (s : (p : Surface d) → L p)
    (hf : letI := G.surfaceCharts; ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hs : SmoothReducedSection E H s) (p : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    b (fun q => f q • s q) p v = f p • b s p v + (mvfderiv (𝓡 2) f p v) • s p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  rw [actualGenericReducedGlobalConnection_apply_finsupport,
    actualGenericReducedGlobalConnection_apply_finsupport]
  calc
    _ = ∑ i ∈ (ρ).finsupport p, ρ i p •
        (f p • actualGenericReducedReferenceOperators G E R i s p v +
          (mvfderiv (𝓡 2) f p v) • s p) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [actualGenericReducedReferenceOperators_complexLeibniz G E R i f s hf hs p
        (actualGenericReducedReference_mem_domain G E R hR hi) v]
    _ = f p • (∑ i ∈ (ρ).finsupport p, ρ i p •
          actualGenericReducedReferenceOperators G E R i s p v) +
        (∑ i ∈ (ρ).finsupport p, ρ i p) • ((mvfderiv (𝓡 2) f p v) • s p) := by
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact smul_comm _ _ _
    _ = _ := by rw [(ρ).sum_finsupport p (mem_univ p), one_smul]

theorem actualGenericReducedGlobalConnection_hermitian
    (s t : (p : Surface d) → L p) (hs : SmoothReducedSection E H s)
    (ht : SmoothReducedSection E H t) (p : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
    mvfderiv (𝓡 2) (fun q => inner ℂ (s q) (t q)) p v =
      inner ℂ (b s p v) (t p) + inner ℂ (s p) (b t p v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  symm
  rw [← actualGenericReducedPhysicalHermitian_apply G E R p,
    ← actualGenericReducedPhysicalHermitian_apply G E R p,
    actualGenericReducedGlobalConnection_apply_finsupport,
    actualGenericReducedGlobalConnection_apply_finsupport,
    realBilinear_weighted_sum]
  calc
    _ = ∑ i ∈ (ρ).finsupport p, ρ i p •
        (mvfderiv (𝓡 2) (fun q => inner ℂ (s q) (t q)) p v) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [actualGenericReducedPhysicalHermitian_apply, actualGenericReducedPhysicalHermitian_apply,
        ← actualGenericReducedReferenceOperators_hermitian G E R i s t hs ht p
          (actualGenericReducedReference_mem_domain G E R hR hi) v]
    _ = _ := by rw [← Finset.sum_smul, (ρ).sum_finsupport p (mem_univ p), one_smul]

theorem actualGenericReducedGlobalConnection_compatible : ReducedCompatible E H b := by
  refine ⟨actualGenericReducedGlobalConnection_smooth G E R hR, ?_, ?_⟩
  · intro f s hf hs p v
    exact actualGenericReducedGlobalConnection_complexLeibniz G E R hR f s hf hs p v
  · intro s t hs ht p v
    exact actualGenericReducedGlobalConnection_hermitian G E R hR s t hs ht p v

/-- Literal original relative reference, with all actual data constructed. -/
theorem actualGenericReducedGlobalConnection_framed : ReducedFramedReference E H F b := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := (H).fiberBundle
  letI := (H).realBundle
  exact ⟨actualGenericReducedGlobalConnection_compatible G E R hR,
    actualGenericReducedGlobalConnection_compact_parallel G E R hR⟩

include hR in
theorem exists_actualGenericReducedFramedReference :
    ∃ (H' : ReducedLineGeometry E R) (F' : ReducedBoundaryFraming E H')
      (b' : ReducedConnection E H'), ReducedFramedReference E H' F' b' :=
  ⟨H, F, b, actualGenericReducedGlobalConnection_framed G E R hR⟩

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedFramedReference
end
end
