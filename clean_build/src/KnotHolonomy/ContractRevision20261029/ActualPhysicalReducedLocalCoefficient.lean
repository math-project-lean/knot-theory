import KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature
import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage04Bundle

/-!
The physical reduced-line coefficient is formed from the SAME ambient native
connection and the original projection, using positively normalized projected
ambient frame columns. Its derivative is proved to stay in the original line,
and its coefficient is proved purely imaginary from the original SU(2) law.
The actual surface unit is the restriction of this constructed ambient unit.
No regularized weak-solution connection or transgression identity is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity
open KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

/-- Localization uses an actual globally smooth germ; the original parallel
law is still the only connection-reduction assumption. -/
theorem localParallel_fixed
    (B : AmbientConnection E) (hP : ParallelReduction E R B)
    (U : Set (Ambient d)) (hU : IsOpen U)
    (s : (x : Ambient d) → E.AmbientFiber x)
    (hs : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model E.AmbientFiber)) U)
    (x : R.neighborhood) (hx : x.val ∈ U)
    (hfix : ∀ᶠ y in 𝓝 x.val, projectedSection E R s y = s y) :
    B s x.val = (R.projection x).restrictScalars ℝ ∘L B s x.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨σ, hσ, hg⟩ := actualSmoothSection_globalGerm E.bundle U hU x.val hx s hs
  have hσD := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hσ.contMDiffAt.mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem hg
  have hgP : ∀ᶠ y in 𝓝 x.val, projectedSection E R σ y = s y := by
    filter_upwards [hg, hfix] with y hy hf
    rw [← hf]
    unfold projectedSection
    split_ifs <;> simp only [hy]
  have hPD := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (((projectedSection_smoothOn G E R σ hσ).contMDiffAt
      (R.neighborhood.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem hgP
  ext v
  have h := hP σ hσ x v
  rw [hPD, hσD] at h
  exact h

/-- Pure-imaginary native coefficient follows from the actual local unit
norm and the original global Hermitian law, localized by a genuine germ. -/
theorem localUnitCoefficient_re_zero
    (B : AmbientConnection E) (hB : AmbientSU2Condition E B)
    (U : Set (Ambient d)) (hU : IsOpen U)
    (s : (x : Ambient d) → E.AmbientFiber x)
    (hs : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model E.AmbientFiber)) U)
    (x : Ambient d) (hx : x ∈ U)
    (hnorm : ∀ᶠ y in 𝓝 x, ‖s y‖ = 1)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    (inner ℂ (s x) (B s x v)).re = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨σ, hσ, hg⟩ := actualSmoothSection_globalGerm E.bundle U hU x hx s hs
  have hσD := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hσ.contMDiffAt.mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem hg
  have hi : (fun y => inner ℂ (σ y) (σ y)) =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) := by
    filter_upwards [hg, hnorm] with y hy hn
    rw [hy, inner_self_eq_norm_sq_to_K, hn]
    norm_num
  have hz : mvfderiv (𝓡 4) (fun y => inner ℂ (σ y) (σ y)) x = 0 := by
    simp only [mvfderiv]
    rw [hi.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ)), mfderiv_const]
    simp only [ContinuousLinearMap.comp_zero]
  have h := hB.2.1 σ σ hσ hσ x v
  rw [hz, ContinuousLinearMap.zero_apply, hσD, hg.self_of_nhds] at h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.zero_re] at hr
  have hsym : (inner ℂ (B s x v) (s x)).re = (inner ℂ (s x) (B s x v)).re :=
    inner_re_symm (𝕜 := ℂ) (B s x v) (s x)
  linarith

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Literal projected ambient column, with the original prescribed zero
extension differentiated only on the interior nonzero domain. -/
def projectedAmbientColumn (j : Fin 2) (x : Ambient d) : E.AmbientFiber x :=
  projectedSection E R (fun y => e.symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j)) x

def ambientReducedFrameDomain (j : Fin 2) : Set (Ambient d) :=
  {x | x ∈ R.neighborhood ∧ x ∈ e.baseSet ∧ projectedAmbientColumn G E R e j x ≠ 0}

def ambientReducedUnit (j : Fin 2) (x : Ambient d) : E.AmbientFiber x :=
  ‖projectedAmbientColumn G E R e j x‖⁻¹ • projectedAmbientColumn G E R e j x

theorem projectedAmbientColumn_at (j : Fin 2) (x : R.neighborhood) :
    projectedAmbientColumn G E R e j x.val =
      R.projection x (e.symmL ℂ x.val (EuclideanSpace.basisFun (Fin 2) ℂ j)) := by
  exact dif_pos x.property

theorem projectedAmbientColumn_surface (j : Fin 2) (p : Surface d) :
    projectedAmbientColumn G E R e j (surfaceMap d p) =
      actualGenericReducedProjectedVector G E R e j p :=
  projectedAmbientColumn_at G E R e j
    ⟨surfaceMap d p, R.contains_surface (mem_range_self p)⟩

theorem projectedAmbientColumn_smoothOn (j : Fin 2) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (TotalSpace.mk' SU2Model x (projectedAmbientColumn G E R e j x) :
        TotalSpace SU2Model E.AmbientFiber)) (R.neighborhood ∩ e.baseSet) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro x hx
  obtain ⟨σ, hσ, hg⟩ := actualFrameSection_globalGerm E.bundle e x hx.2
    (EuclideanSpace.basisFun (Fin 2) ℂ j)
  have hp := (projectedSection_smoothOn G E R σ hσ).contMDiffAt
    (R.neighborhood.isOpen.mem_nhds hx.1)
  apply (hp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hg] with y hy
  apply congrArg (fun a => (TotalSpace.mk' SU2Model y a : TotalSpace SU2Model E.AmbientFiber))
  unfold projectedAmbientColumn projectedSection
  split_ifs <;> simp only [hy]

theorem projectedAmbientColumn_normSq_smoothOn (j : Fin 2) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞
      (fun x => ‖projectedAmbientColumn G E R e j x‖ ^ 2) (R.neighborhood ∩ e.baseSet) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact E.bundle.normSquare_smooth.comp_contMDiffOn (projectedAmbientColumn_smoothOn G E R e j)

theorem ambientReducedFrameDomain_open (j : Fin 2) :
    IsOpen (ambientReducedFrameDomain G E R e j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hU := R.neighborhood.isOpen.inter e.open_baseSet
  have hq := (projectedAmbientColumn_normSq_smoothOn G E R e j).contMDiffAt
    (hU.mem_nhds ⟨hx.1, hx.2.1⟩)
  have hn := hq.continuousAt.eventually_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx.2.2))
  filter_upwards [hU.mem_nhds ⟨hx.1, hx.2.1⟩, hn] with y hy hny
  refine ⟨hy.1, hy.2, ?_⟩
  intro hz
  apply hny
  rw [hz, norm_zero, zero_pow (by omega)]

theorem projectedAmbientColumn_norm_smoothAt (j : Fin 2) (x : Ambient d)
    (hx : x ∈ ambientReducedFrameDomain G E R e j) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (fun y => ‖projectedAmbientColumn G E R e j y‖) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hq := (projectedAmbientColumn_normSq_smoothOn G E R e j).contMDiffAt
    ((R.neighborhood.isOpen.inter e.open_baseSet).mem_nhds ⟨hx.1, hx.2.1⟩)
  have hn : ‖projectedAmbientColumn G E R e j x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.2.2
  have h := (Real.contDiffAt_sqrt (pow_ne_zero 2 hn)).contMDiffAt.comp x hq
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y =>
    (Real.sqrt_sq (norm_nonneg (projectedAmbientColumn G E R e j y))).symm)

theorem ambientReducedUnit_smoothOn (j : Fin 2) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (TotalSpace.mk' SU2Model x (ambientReducedUnit G E R e j x) :
        TotalSpace SU2Model E.AmbientFiber)) (ambientReducedFrameDomain G E R e j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  have hn := projectedAmbientColumn_norm_smoothAt G E R e j x hx
  have hni := (contDiffAt_inv ℝ (norm_ne_zero_iff.mpr hx.2.2)).contMDiffAt.comp x hn
  have hp := (projectedAmbientColumn_smoothOn G E R e j).contMDiffAt
    ((R.neighborhood.isOpen.inter e.open_baseSet).mem_nhds ⟨hx.1, hx.2.1⟩)
  exact (hni.smul_section hp).contMDiffWithinAt

theorem ambientReducedUnit_norm (j : Fin 2) (x : Ambient d)
    (hx : x ∈ ambientReducedFrameDomain G E R e j) :
    ‖ambientReducedUnit G E R e j x‖ = 1 := by
  simp only [ambientReducedUnit, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.2.2)

theorem ambientReducedUnit_fixed (j : Fin 2) (x : R.neighborhood) :
    R.projection x (ambientReducedUnit G E R e j x.val) =
      ambientReducedUnit G E R e j x.val := by
  letI := G.ambientCharts
  rw [ambientReducedUnit, projectedAmbientColumn_at]
  rw [ContinuousLinearMap.map_smul_of_tower]
  rw [R.idempotent]

theorem ambientReducedUnit_surface (j : Fin 2) (p : Surface d) :
    ambientReducedUnit G E R e j (surfaceMap d p) =
      actualGenericReducedLocalUnit G E R e j p := by
  letI := G.ambientCharts
  rw [ambientReducedUnit, projectedAmbientColumn_surface, actualGenericReducedLocalUnit,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact congrArg (fun z : ℂ => z • actualGenericReducedProjectedVector G E R e j p)
    (Complex.ofReal_inv ‖actualGenericReducedProjectedVector G E R e j p‖)

theorem ambientReducedFrameDomain_surface (j : Fin 2) (p : Surface d) :
    surfaceMap d p ∈ ambientReducedFrameDomain G E R e j ↔
      p ∈ actualGenericReducedFrameDomain G E R e j := by
  letI := G.ambientCharts
  change (surfaceMap d p ∈ R.neighborhood ∧ surfaceMap d p ∈ e.baseSet ∧
    projectedAmbientColumn G E R e j (surfaceMap d p) ≠ 0) ↔ _
  rw [projectedAmbientColumn_surface]
  exact and_iff_right (R.contains_surface (mem_range_self p))

variable (B : AmbientConnection E)

/-- The actual physical local coefficient. Its construction does not use
the canonical reduced seed connection or any target curvature value. -/
def physicalLocalCoefficient (j : Fin 2) (x : Ambient d) :
    letI := G.ambientCharts; TangentSpace (𝓡 4) x →L[ℝ] ℂ :=
  ((innerSL ℂ (ambientReducedUnit G E R e j x)).restrictScalars ℝ).comp
    (B (ambientReducedUnit G E R e j) x)

theorem physicalLocalCoefficient_re_zero
    (hSU2 : AmbientSU2Condition E B) (j : Fin 2) (x : Ambient d)
    (hx : x ∈ ambientReducedFrameDomain G E R e j)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    (physicalLocalCoefficient G E R e B j x v).re = 0 := by
  apply localUnitCoefficient_re_zero G E B hSU2 _ (ambientReducedFrameDomain_open G E R e j)
    _ (ambientReducedUnit_smoothOn G E R e j) x hx
  filter_upwards [(ambientReducedFrameDomain_open G E R e j).mem_nhds hx] with y hy
  exact ambientReducedUnit_norm G E R e j y hy

theorem physicalLocalDerivative_fixed
    (hP : ParallelReduction E R B) (j : Fin 2) (x : R.neighborhood)
    (hx : x.val ∈ ambientReducedFrameDomain G E R e j) :
    B (ambientReducedUnit G E R e j) x.val = (R.projection x).restrictScalars ℝ ∘L
      B (ambientReducedUnit G E R e j) x.val := by
  classical
  letI := G.ambientCharts
  apply localParallel_fixed G E R B hP _ (ambientReducedFrameDomain_open G E R e j)
    _ (ambientReducedUnit_smoothOn G E R e j) x hx
  filter_upwards [R.neighborhood.isOpen.mem_nhds x.property] with y hy
  change (if hq : y ∈ R.neighborhood then
    R.projection ⟨y,hq⟩ (ambientReducedUnit G E R e j y) else (0 : E.AmbientFiber y)) = _
  split_ifs with hq
  · exact ambientReducedUnit_fixed G E R e j ⟨y,hq⟩
  · exact (hq hy).elim

/-- At the literal original surface point, the ambient derivative of its
constructed unit has exactly the physical scalar coefficient in that unit.
This uses the full original rank-one projection formula, not a chosen line. -/
theorem physicalLocalDerivative_surface
    (hP : ParallelReduction E R B) (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) (surfaceMap d p)) :
    B (ambientReducedUnit G E R e j) (surfaceMap d p) v =
      physicalLocalCoefficient G E R e B j (surfaceMap d p) v •
        actualGenericReducedLocalUnit G E R e j p := by
  letI := G.ambientCharts
  let x : R.neighborhood := ⟨surfaceMap d p, R.contains_surface (mem_range_self p)⟩
  have hfix := congrArg (fun L => L v) (physicalLocalDerivative_fixed G E R e B hP j x
    ((ambientReducedFrameDomain_surface G E R e j p).mpr hp))
  have hformula := actualGenericSurfaceProjection_localFormula G E R e j p hp
    (B (ambientReducedUnit G E R e j) (surfaceMap d p) v)
  change B (ambientReducedUnit G E R e j) (surfaceMap d p) v =
    surfaceProjection E R p (B (ambientReducedUnit G E R e j) (surfaceMap d p) v) at hfix
  rw [hfix, hformula]
  change inner ℂ (actualGenericReducedLocalUnit G E R e j p)
      (B (ambientReducedUnit G E R e j) (surfaceMap d p) v) • _ =
    inner ℂ (ambientReducedUnit G E R e j (surfaceMap d p))
      (B (ambientReducedUnit G E R e j) (surfaceMap d p) v) • _
  rw [ambientReducedUnit_surface]

/-- Pullback of the SAME native coefficient by the genuine smooth surface
embedding. Both base point and tangent map are the original ones. -/
def physicalSurfaceCoefficient (j : Fin 2) (p : Surface d) :
    letI := G.surfaceCharts; TangentSpace (𝓡 2) p →L[ℝ] ℂ := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  exact (physicalLocalCoefficient G E R e B j (surfaceMap d p)).comp
    (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p)

theorem physicalSurfaceCoefficient_re_zero
    (hSU2 : AmbientSU2Condition E B) (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j)
    (v : letI := G.surfaceCharts; TangentSpace (𝓡 2) p) :
    (physicalSurfaceCoefficient G E R e B j p v).re = 0 := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  exact physicalLocalCoefficient_re_zero G E R e B hSU2 j (surfaceMap d p)
    ((ambientReducedFrameDomain_surface G E R e j p).mpr hp)
    (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v)

theorem physicalSurfaceDerivative_scalar
    (hP : ParallelReduction E R B) (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) :
    letI := G.ambientCharts; letI := G.surfaceCharts;
    ∀ v : TangentSpace (𝓡 2) p,
      B (ambientReducedUnit G E R e j) (surfaceMap d p)
        (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v) =
      physicalSurfaceCoefficient G E R e B j p v •
        actualGenericReducedLocalUnit G E R e j p := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  intro v
  exact physicalLocalDerivative_surface G E R e B hP j p hp
    (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v)

#print axioms physicalLocalCoefficient_re_zero
#print axioms physicalLocalDerivative_fixed
#print axioms ambientReducedUnit_surface
#print axioms physicalSurfaceCoefficient_re_zero
#print axioms physicalSurfaceDerivative_scalar
end KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
end
