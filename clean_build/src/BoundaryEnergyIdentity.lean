import BoundaryEnergyMeasure
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalBoundaryNegativeDual

/-! The exact original boundary Hm core insertion has its original physical
norm, expressed in one actual full native chart with its single order^-1
normalization. No norm or measure is supplied as a new assumption. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function MeasureTheory Filter Manifold
open scoped Topology ENNReal Manifold ContDiff BigOperators
namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryI01Atlas BoundaryActualChartSelection BoundaryActualJetFamilies BoundaryActualJetEnergy
open BoundaryActualJetCoefficients BoundaryActualJetBounds BoundaryActualSobolev
open P033OriginalBoundaryNegativeDual
local notation "E3" => BoundaryI01Atlas.E3
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "Y" => ASDGeometry.endKnot (K := K) side

elab "originalBoundaryEnergyHelper% " n:ident : term => do
  let original := `KnotHolonomy.ContractRevision20261125.P003.P033OriginalBoundaryNegativeDual
  let target := ((Lean.Name.num (`_private ++ original) 0) ++ original) ++ n.getId
  Lean.Meta.mkConstWithFreshMVarLevels target
private abbrev originalOutsideEnergy := originalBoundaryEnergyHelper% stageOutside_pairEnergy_zero

def physicalFiniteEnergy (circle0 : Circle) (u : BoundaryActualCore.Core S hS side) (m : ℕ)
    (q : Complement Y) : ℝ :=
  ∑ k : Fin (m+1), (scalarEnergy S hS side circle0 u k.val q + covectorEnergy S hS side circle0 u k.val q)

def physicalFiniteEnergyExtension (circle0 : Circle) (u : BoundaryActualCore.Core S hS side) (m : ℕ) : S3 → ℝ :=
  Function.extend (Subtype.val : Complement Y → S3) (physicalFiniteEnergy S hS side circle0 u m) 0

theorem physicalFiniteEnergy_continuous (circle0 : Circle) (u : BoundaryActualCore.Core S hS side) (m : ℕ) :
    Continuous (physicalFiniteEnergy S hS side circle0 u m) := by
  apply continuous_finsetSum
  intro k _hk
  apply Continuous.add
  · exact ((scalarCoefficients_continuous S hS side circle0 u k.val).norm.pow 2).congr
      (fun q => scalarCoefficients_norm_sq S hS side circle0 u k.val q)
  · exact ((covectorCoefficients_continuous S hS side circle0 u k.val).norm.pow 2).congr
      (fun q => covectorCoefficients_norm_sq S hS side circle0 u k.val q)

theorem physicalFiniteEnergyExtension_measurable (circle0 : Circle)
    (u : BoundaryActualCore.Core S hS side) (m : ℕ) :
    Measurable (physicalFiniteEnergyExtension S hS side circle0 u m) :=
  (MeasurableEmbedding.subtype_coe (complementOpen Y).isOpen.measurableSet).measurable_extend
    (physicalFiniteEnergy_continuous S hS side circle0 u m).measurable measurable_const

theorem physicalFiniteEnergyExtension_coe (circle0 : Circle)
    (u : BoundaryActualCore.Core S hS side) (m : ℕ) (q : Complement Y) :
    physicalFiniteEnergyExtension S hS side circle0 u m q.val = physicalFiniteEnergy S hS side circle0 u m q :=
  Subtype.val_injective.extend_apply _ _ q

theorem physicalFiniteEnergy_readback (circle0 : Circle) (u : BoundaryActualCore.Core S hS side)
    (m : ℕ) (i : (A).Chart) (x : E3) (hx : x ∈ (A).domain i)
    (q : Complement Y) (hp : (A).projection i x = q.val) :
    physicalFiniteEnergy S hS side circle0 u m q = pairJetEnergy S hS side u m i x := by
  unfold physicalFiniteEnergy pairJetEnergy
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [scalarEnergy_readback S hS side circle0 u k.val i x hx q hp,
    covectorEnergy_readback S hS side circle0 u k.val i x hx q hp]

theorem physicalFiniteEnergyExtension_chart_ae (circle0 : Circle)
    (u : BoundaryActualCore.Core S hS side) (m : ℕ) (i : (A).Chart) :
    (fun x => physicalFiniteEnergyExtension S hS side circle0 u m ((A).projection i x)) =ᵐ[
      originalBoundaryChartMeasure S hS side i] pairJetEnergy S hS side u m i := by
  have hd : ∀ᵐ x ∂originalBoundaryChartMeasure S hS side i, x ∈ (A).domain i :=
    ae_restrict_mem ((A).domain_open i).measurableSet
  filter_upwards [hd,originalBoundaryChart_ae_complement S hS side i circle0] with x hx hc
  let q : Complement Y := ⟨(A).projection i x,hc⟩
  exact (physicalFiniteEnergyExtension_coe S hS side circle0 u m q).trans
    (physicalFiniteEnergy_readback S hS side circle0 u m i x hx q rfl)

theorem physicalFiniteEnergy_stage_support (i : (A).Chart) (Q : Set E3)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (circle0 : Circle) (m : ℕ)
    (s : boundaryCompactStage S hS side i Q) (q : Complement Y)
    (hq : q.val ∉ (A).projection i '' Q) :
    physicalFiniteEnergy S hS side circle0 s.val m q = 0 := by
  obtain ⟨j,x,hx,hproj⟩ := (A).covers q.val
  have hx' : (A).projection j x ∉ (A).projection i '' Q := hproj ▸ hq
  unfold physicalFiniteEnergy
  apply Finset.sum_eq_zero
  intro k _hk
  have hz := originalOutsideEnergy S hS side i Q hQ hQU s j x hx hx' k.val
  rw [← scalarEnergy_readback S hS side circle0 s.val k.val j x hx q hproj,
    ← covectorEnergy_readback S hS side circle0 s.val k.val j x hx q hproj,hz.1,hz.2,add_zero]

theorem physicalFiniteEnergyExtension_stage_support (i : (A).Chart) (Q : Set E3)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (circle0 : Circle) (m : ℕ)
    (s : boundaryCompactStage S hS side i Q) (p : S3)
    (hp : p ∉ (A).projection i '' Q) :
    physicalFiniteEnergyExtension S hS side circle0 s.val m p = 0 := by
  classical
  by_cases hq : ∃ q : Complement Y, q.val = p
  · obtain ⟨q,rfl⟩ := hq
    rw [physicalFiniteEnergyExtension_coe]
    exact physicalFiniteEnergy_stage_support S hS side i Q hQ hQU circle0 m s q hp
  · exact Function.extend_apply' _ _ _ hq

/-- Literal same-S/hS/circle0 original Hm norm on the actual compact stage.
The finite chart order appears exactly once in originalBoundaryDensity. -/
theorem originalBoundaryHm_norm_sq_integral (i : (A).Chart) (Q : Set E3)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (circle0 : Circle) (m : ℕ)
    (s : boundaryCompactStage S hS side i Q) :
    ‖hmInsertion S hS side circle0 m s.val‖ ^ 2 =
      ∫ x in (A).domain i, originalBoundaryDensity S hS side i x * pairJetEnergy S hS side s.val m i x := by
  let E := physicalFiniteEnergy S hS side circle0 s.val m
  let F := physicalFiniteEnergyExtension S hS side circle0 s.val m
  let W := (A).projection i '' (A).domain i
  have hF := physicalFiniteEnergyExtension_measurable S hS side circle0 s.val m
  have hmap : (∫ p, F p ∂physicalBoundaryMeasure Y (n : ℝ)) =
      ∫ q, E q ∂patchedConeMeasure Y (n : ℝ) := by
    change (∫ p : S3, F p ∂Measure.map (Subtype.val : Complement Y → S3) (patchedConeMeasure Y (n:ℝ))) = _
    trans (∫ q : Complement Y, F q.val ∂patchedConeMeasure Y (n:ℝ))
    · exact (MeasurableEmbedding.subtype_coe (complementOpen Y).isOpen.measurableSet).integral_map F
    apply integral_congr_ae
    exact Eventually.of_forall (physicalFiniteEnergyExtension_coe S hS side circle0 s.val m)
  have hsupp : ∀ p, p ∉ W → F p = 0 := by
    intro p hp
    apply physicalFiniteEnergyExtension_stage_support S hS side i Q hQ hQU circle0 m s p
    exact fun h => hp (Set.image_mono hQU h)
  calc
    _ = ∫ q, E q ∂patchedConeMeasure Y (n : ℝ) := hmInsertion_norm_sq_integral S hS side circle0 s.val m
    _ = ∫ p, F p ∂physicalBoundaryMeasure Y (n : ℝ) := hmap.symm
    _ = ∫ p in W, F p ∂physicalBoundaryMeasure Y (n : ℝ) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    _ = ∫ x, F ((A).projection i x) ∂originalBoundaryChartMeasure S hS side i := by
      rw [← originalBoundaryChartMeasure_map S hS side i circle0]
      exact integral_map (originalBoundaryProjection_aemeasurable S hS side i) hF.aestronglyMeasurable
    _ = ∫ x, pairJetEnergy S hS side s.val m i x ∂originalBoundaryChartMeasure S hS side i :=
      integral_congr_ae (physicalFiniteEnergyExtension_chart_ae S hS side circle0 s.val m i)
    _ = _ := originalBoundaryChartIntegral S hS side i _

#print axioms originalBoundaryHm_norm_sq_integral
end P038.BoundaryDensity
