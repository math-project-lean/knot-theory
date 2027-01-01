import BoundaryDensityNormalizedLocal
import BoundaryDensityLocalBranches
import KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalProjection

/-! Full original boundary-chart density, including the true finite cover
multiplicity and the measure-zero native axis and physical knot. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff BigOperators
namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas BoundaryActualChartSelection
local notation "E3" => BoundaryI01Atlas.E3
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

theorem originalBoundaryNormalizedCoverMeasure_map
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (s : Circle) (z₀ : Circle) :
    Measure.map (fullProjection (ASDGeometry.endKnot (K := K) side) n s)
      (originalBoundaryNormalizedCoverMeasure S hS side s) =
      (physicalBoundaryMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)).restrict
        (fullProjection (ASDGeometry.endKnot (K := K) side) n s '' nativeDomain S hS side s) := by
  classical
  let K' := ASDGeometry.endKnot (K := K) side
  let f := fullProjection K' n s
  let V := nativeDomain S hS side s
  let W := f '' V
  let eta := volume.withDensity (fun x => ENNReal.ofReal (fullDensity K' s x))
  let mu := originalBoundaryNormalizedCoverMeasure S hS side s
  let nu := Measure.map f mu
  let P := physicalBoundaryMeasure K' (n : ℝ)
  let C : Set S3 := complementOpen K'
  let Axis : Set E3 := {x | (splitModel x).2 = 0}
  have hV : MeasurableSet V := (nativeDomain_open S hS side s).measurableSet
  have hW : MeasurableSet W := (actualFullProjection_open_footprint S hS side s).measurableSet
  have hC : MeasurableSet C := (complementOpen K').isOpen.measurableSet
  have hAxis : MeasurableSet Axis :=
    (isClosed_singleton.preimage (continuous_snd.comp splitModel.continuous)).measurableSet
  have hf : ContinuousOn f V := (fullProjection_continuous K' n s).mono
    (nativeDomain_subset S hS side s)
  have hfm : AEMeasurable f mu :=
    (hf.aemeasurable hV).smul_measure ((n : ℝ≥0∞)⁻¹)
  have hetaAxis : eta Axis = 0 := normalAxis_withDensity_zero _
  have hmuAxis : mu Axis = 0 := by
    change (((n : ℝ≥0∞)⁻¹) • eta.restrict V) Axis = 0
    rw [Measure.smul_apply,Measure.restrict_apply hAxis,
      measure_mono_null inter_subset_left hetaAxis,smul_zero]
  have hmuV : ∀ᵐ x ∂mu, x ∈ V :=
    Measure.ae_smul_measure (ae_restrict_mem hV) ((n : ℝ≥0∞)⁻¹)
  have hmuAway : ∀ᵐ x ∂mu, (splitModel x).2 ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using hmuAxis
  have hnuWC : ∀ᵐ y ∂nu, y ∈ W ∩ C := by
    apply (ae_map_iff hfm (hW.inter hC)).mpr
    filter_upwards [hmuV,hmuAway] with x hx ha
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    exact BoundaryMetricCovariance.offAxis_physical K' n (.inl s)
      (nativeDomain_subset S hS side s hx) ha
  have hPC : ∀ᵐ y ∂P, y ∈ C := by
    apply ae_iff.mpr
    exact physicalBoundaryMeasure_knot K' (n : ℝ)
  have hPWC : ∀ᵐ y ∂P.restrict W, y ∈ W ∩ C := by
    filter_upwards [ae_restrict_mem hW,ae_restrict_of_ae hPC] with y hy hc
    exact ⟨hy,hc⟩
  let I := Σ p : Complement K', {l : OpenPartialHomeomorph E3 S3 //
    EqOn l f l.source ∧ l.source ⊆ V ∧
      (∀ x ∈ l.source, (splitModel x).2 ≠ 0) ∧
      l.target ⊆ (regularProjectionPartial K' p).target}
  let O := fun i : I => i.2.val.target
  have hCover : W ∩ C ⊆ ⋃ i, O i := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hy.1
    let p : Complement K' := ⟨y,hy.2⟩
    have hx0 : (splitModel x).2 ≠ 0 :=
      (BoundaryPhysicalProjection.full_preimage_regular S hS side s x hx p hxy).2
    obtain ⟨z,hz,hzP⟩ := regular_covered K' p
    have hz' : z ∈ (regularProjectionPartial K' p).source := by
      rwa [regularProjectionPartial_source]
    have hp : f x ∈ (regularProjectionPartial K' p).target := by
      have hm := (regularProjectionPartial K' p).map_source hz'
      change regularProjection K' p z ∈ _ at hm
      rw [hzP] at hm
      rwa [hxy]
    obtain ⟨l,hlx,he,hsub,ha,ht⟩ := fullProjection_exists_localBranch S hS side s p x hx hx0 hp
    have hyT : y ∈ l.target := by
      have hm := l.map_source hlx
      rw [he hlx] at hm
      change f x ∈ l.target at hm
      rw [hxy] at hm
      exact hm
    exact Set.mem_iUnion.mpr ⟨⟨p,⟨l,he,hsub,ha,ht⟩⟩,hyT⟩
  have hnuO : ∀ᵐ y ∂nu, y ∈ ⋃ i, O i := hnuWC.mono fun _ hy => hCover hy
  have hPO : ∀ᵐ y ∂P.restrict W, y ∈ ⋃ i, O i := hPWC.mono fun _ hy => hCover hy
  apply measure_eq_of_ae_open_cover nu (P.restrict W) O (fun i => i.2.val.open_target) hnuO hPO
  intro i
  have htW : O i ⊆ W := by
    intro y hy
    let l := i.2.val
    have hx := l.map_target hy
    refine ⟨l.symm y,i.2.property.2.1 hx,?_⟩
    exact (i.2.property.1 hx).symm.trans (l.right_inv hy)
  rw [Measure.restrict_restrict_of_subset htW]
  exact normalizedBoundary_restrict_actual_branch S hS side s z₀ i.1 i.2.val
    i.2.property.1 i.2.property.2.1 i.2.property.2.2.1 i.2.property.2.2.2

#print axioms originalBoundaryNormalizedCoverMeasure_map
end P038.BoundaryDensity
