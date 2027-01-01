import P015OriginalProductMeasure
import P053RawAtlasScalarDescent
import GeometryCompactJetSupport
import GeometryRawChartCore

/-! The exact chart-image law implies the measure pushforward needed by
the actual global/local native norm comparison. Draft until strict PASS. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxErrors 10
open Set Function MeasureTheory Filter
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

namespace P053.NativeChartMeasure
universe u v

/-- A genuine partial chart, with its exact image measure law, transports
the whole coordinate measure onto the original measure on the footprint. -/
theorem map_inverse_of_image
    {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {E : Type v} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (e : OpenPartialHomeomorph M E) (mu : Measure M) (nu : Measure E)
    (himage : ∀ Q : Set E, MeasurableSet Q → Q ⊆ e.target →
      mu (e.symm '' Q) = nu Q) :
    Measure.map e.symm (nu.restrict e.target) = mu.restrict e.source := by
  have he : AEMeasurable e.symm (nu.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  apply Measure.ext
  intro T hT
  let Q : Set E := e.symm ⁻¹' T ∩ e.target
  have hQimage : e '' (T ∩ e.source) = Q := by
    ext z
    constructor
    · rintro ⟨p,⟨hp,hps⟩,rfl⟩
      exact ⟨by simpa only [mem_preimage,e.left_inv hps] using hp,e.map_source hps⟩
    · rintro ⟨hz,hzt⟩
      exact ⟨e.symm z,⟨hz,e.symm.map_source hzt⟩,e.right_inv hzt⟩
  have hQ : MeasurableSet Q := by
    rw [← hQimage]
    exact Geometry.GG41ProductMeasure.measurableSet_partialChart_image e
      (T ∩ e.source) (hT.inter e.open_source.measurableSet) inter_subset_right
  have hback : e.symm '' Q = T ∩ e.source := by
    ext p
    constructor
    · rintro ⟨z,⟨hz,hzt⟩,rfl⟩
      exact ⟨hz,e.symm.map_source hzt⟩
    · rintro ⟨hp,hps⟩
      refine ⟨e p,⟨?_,e.map_source hps⟩,e.left_inv hps⟩
      simpa only [mem_preimage,e.left_inv hps] using hp
  rw [Measure.map_apply_of_aemeasurable he hT,
    Measure.restrict_apply' e.open_target.measurableSet,Measure.restrict_apply hT]
  exact (himage Q hQ inter_subset_right).symm.trans (congrArg mu hback)

/-- Bochner readback on the same footprint follows from the proved
pushforward, including the original measure and all multiplicity factors. -/
theorem integral_inverse_of_image
    {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {E : Type v} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (e : OpenPartialHomeomorph M E) (mu : Measure M) (nu : Measure E)
    (himage : ∀ Q : Set E, MeasurableSet Q → Q ⊆ e.target →
      mu (e.symm '' Q) = nu Q)
    (f : M → ℝ) (hf : Continuous f) :
    (∫ p in e.source, f p ∂mu) = ∫ z in e.target, f (e.symm z) ∂nu := by
  rw [← map_inverse_of_image e mu nu himage]
  exact integral_map (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
    hf.aestronglyMeasurable

section NativeIntegral
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] (A : NativeAtlasData M)
  (i : A.Chart) (mu : Measure M) (rho : A.Model → ℝ)
  (hrho : ContinuousOn rho (A.domain i))
  (hrho0 : ∀ z ∈ A.domain i, 0 ≤ rho z)

def coordinateMeasure : Measure A.Model :=
  (volume.restrict (A.domain i)).withDensity (fun z => ENNReal.ofReal (rho z))

include hrho hrho0 in
/-- Exact Bochner readback from the full original chart measure identity.
The density includes the chart multiplicity exactly as supplied in hmap. -/
theorem integral_of_pushforward
    (hmap : Measure.map (A.projection i) (coordinateMeasure A i rho) =
      mu.restrict (A.projection i '' A.domain i))
    (f : M → ℝ) (hf : Continuous f) :
    (∫ p in A.projection i '' A.domain i, f p ∂mu) =
      ∫ z in A.domain i, rho z * f (A.projection i z) := by
  have hm : AEMeasurable (A.projection i) (coordinateMeasure A i rho) :=
    ((A.projection_continuous i).aemeasurable (A.domain_open i).measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [← hmap,integral_map hm hf.aestronglyMeasurable]
  have hr : AEMeasurable (fun z => ENNReal.ofReal (rho z))
      (volume.restrict (A.domain i)) :=
    (hrho.aemeasurable (A.domain_open i).measurableSet).ennreal_ofReal
  have ht : ∀ᵐ z ∂volume.restrict (A.domain i), ENNReal.ofReal (rho z) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hd := setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hr ht
    (fun z => f (A.projection i z)) (A.domain_open i).measurableSet
  unfold coordinateMeasure
  rw [← restrict_withDensity (A.domain_open i).measurableSet,hd]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (A.domain_open i).measurableSet] with z hz
  change (ENNReal.ofReal (rho z)).toReal * f (A.projection i z) = _
  rw [ENNReal.toReal_ofReal (hrho0 z hz)]

end NativeIntegral

section NativeSupport
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
  {q : ℕ} (Rq : NativeOrderedTensorData A V B q)
  (L : P053.RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : NativeFiniteJets.ActualFirstCovariantArrowLaw B C)
  (m : ℕ) (mu : Measure M) [IsFiniteMeasureOnCompacts mu]
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

include hK hKU in
/-- The local stage's actual global scalar energy vanishes off the same
projected compact carrier. Covariant-jet support is the previously proved
native support theorem, applied in every original overlap chart. -/
theorem stage_global_energy_support (s : P038.RawChartCore.Stage Rq i K) :
    tsupport (P053.RawAtlasScalarDescent.globalJetPairingField
      L C g hC hΓ hCov m mu s.val s.val) ⊆ A.projection i '' K := by
  have hcompact : IsCompact (A.projection i '' K) :=
    hK.image_of_continuousOn ((A.projection_continuous i).mono hKU)
  apply closure_minimal _ hcompact.isClosed
  intro p hp
  by_contra hnot
  obtain ⟨j,z,hz,rfl⟩ := A.covers p
  apply hp
  rw [P053.RawAtlasScalarDescent.globalJetPairingField_read L C g hC hΓ hCov m mu s.val s.val j z hz]
  let U : Set A.Model := A.domain j ∩ (A.projection j) ⁻¹' (A.projection i '' K)ᶜ
  have hU : IsOpen U :=
    (A.projection_continuous j).isOpen_inter_preimage (A.domain_open j) hcompact.isClosed.isOpen_compl
  have hs : ∀ y ∉ Uᶜ, s.val.val j y = 0 := by
    intro y hy
    have hyU : y ∈ U := not_not.mp hy
    exact s.property.2 j y hyU.1 hyU.2
  exact P038.CompactJetSupport.covariant_energy_zero_outside C g j Uᶜ
    hU.isClosed_compl s.val hs m z (by exact not_not.mpr ⟨hz,hnot⟩)


include hK hKU in
/-- The same actual global stage energy is exactly its native chart
integral, with no extra partition or density supplied by the norm. -/
theorem stage_global_energy_integral
    (rho : A.Model → ℝ) (hrho : ContinuousOn rho (A.domain i))
    (hrho0 : ∀ z ∈ A.domain i, 0 ≤ rho z)
    (hmap : Measure.map (A.projection i) (coordinateMeasure A i rho) =
      mu.restrict (A.projection i '' A.domain i))
    (s : P038.RawChartCore.Stage Rq i K) :
    (∫ p, P053.RawAtlasScalarDescent.globalJetPairingField
      L C g hC hΓ hCov m mu s.val s.val p ∂mu) =
      ∫ z in A.domain i, rho z * NativeFiniteJets.nativeJetPairing C g s.val s.val m i z := by
  let F := P053.RawAtlasScalarDescent.globalJetPairingField L C g hC hΓ hCov m mu s.val s.val
  have hF := P053.RawAtlasScalarDescent.globalJetPairingField_spec L C g hC hΓ hCov m mu s.val s.val
  have hsupp := stage_global_energy_support Rq L C g hC hΓ hCov m mu i K hK hKU s
  have hzero : ∀ p, p ∉ A.projection i '' A.domain i → F p = 0 := by
    intro p hp
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact hp (Set.image_mono hKU (hsupp hs))
  calc
    _ = ∫ p in A.projection i '' A.domain i, F p ∂mu :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ z in A.domain i, rho z * F (A.projection i z) :=
      integral_of_pushforward A i mu rho hrho hrho0 hmap F hF.1
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (A.domain_open i).measurableSet] with z hz
      exact congrArg (fun y => rho z * y)
        (P053.RawAtlasScalarDescent.globalJetPairingField_read L C g hC hΓ hCov m mu s.val s.val i z hz)

include hK hKU in
/-- The existing local form already contains its single chart-order
factor. Its remaining density is exactly the unnormalized metric Gram. -/
theorem stage_global_eq_localJetPairing
    (rho : A.Model → ℝ) (hrho : ContinuousOn rho (A.domain i))
    (hrho0 : ∀ z ∈ A.domain i, 0 ≤ rho z)
    (hmap : Measure.map (A.projection i)
      (coordinateMeasure A i (fun z => (A.order i : ℝ)⁻¹ * rho z)) =
      mu.restrict (A.projection i '' A.domain i))
    (chi : A.Model → ℝ) (hchi : ∀ z ∈ K, chi z = 1)
    (s : P038.RawChartCore.Stage Rq i K) :
    (P053.RawAtlasScalarDescent.globalFiniteJetPreInner
      (R := Rq) L C g hC hΓ hCov m mu).inner s.val s.val =
      NativeFiniteJets.localJetPairing C g m i chi rho volume s.val s.val := by
  have hread := stage_global_energy_integral Rq L C g hC hΓ hCov m mu i K hK hKU
    (fun z => (A.order i : ℝ)⁻¹ * rho z) (continuousOn_const.mul hrho)
    (fun z hz => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hrho0 z hz)) hmap s
  have hzero : ∀ z, z ∉ A.domain i →
      rho z * NativeFiniteJets.nativeJetPairing C g s.val s.val m i z = 0 := by
    intro z hz
    rw [P038.CompactJetSupport.covariant_energy_zero_outside C g i K hK.isClosed
      s.val s.property.1 m z (fun hzK => hz (hKU hzK)),mul_zero]
  change (∫ p, P053.RawAtlasScalarDescent.globalJetPairingField
    L C g hC hΓ hCov m mu s.val s.val p ∂mu) = _
  rw [hread,NativeFiniteJets.localJetPairing,
    P038.CompactJetSupport.localized_integrand C g i K hK.isClosed s.val s.property.1 m chi rho hKU hchi]
  calc
    _ = (A.order i : ℝ)⁻¹ * ∫ z in A.domain i,
        rho z * NativeFiniteJets.nativeJetPairing C g s.val s.val m i z := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => mul_assoc _ _ _)
    _ = _ := congrArg ((A.order i : ℝ)⁻¹ * ·)
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero)


include hK hKU in
/-- Moving the already specified physical normalization into the local
density preserves the exact same form, including the single chart divisor. -/
theorem stage_global_eq_scaled_localJetPairing
    (scale : ℝ) (rho : A.Model → ℝ) (hrho : ContinuousOn rho (A.domain i))
    (hrho0 : ∀ z ∈ A.domain i, 0 ≤ rho z)
    (hmap : Measure.map (A.projection i)
      (coordinateMeasure A i (fun z => (A.order i : ℝ)⁻¹ * rho z)) =
      mu.restrict (A.projection i '' A.domain i))
    (chi : A.Model → ℝ) (hchi : ∀ z ∈ K, chi z = 1)
    (s : P038.RawChartCore.Stage Rq i K) :
    scale * (P053.RawAtlasScalarDescent.globalFiniteJetPreInner
      (R := Rq) L C g hC hΓ hCov m mu).inner s.val s.val =
      NativeFiniteJets.localJetPairing C g m i chi (fun z => scale*rho z) volume s.val s.val := by
  rw [stage_global_eq_localJetPairing Rq L C g hC hΓ hCov m mu i K hK hKU
    rho hrho hrho0 hmap chi hchi s]
  unfold NativeFiniteJets.localJetPairing
  rw [P038.CompactJetSupport.localized_integrand C g i K hK.isClosed s.val s.property.1 m chi rho hKU hchi,
    P038.CompactJetSupport.localized_integrand C g i K hK.isClosed s.val s.property.1 m chi (fun z => scale*rho z) hKU hchi]
  have hi : (∫ z, (scale*rho z) * NativeFiniteJets.nativeJetPairing C g s.val s.val m i z) =
      scale * ∫ z, rho z * NativeFiniteJets.nativeJetPairing C g s.val s.val m i z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => mul_assoc _ _ _)
  rw [hi]
  ring

end NativeSupport


#print axioms map_inverse_of_image
#print axioms integral_of_pushforward
#print axioms stage_global_energy_support
#print axioms stage_global_eq_localJetPairing
#print axioms stage_global_eq_scaled_localJetPairing
end P053.NativeChartMeasure
end
