import KnotHolonomy.ContractRevision20261020.NativeAmbientMetricVolume

/-! Integrating a locally bounded nonnegative scalar over the genuine
compact ambient middle. The scalar is defined on the actual complement;
its weighted measure is pushed forward by the actual inclusion. No
extension value or preferred-frame selector is chosen on the surface. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeAmbientScalarIntegration
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 NativeAmbientMetricVolume

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d) := borel (Completion.Ambient d)
local instance : BorelSpace (Completion.Ambient d) := ⟨rfl⟩

def LocallyBoundedAlongComplement (f : ASDGeometry.Complement G → ℝ) : Prop :=
  ∀ p : Completion.Ambient d, ∃ (V : Set (Completion.Ambient d)) (B : ℝ),
    IsOpen V ∧ p ∈ V ∧ ∀ q : ASDGeometry.Complement G, q.val ∈ V → f q ≤ B

/-- Ordinary continuity supplies the local bound off the surface; the
given genuine normal-neighborhood bounds handle the surface itself. -/
theorem locallyBoundedAlongComplement_of_surface_bounds
    (f : ASDGeometry.Complement G → ℝ) (hf : Continuous f)
    (hsurface : ∀ s : Completion.Surface d,
      ∃ (V : Set (Completion.Ambient d)) (B : ℝ),
        IsOpen V ∧ Completion.surfaceMap d s ∈ V ∧
          ∀ q : ASDGeometry.Complement G, q.val ∈ V → f q ≤ B) :
    LocallyBoundedAlongComplement G f := by
  classical
  intro p
  by_cases hp : p ∈ range (Completion.surfaceMap d)
  · obtain ⟨s,rfl⟩ := hp
    exact hsurface s
  · let q : ASDGeometry.Complement G := ⟨p,hp⟩
    have hN : f ⁻¹' Iio (f q+1) ∈ 𝓝 q :=
      hf.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (lt_add_one (f q)))
    obtain ⟨U,hUsub,hUopen,hqU⟩ := mem_nhds_iff.mp hN
    let V := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) '' U
    have hVo : IsOpen V := G.complementOpen.isOpen.isOpenMap_subtype_val U hUopen
    refine ⟨V,f q+1,hVo,⟨q,hqU,rfl⟩,?_⟩
    intro r hr
    obtain ⟨t,ht,htr⟩ := hr
    have hEq : t = r := Subtype.val_injective htr
    subst t
    exact (hUsub ht).le

/-- A genuinely locally bounded scalar gives a locally finite weighted
ambient pushforward of the SAME original measure. -/
theorem actualAmbientScalarMeasure_isLocallyFiniteMeasure
    (μ : ASDGeometry.VolumeMeasure G)
    (hμ : IsLocallyFiniteMeasure (actualAmbientMetricVolume G μ))
    (f : ASDGeometry.Complement G → ℝ)
    (hf : LocallyBoundedAlongComplement G f) :
    IsLocallyFiniteMeasure
      (actualAmbientMetricVolume G (μ.withDensity (fun q => ENNReal.ofReal (f q)))) := by
  letI := hμ
  constructor
  intro p
  obtain ⟨V,B,hVo,hpV,hbound⟩ := hf p
  obtain ⟨W,hpW,hWo,hWμ⟩ := (actualAmbientMetricVolume G μ).exists_isOpen_measure_lt_top p
  let Q := V ∩ W
  have hQo : IsOpen Q := hVo.inter hWo
  let U : Set (ASDGeometry.Complement G) :=
    (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' Q
  have hU : MeasurableSet U := hQo.measurableSet.preimage continuous_subtype_val.borel_measurable
  have hWμ' : μ ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' W) < ⊤ := by
    rwa [actualAmbientMetricVolume_apply G μ W hWo.measurableSet] at hWμ
  have hUμ : μ U < ⊤ := (measure_mono (preimage_mono inter_subset_right)).trans_lt hWμ'
  refine ⟨Q,hQo.mem_nhds ⟨hpV,hpW⟩,?_⟩
  calc
    actualAmbientMetricVolume G (μ.withDensity (fun q => ENNReal.ofReal (f q))) Q =
        (μ.withDensity (fun q => ENNReal.ofReal (f q))) U :=
      actualAmbientMetricVolume_apply G _ Q hQo.measurableSet
    _ = ∫⁻ q in U, ENNReal.ofReal (f q) ∂μ :=
      withDensity_apply (μ := μ) _ hU
    _ ≤ ∫⁻ _q in U, ENNReal.ofReal B ∂μ :=
      setLIntegral_mono' hU (fun q hq => ENNReal.ofReal_le_ofReal (hbound q hq.1))
    _ = ENNReal.ofReal B * μ U := setLIntegral_const U _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUμ

/-- The scalar integral is finite on an actual compact ambient subset,
without asserting that its punctured complement is compact. -/
theorem actualScalar_integrableOn_ambient_compact
    (μ : ASDGeometry.VolumeMeasure G)
    (hμ : IsLocallyFiniteMeasure (actualAmbientMetricVolume G μ))
    (f : ASDGeometry.Complement G → ℝ) (hf : AEStronglyMeasurable f μ)
    (hfn : ∀ q, 0 ≤ f q) (hbound : LocallyBoundedAlongComplement G f)
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    IntegrableOn f
      ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' C) μ := by
  letI := G.ambientT2
  letI := actualAmbientScalarMeasure_isLocallyFiniteMeasure G μ hμ f hbound
  have hU : @MeasurableSet (ASDGeometry.Complement G) (borel (ASDGeometry.Complement G))
      ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' C) :=
    hC.measurableSet.preimage continuous_subtype_val.borel_measurable
  have hfinite := hC.measure_lt_top
    (μ := actualAmbientMetricVolume G (μ.withDensity (fun q => ENNReal.ofReal (f q))))
  have hfiniteIntegral : (∫⁻ q in
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' C,
        ENNReal.ofReal (f q) ∂μ) < ⊤ := by
    calc
      _ = (μ.withDensity (fun q => ENNReal.ofReal (f q)))
          ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' C) :=
        (withDensity_apply (μ := μ) _ hU).symm
      _ = actualAmbientMetricVolume G (μ.withDensity (fun q => ENNReal.ofReal (f q))) C :=
        (actualAmbientMetricVolume_apply G _ C hC.measurableSet).symm
      _ < ⊤ := hfinite
  exact ⟨hf.restrict,(hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall hfn)).mpr hfiniteIntegral⟩

#print axioms actualAmbientScalarMeasure_isLocallyFiniteMeasure
#print axioms actualScalar_integrableOn_ambient_compact

end KnotHolonomy.ContractRevision20261020.NativeAmbientScalarIntegration
