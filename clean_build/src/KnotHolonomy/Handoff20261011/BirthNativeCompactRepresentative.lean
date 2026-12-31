import KnotHolonomy.Handoff20261011.BirthNativeCollarExtension
import KnotHolonomy.Handoff20261011.BirthCollarCompactCarrier

/-!
# Compact representatives from the proved actual native collar primitive

The original native closed form is changed by the actual covariant derivative
of the constructed global cutoff section.  The original quotient class is
unchanged.  Native derivative naturality and the actual collar map's surjective
tangent map prove vanishing on the smaller original collar.  The already
proved actual geometric carrier then gives compact support in Complement K.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Function Filter Topology Bundle Manifold

namespace KnotHolonomy.Handoff20261011.BirthNativeCompactRepresentative
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open BirthPeripheralCollarExactness BirthNativeCollarExtension BirthCollarCompactCarrier
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

/-- The actual smooth local inverse makes the original collar tangent map surjective. -/
theorem collarSmoothMap_mfderiv_surjective (K : Representative)
    (z : collarSourceOpen (innerRadius K)) :
    Function.Surjective (mfderiv sourceModel (𝓡 3) (collarSmoothMap K) z) := by
  let x := collarSmoothMap K z
  have ht : x ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (collarTubeInclusion K z)
  have hi : tubeInverse K x = z.val := tubeInverse_nativeTubeParam K (collarTubeInclusion K z)
  have hd : x ∈ collarExtensionDomain K :=
    ⟨ht, by simpa only [Set.mem_setOf_eq, hi] using z.property.2⟩
  have he : (collarSmoothMap K : collarSourceOpen (innerRadius K) → Complement K) ∘
      collarInverse K =ᶠ[𝓝 x] id := by
    filter_upwards [(collarExtensionDomain_isOpen K).mem_nhds hd] with y hy
    exact collarSmoothMap_inverse K hy
  have hD := mfderiv_comp x
    ((collarSmoothMap K).contMDiff.mdifferentiable (by simp) (collarInverse K x))
    ((collarInverse_contMDiffAt K hd).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_id] at hD
  have hiz : collarInverse K x = z := collarInverse_collarSmoothMap K z
  rw [hiz] at hD
  intro u
  refine ⟨mfderiv (𝓡 3) sourceModel (collarInverse K) x u, ?_⟩
  exact (congrArg (fun L => L u) hD).symm

section GenericNative
variable (K : Representative)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ (Complement K) F ι) [Z.IsContMDiff (𝓡 3) ∞]
  (σ : ContMDiffSection sourceModel F ∞
    ((collarSmoothMap K : collarSourceOpen (innerRadius K) → Complement K) *ᵖ Z.Fiber))

/-- Equality of the same native section germs gives equality of their actual native derivatives. -/
theorem extendNativeCollarSection_pullback_connection_near
    (z : collarSourceOpen (innerRadius K)) (hz : ‖z.val.2‖ < collarExtensionInnerRadius K) :
    pullbackBundleForm (𝓡 3) sourceModel Z (collarSmoothMap K)
        (coreChartConnection (𝓡 3) Z (extendNativeCollarSection K Z σ)) z =
      pullbackCoreConnection (𝓡 3) sourceModel Z (collarSmoothMap K) σ z := by
  have heq : ∀ᶠ w in 𝓝 z,
      extendNativeCollarSection K Z σ (collarSmoothMap K w) = σ w := by
    have hn : Continuous (fun w : collarSourceOpen (innerRadius K) => ‖w.val.2‖) :=
      continuous_subtype_val.snd.norm
    filter_upwards [hn.continuousAt.eventually_lt continuousAt_const hz] with w hw
    exact extendNativeCollarSection_collar K Z σ w hw.le
  rw [← pullbackCoreConnection_section (𝓡 3) sourceModel Z (collarSmoothMap K)
    (extendNativeCollarSection K Z σ) z (extendNativeCollarSection K Z σ).mdifferentiableAt]
  change mvfderiv sourceModel
      (pullbackSectionCoordinate (𝓡 3) sourceModel Z (collarSmoothMap K)
        (Z.indexAt (collarSmoothMap K z))
        (fun w => extendNativeCollarSection K Z σ (collarSmoothMap K w))) z =
    mvfderiv sourceModel
      (pullbackSectionCoordinate (𝓡 3) sourceModel Z (collarSmoothMap K)
        (Z.indexAt (collarSmoothMap K z)) σ) z
  apply mvfderiv_eq_of_eventuallyEq sourceModel
  filter_upwards [heq] with w hw
  simp only [pullbackSectionCoordinate_apply, hw]
end GenericNative

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
local instance nativeCompactComplementLocallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

variable (α : complementClosedOneForms K b p ρ)
  (σ : ContMDiffSection sourceModel su2 ∞
    ((collarSmoothMap K : collarSourceOpen (innerRadius K) → Complement K) *ᵖ
      (complementAdjointBundleCore K b p ρ).Fiber))

/-- Actual tangent surjectivity turns native pullback exactness into the original local derivative equation. -/
theorem nativeExtension_connection_eq_near
    (hσ : ∀ z, pullbackCoreConnection (𝓡 3) sourceModel (complementAdjointBundleCore K b p ρ)
      (collarSmoothMap K) σ z =
      pullbackBundleForm (𝓡 3) sourceModel (complementAdjointBundleCore K b p ρ)
        (collarSmoothMap K) α.val z)
    (z : collarSourceOpen (innerRadius K)) (hz : ‖z.val.2‖ < collarExtensionInnerRadius K) :
    complementAdjointConnection K b p ρ
        (extendNativeCollarSection K (complementAdjointBundleCore K b p ρ) σ) (collarSmoothMap K z) =
      α.val (collarSmoothMap K z) := by
  have h := (extendNativeCollarSection_pullback_connection_near K
    (complementAdjointBundleCore K b p ρ) σ z hz).trans (hσ z)
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v, hv⟩ := collarSmoothMap_mfderiv_surjective K z u
  have he := congrArg (fun L => L v) h
  change complementAdjointConnection K b p ρ
      (extendNativeCollarSection K (complementAdjointBundleCore K b p ρ) σ)
      (collarSmoothMap K z) (mfderiv sourceModel (𝓡 3) (collarSmoothMap K) z v) =
    α.val (collarSmoothMap K z) (mfderiv sourceModel (𝓡 3) (collarSmoothMap K) z v) at he
  simpa only [hv] using he

/-- The concrete native representative differs by the genuine native covariant differential. -/
def nativeCutoffRepresentative : complementClosedOneForms K b p ρ :=
  ⟨α.val - complementSmoothD0 K b p ρ
      (extendNativeCollarSection K (complementAdjointBundleCore K b p ρ) σ),
    (complementClosedOneForms K b p ρ).sub_mem α.property
      (complementSmoothD0_range_le_closed K b p ρ
        ⟨extendNativeCollarSection K (complementAdjointBundleCore K b p ρ) σ, rfl⟩)⟩

/-- The exact original native quotient class is retained by the actual derivative subtraction. -/
theorem nativeCutoffRepresentative_class :
    (complementExactOneForms K b p ρ).mkQ (nativeCutoffRepresentative K b p ρ α σ) =
      (complementExactOneForms K b p ρ).mkQ α := by
  apply (Submodule.Quotient.eq (complementExactOneForms K b p ρ)).mpr
  change (nativeCutoffRepresentative K b p ρ α σ).val - α.val ∈
    LinearMap.range (complementSmoothD0 K b p ρ)
  refine ⟨-extendNativeCollarSection K (complementAdjointBundleCore K b p ρ) σ, ?_⟩
  rw [map_neg]
  change -(complementSmoothD0 K b p ρ
    (extendNativeCollarSection K (complementAdjointBundleCore K b p ρ) σ)) =
    (α.val - complementSmoothD0 K b p ρ
      (extendNativeCollarSection K (complementAdjointBundleCore K b p ρ) σ)) - α.val
  abel

/-- The constructed native representative vanishes on the genuine original smaller radial collar. -/
theorem nativeCutoffRepresentative_zero_near
    (hσ : ∀ z, pullbackCoreConnection (𝓡 3) sourceModel (complementAdjointBundleCore K b p ρ)
      (collarSmoothMap K) σ z =
      pullbackBundleForm (𝓡 3) sourceModel (complementAdjointBundleCore K b p ρ)
        (collarSmoothMap K) α.val z)
    {x : Complement K} (hx : x ∈ puncturedTube K)
    (hr : ‖(tubeInverse K x).2‖ < collarExtensionInnerRadius K) :
    (nativeCutoffRepresentative K b p ρ α σ).val x = 0 := by
  have hd : x ∈ collarExtensionDomain K :=
    ⟨hx, hr.trans (collarExtensionInnerRadius_lt_inner K)⟩
  have hz : ‖(collarInverse K x).val.2‖ < collarExtensionInnerRadius K := by
    rw [collarInverse_val K hd]
    exact hr
  have he := nativeExtension_connection_eq_near K b p ρ α σ hσ (collarInverse K x) hz
  rw [collarSmoothMap_inverse K hd] at he
  change α.val x - complementAdjointConnection K b p ρ
    (extendNativeCollarSection K (complementAdjointBundleCore K b p ρ) σ) x = 0
  rw [he, sub_self]

/-- Actual radial vanishing yields actual compact support in the unchanged open complement. -/
theorem nativeCutoffRepresentative_hasCompactSupport
    (hσ : ∀ z, pullbackCoreConnection (𝓡 3) sourceModel (complementAdjointBundleCore K b p ρ)
      (collarSmoothMap K) σ z =
      pullbackBundleForm (𝓡 3) sourceModel (complementAdjointBundleCore K b p ρ)
        (collarSmoothMap K) α.val z) :
    HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from
      (nativeCutoffRepresentative K b p ρ α σ).val x)) := by
  apply hasCompactSupport_of_radial_tube_zero K (collarExtensionInnerRadius_pos K)
    ((collarExtensionInnerRadius_lt_inner K).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le
  intro x hx hr
  exact nativeCutoffRepresentative_zero_near K b p ρ α σ hσ hx hr

omit σ in
/-- The proved native collar primitive constructs a compact representative of the same genuine native class. -/
theorem exists_compactRepresentative_of_nativeCollarExact
    (hα : NativeCollarExact K b p ρ α) :
    ∃ β : complementClosedOneForms K b p ρ,
      HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from β.val x)) ∧
      (complementExactOneForms K b p ρ).mkQ β = (complementExactOneForms K b p ρ).mkQ α := by
  obtain ⟨σ, hσ⟩ := hα
  exact ⟨nativeCutoffRepresentative K b p ρ α σ,
    nativeCutoffRepresentative_hasCompactSupport K b p ρ α σ hσ,
    nativeCutoffRepresentative_class K b p ρ α σ⟩

end KnotHolonomy.Handoff20261011.BirthNativeCompactRepresentative
