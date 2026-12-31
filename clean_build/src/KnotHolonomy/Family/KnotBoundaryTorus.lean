import KnotHolonomy.Family.KnotTubularNeighborhood
import KnotHolonomy.Family.KnotComplement
import KnotHolonomy.Family.LocalDiffeomorphImmersion

/-!
# The actual torus at the proved tube radius

The normal circle has the literal real/imaginary coordinates of the actual
complex unit circle. Its image under the actual tube map is a compact torus
outside the actual knot image. Longitudinal parameter curves use the proved
chosen normal frame and are called `framedLongitude`; no zero-linking or
preferred-longitude property is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.KnotBoundaryTorus

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement

abbrev TorusSource := Circle × Circle
abbrev torusModel := (𝓡 1).prod (𝓡 1)

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- The actual normal-circle coordinates in the proved normal plane. -/
def circleCoordinates (z : Circle) : E2 := Complex.orthonormalBasisOneI.repr (z : ℂ)

/-- These coordinates are literally the actual real and imaginary parts. -/
theorem circleCoordinates_eq_re_im (z : Circle) :
    circleCoordinates z = WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im] :=
  congrArg (WithLp.toLp 2) (Complex.orthonormalBasisOneI_repr_apply (z : ℂ))

@[simp] theorem circleCoordinates_norm (z : Circle) : ‖circleCoordinates z‖ = 1 := by
  rw [circleCoordinates, Complex.orthonormalBasisOneI.repr.norm_map]
  exact Circle.norm_coe z

/-- The literal normal-circle coordinate map is injective. -/
theorem circleCoordinates_injective : Injective circleCoordinates := by
  intro z w h
  apply Subtype.ext
  exact Complex.orthonormalBasisOneI.repr.injective h

/-- The literal normal-circle coordinate map is globally smooth. -/
theorem circleCoordinates_contMDiff : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ circleCoordinates :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞))

/-- The actual radial real-linear map used to scale the normal circle. -/
def radialCoordinatesCLM (K : Representative) : ℂ →L[ℝ] E2 :=
  tubeRadius K • Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap

/-- The actual radial normal-circle coordinates. -/
def radialCoordinates (K : Representative) (z : Circle) : E2 := radialCoordinatesCLM K (z : ℂ)

@[simp] theorem radialCoordinates_apply (K : Representative) (z : Circle) :
    radialCoordinates K z = tubeRadius K • circleCoordinates z := rfl

@[simp] theorem radialCoordinates_norm (K : Representative) (z : Circle) :
    ‖radialCoordinates K z‖ = tubeRadius K := by
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos (tubeRadius_pos K)]

/-- The radial linear map is injective because the proved actual radius is positive. -/
theorem radialCoordinatesCLM_injective (K : Representative) : Injective (radialCoordinatesCLM K) := by
  intro z w h
  apply Complex.orthonormalBasisOneI.repr.injective
  exact smul_right_injective E2 (tubeRadius_pos K).ne' h

/-- The actual radial circle map is injective. -/
theorem radialCoordinates_injective (K : Representative) : Injective (radialCoordinates K) :=
  fun _ _ h => Subtype.ext (radialCoordinatesCLM_injective K h)

/-- The actual radial circle map is globally smooth. -/
theorem radialCoordinates_contMDiff (K : Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (radialCoordinates K) :=
  (radialCoordinatesCLM K).contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞))

/-- The actual radial circle differential is injective, before any immersion bundle is built. -/
theorem radialCoordinates_mfderiv_injective (K : Representative) (z : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, E2) (radialCoordinates K) z) := by
  change Injective (mfderiv (M := Circle) (M' := E2) (𝓡 1) 𝓘(ℝ, E2)
    ((radialCoordinatesCLM K) ∘ (fun w : Circle => (w : ℂ))) z)
  have hLd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (radialCoordinatesCLM K) (z : ℂ) :=
    ((radialCoordinatesCLM K).contMDiff (n := ∞) (z : ℂ)).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (M := Circle) (M' := ℂ) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) z :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞) z).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hLd hcd]
  have hL : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (radialCoordinatesCLM K) (z : ℂ)) := by
    rw [mfderiv_eq_fderiv, (radialCoordinatesCLM K).hasFDerivAt.fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (radialCoordinatesCLM K (z : ℂ))).symm.injective.comp
      ((radialCoordinatesCLM_injective K).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : ℂ)).injective)
  have hc : Injective (mfderiv (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) z) := by
    intro u v huv
    apply injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : ℂ))
        (mfderiv (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) z u) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : ℂ))
        (mfderiv (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) z v)
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : ℂ)) huv
  exact hL.comp hc

/-- The actual radial circle map is a strong chart-normal-form immersion. -/
theorem radialCoordinates_isImmersion (K : Representative) :
    IsImmersion (𝓡 1) 𝓘(ℝ, E2) ∞ (radialCoordinates K) :=
  circle_isImmersion_of_isDiffImmersionAt (radialCoordinates_contMDiff K)
    (fun z => IsDiffImmersionAt.of_injective_of_finiteDimensional
      (radialCoordinates_mfderiv_injective K z))

/-- The actual torus source at the selected radius in the actual tube domain ambient manifold. -/
def boundarySource (K : Representative) (p : TorusSource) : Source :=
  (p.1, radialCoordinates K p.2)

/-- The actual boundary source lies in the proved closed radial domain. -/
theorem boundarySource_mem_closed (K : Representative) (p : TorusSource) :
    boundarySource K p ∈ closedRadialDomain (tubeRadius K) := by
  change ‖radialCoordinates K p.2‖ ≤ tubeRadius K
  rw [radialCoordinates_norm]

/-- The actual boundary source map is injective. -/
theorem boundarySource_injective (K : Representative) : Injective (boundarySource K) := by
  intro p q h
  exact Prod.ext (congrArg (fun x : Source => x.1) h)
    (radialCoordinates_injective K (congrArg (fun x : Source => x.2) h))

/-- The actual boundary source map is globally smooth. -/
theorem boundarySource_contMDiff (K : Representative) :
    ContMDiff torusModel sourceModel ∞ (boundarySource K) :=
  contMDiff_fst.prodMk ((radialCoordinates_contMDiff K).comp contMDiff_snd)

/-- The actual boundary source has the strong product-immersion charts. -/
theorem boundarySource_isImmersion (K : Representative) :
    IsImmersion torusModel sourceModel ∞ (boundarySource K) := by
  change IsImmersion torusModel sourceModel ∞ (Prod.map id (radialCoordinates K))
  exact IsImmersion.id.prodMap (radialCoordinates_isImmersion K)

/-- The actual torus in S3, using the proved selected radius and actual tube map. -/
def boundaryTorus (K : Representative) (p : TorusSource) : S3 :=
  tubeMap K (boundarySource K p)

/-- The formula is literally T(s,r times the actual complex-circle coordinates). -/
theorem boundaryTorus_apply (K : Representative) (s z : Circle) :
    boundaryTorus K (s, z) = tubeMap K (s, tubeRadius K • circleCoordinates z) := rfl

/-- The actual torus is globally smooth. -/
theorem boundaryTorus_contMDiff (K : Representative) :
    ContMDiff torusModel (𝓡 3) ∞ (boundaryTorus K) :=
  (tubeMap_contMDiff K).comp (boundarySource_contMDiff K)

/-- The actual torus is injective by proved cross-fiber injectivity at the closed radius. -/
theorem boundaryTorus_injective (K : Representative) : Injective (boundaryTorus K) := by
  intro p q h
  exact boundarySource_injective K
    (tubeMap_injOn_closed K (boundarySource_mem_closed K p) (boundarySource_mem_closed K q) h)

/-- Compactness of the actual source makes the actual continuous injection a topological embedding. -/
theorem boundaryTorus_isClosedEmbedding (K : Representative) : IsClosedEmbedding (boundaryTorus K) :=
  (boundaryTorus_contMDiff K).continuous.isClosedEmbedding (boundaryTorus_injective K)

/-- The actual torus has strong immersion charts, from actual product charts and actual local inverses. -/
theorem boundaryTorus_isImmersion (K : Representative) :
    IsImmersion torusModel (𝓡 3) ∞ (boundaryTorus K) :=
  KnotHolonomy.Family.LocalDiffeomorphImmersion.immersion_comp_localDiffeomorphAt
    (boundarySource_isImmersion K)
    (fun p => tubeMap_isLocalDiffeomorphOn_closed K
      ⟨boundarySource K p, boundarySource_mem_closed K p⟩)

/-- The actual radius torus is a genuine smooth embedding into the actual three-sphere. -/
theorem boundaryTorus_isSmoothEmbedding (K : Representative) :
    IsSmoothEmbedding torusModel (𝓡 3) ∞ (boundaryTorus K) :=
  ⟨boundaryTorus_isImmersion K, (boundaryTorus_isClosedEmbedding K).isEmbedding⟩

/-- The actual embedded torus, bundled only after proving its charts and topological embedding. -/
def boundaryTorusEmbedding (K : Representative) :
    TauCeti.SmoothEmbedding torusModel (𝓡 3) ∞ TorusSource S3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (boundaryTorus K) (boundaryTorus_isSmoothEmbedding K)

@[simp] theorem boundaryTorusEmbedding_apply (K : Representative) (p : TorusSource) :
    boundaryTorusEmbedding K p = boundaryTorus K p := rfl
/-- The image of the actual torus is compact. -/
theorem boundaryTorus_image_isCompact (K : Representative) : IsCompact (range (boundaryTorus K)) :=
  isCompact_range (boundaryTorus_contMDiff K).continuous

/-- The image of the actual torus is closed in the actual three-sphere. -/
theorem boundaryTorus_image_isClosed (K : Representative) : IsClosed (range (boundaryTorus K)) :=
  (boundaryTorus_image_isCompact K).isClosed

/-- No actual boundary torus point lies on the actual knot image. -/
theorem boundaryTorus_not_mem_knotImage (K : Representative) (p : TorusSource) :
    boundaryTorus K p ∉ range K := by
  rintro ⟨s, hs⟩
  have hz : (s, (0 : E2)) ∈ closedRadialDomain (tubeRadius K) := by
    change ‖(0 : E2)‖ ≤ tubeRadius K
    simpa using (tubeRadius_pos K).le
  have heq : tubeMap K (boundarySource K p) = tubeMap K (s, (0 : E2)) := by
    rw [tubeMap_zero]
    exact hs.symm
  have hsource := tubeMap_injOn_closed K (boundarySource_mem_closed K p) hz heq
  have hzero : radialCoordinates K p.2 = 0 := congrArg Prod.snd hsource
  have hn := radialCoordinates_norm K p.2
  rw [hzero, norm_zero] at hn
  exact (tubeRadius_pos K).ne' hn.symm

/-- The actual compact torus image is disjoint from the actual knot image. -/
theorem boundaryTorus_image_disjoint_knotImage (K : Representative) :
    Disjoint (range (boundaryTorus K)) (range K) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p, rfl⟩ hk
  exact boundaryTorus_not_mem_knotImage K p hk

/-- The actual boundary torus map into the genuine open knot complement. -/
def boundaryToComplement (K : Representative) (p : TorusSource) : Complement K :=
  ⟨boundaryTorus K p, boundaryTorus_not_mem_knotImage K p⟩

@[simp] theorem boundaryToComplement_coe (K : Representative) (p : TorusSource) :
    (boundaryToComplement K p : S3) = boundaryTorus K p := rfl

/-- The actual boundary torus map into the actual complement is smooth. -/
theorem boundaryToComplement_contMDiff (K : Representative) :
    ContMDiff torusModel (𝓡 3) ∞ (boundaryToComplement K) := by
  apply (ContMDiff.subtypeVal_comp_iff (complementOpen K) _).mp
  exact boundaryTorus_contMDiff K

/-- The actual boundary torus map into the actual complement is continuous. -/
theorem boundaryToComplement_continuous (K : Representative) : Continuous (boundaryToComplement K) :=
  (boundaryToComplement_contMDiff K).continuous

/-- The actual torus remains injective after its codomain is restricted to the actual complement. -/
theorem boundaryToComplement_injective (K : Representative) : Injective (boundaryToComplement K) := by
  intro p q h
  exact boundaryTorus_injective K (congrArg (fun x : Complement K => (x : S3)) h)

/-- The actual torus image is compact also in the genuine open complement. -/
theorem boundaryToComplement_image_isCompact (K : Representative) :
    IsCompact (range (boundaryToComplement K)) :=
  isCompact_range (boundaryToComplement_continuous K)
/-- The actual normal-fiber parameter circle, with no orientation or linking assertion added. -/
def meridian (K : Representative) (s : Circle) (z : Circle) : Complement K :=
  boundaryToComplement K (s, z)

/-- The actual s-direction parameter circle in the selected arbitrary normal framing. -/
def framedLongitude (K : Representative) (z : Circle) (s : Circle) : Complement K :=
  boundaryToComplement K (s, z)

/-- The actual parameter meridian is smooth in the actual complement. -/
theorem meridian_contMDiff (K : Representative) (s : Circle) :
    ContMDiff (𝓡 1) (𝓡 3) ∞ (meridian K s) :=
  (boundaryToComplement_contMDiff K).comp (contMDiff_const.prodMk contMDiff_id)

/-- The framed longitudinal parameter curve is smooth in the actual complement. -/
theorem framedLongitude_contMDiff (K : Representative) (z : Circle) :
    ContMDiff (𝓡 1) (𝓡 3) ∞ (framedLongitude K z) :=
  (boundaryToComplement_contMDiff K).comp (contMDiff_id.prodMk contMDiff_const)

/-- Distinct points of the actual meridian parameter circle give distinct actual complement points. -/
theorem meridian_injective (K : Representative) (s : Circle) : Injective (meridian K s) := by
  intro z w h
  have hp : (s, z) = (s, w) := boundaryToComplement_injective K h
  exact congrArg (fun p : TorusSource => p.2) hp

/-- The actual framed longitudinal parameter curve is injective. -/
theorem framedLongitude_injective (K : Representative) (z : Circle) : Injective (framedLongitude K z) := by
  intro s t h
  have hp : (s, z) = (t, z) := boundaryToComplement_injective K h
  exact congrArg (fun p : TorusSource => p.1) hp
end KnotHolonomy.Family.KnotBoundaryTorus








