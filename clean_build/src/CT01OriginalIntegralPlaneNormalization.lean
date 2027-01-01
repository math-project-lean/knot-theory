import CT01OriginalCanonicalAnnulusLiteralPositiveEndpoint
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralPlaneNormalization
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open CT01OriginalCanonicalAnnulusLiteralPositiveEndpoint
def scaleTwo (r : ℝ) (hr : 0 < r) : E2 ≃L[ℝ] E2 :=
  (LinearEquiv.smulOfNeZero ℝ E2 r hr.ne').toContinuousLinearEquiv
theorem scaleTwo_avoids (r : ℝ) (hr : 0 < r) : MapsTo (scaleTwo r hr) ({(0:E2)}ᶜ) ({(0:E2)}ᶜ) :=
  fun _ hv h => hv ((scaleTwo r hr).injective (h.trans (map_zero (scaleTwo r hr)).symm))
theorem scaleTwo_local_id (r : ℝ) (hr : 0 < r) :
    integralRelativeHomologyMap 2 (scaleTwo r hr : C(E2,E2)) (scaleTwo_avoids r hr) = LinearMap.id := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign (scaleTwo r hr)
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
  have lin : (scaleTwo r hr).toLinearMap = r • (LinearMap.id : E2 →ₗ[ℝ] E2) := by ext v;rfl
  have det : LinearMap.det (scaleTwo r hr).toLinearMap = r^2 := by rw [lin,LinearMap.det_smul,LinearMap.det_id,hdim,mul_one]
  rw [hdim,det,sign_pos (pow_pos hr 2)] at h
  simpa using h
theorem scaleTwo_push_cube (r : ℝ) (hr : 0<r) :
    ((integralSingularChainMap (scaleTwo r hr : C(E2,E2))).f 2).hom (cubeChain 2 (originalPlaneCubeSimplex 0 1)) =
      cubeChain 2 (originalPlaneCubeSimplex 0 r) := by
  rw [originalCubeChain_two_map]
  apply congrArg (cubeChain 2)
  funext π
  apply ContinuousMap.ext;intro t
  change r • ((0:E2) + (1:ℝ) • cubeSimplexValue 2 π t) = 0 + r • cubeSimplexValue 2 π t
  simp
theorem positive_two_cube_integral_radius_independent (r : ℝ) (hr : 0 < r) :
    originalRelativeTwoClass ({(0:E2)}ᶜ) (cubeChain 2 (originalPlaneCubeSimplex 0 r))
        (originalPlaneCubeChain_boundary_supported 0 r hr) =
      originalRelativeTwoClass ({(0:E2)}ᶜ) (cubeChain 2 (originalPlaneCubeSimplex 0 1))
        (originalPlaneCubeChain_boundary_supported 0 1 (by norm_num)) := by
  let A : Set E2 := {(0:E2)}ᶜ
  let c := cubeChain 2 (originalPlaneCubeSimplex 0 1)
  let h := originalPlaneCubeChain_boundary_supported 0 1 (by norm_num)
  have tr := originalRelativeTwoClass_map (scaleTwo r hr : C(E2,E2)) (scaleTwo_avoids r hr) c h
  rw [scaleTwo_local_id] at tr
  have eqClass {c e : Chain 2 E2} (hc : SupportedIn 1 A (((integralSingularChains E2).d 2 1).hom c))
      (he : SupportedIn 1 A (((integralSingularChains E2).d 2 1).hom e)) (q : c=e) :
      originalRelativeTwoClass A c hc = originalRelativeTwoClass A e he := by subst e;rfl
  have e := eqClass ((scaleTwo_push_cube r hr).symm ▸ originalPlaneCubeChain_boundary_supported 0 r hr) (originalPlaneCubeChain_boundary_supported 0 r hr) (scaleTwo_push_cube r hr)
  exact (tr.trans e).symm

open Manifold
variable {K : Representative}
local notation "M" d => PuncturedSource d

def originalPlaneAt (d : ImmersedDisk K) (p : M d) : C(M d,E2) :=
  ⟨fun q => q.val-p.val,continuous_subtype_val.sub continuous_const⟩

theorem originalPlaneAt_avoids (d : ImmersedDisk K) (p : M d) :
    MapsTo (originalPlaneAt d p) ({p}ᶜ) ({(0:E2)}ᶜ) := by
  intro q hq h
  apply hq
  apply Subtype.ext
  exact sub_eq_zero.mp h

theorem original_boundary_avoids_p (d : ImmersedDisk K)
    (z : Chain 2 (M d)) (hz : SourceFundamentalCycle d z)
    (p : M d) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    SupportedIn 1 ({p}ᶜ) ((integralSingularChains (M d)).d 2 1 z) := by
  have hpB := ((modelWithCornersEuclideanHalfSpace 2).isInteriorPoint_iff_not_isBoundaryPoint p).mp hp
  have sub : (modelWithCornersEuclideanHalfSpace 2).boundary (M d) ⊆ ({p}ᶜ : Set (M d)) :=
    fun q hq he => hpB (he ▸ hq)
  change _ ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion _)).f 1).hom
  have qb := hz.1
  change _ ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion _)).f 1).hom at qb
  rw [← integralSingularChainsIn_eq_range] at qb ⊢
  exact integralSingularChainsIn_mono 1 sub qb

/-- Exact integral positive normalization of arbitrary given original z
after translating the same original source point to the plane origin. -/
theorem original_source_integral_plane_unit_normalization (d : ImmersedDisk K)
    (z : Chain 2 (M d)) (hz : SourceFundamentalCycle d z)
    (p : M d) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    integralRelativeHomologyMap 2 (originalPlaneAt d p) (originalPlaneAt_avoids d p)
      (originalRelativeTwoClass ({p}ᶜ) z (original_boundary_avoids_p d z hz p hp)) =
      originalRelativeTwoClass ({(0:E2)}ᶜ) (cubeChain 2 (originalPlaneCubeSimplex 0 1))
        (originalPlaneCubeChain_boundary_supported 0 1 (by norm_num)) := by
  obtain ⟨r,g,hr,hg,he⟩ := hz.2 p hp
  let A : Set (M d) := ({p}ᶜ)
  have hc : SupportedIn 1 A ((integralSingularChains (M d)).d 2 1 (cubeChain 2 g)) :=
    originalSourceCubeChain_boundary_supported d p r hr g hg
  have eq := (originalRelativeTwoClass_eq_iff A z (cubeChain 2 g)
    (original_boundary_avoids_p d z hz p hp) hc).mpr he
  rw [eq,originalRelativeTwoClass_map]
  have ch : ((integralSingularChainMap (originalPlaneAt d p)).f 2).hom (cubeChain 2 g) =
    cubeChain 2 (originalPlaneCubeSimplex 0 r) := by
    rw [originalCubeChain_two_map]
    apply congrArg (cubeChain 2)
    funext π
    apply ContinuousMap.ext
    intro t
    change (g π t).val-p.val = 0 + r • cubeSimplexValue 2 π t
    rw [hg,add_sub_cancel_left,zero_add]
  have eqClass {c e : Chain 2 E2}
      (hc : SupportedIn 1 ({(0:E2)}ᶜ) ((integralSingularChains E2).d 2 1 c))
      (he : SupportedIn 1 ({(0:E2)}ᶜ) ((integralSingularChains E2).d 2 1 e))
      (h : c=e) :
      originalRelativeTwoClass ({(0:E2)}ᶜ) c hc = originalRelativeTwoClass ({(0:E2)}ᶜ) e he := by subst e;rfl
  exact (eqClass _ (originalPlaneCubeChain_boundary_supported 0 r hr) ch).trans
    (positive_two_cube_integral_radius_independent r hr)

theorem original_source_integral_plane_compares_canonical (d : ImmersedDisk K)
    (z : Chain 2 (M d)) (hz : SourceFundamentalCycle d z)
    (p : M d) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    let z₀ := originalSourceAnnulusTwoChain d
    let hz₀ := canonical_original_integral_annulus_normalized d
    let f := integralRelativeHomologyMap 2 (originalPlaneAt d p) (originalPlaneAt_avoids d p)
    f (originalRelativeTwoClass ({p}ᶜ) z (original_boundary_avoids_p d z hz p hp)) =
      f (originalRelativeTwoClass ({p}ᶜ) z₀ (original_boundary_avoids_p d z₀ hz₀ p hp)) := by
  dsimp only
  exact (original_source_integral_plane_unit_normalization d z hz p hp).trans
    (original_source_integral_plane_unit_normalization d (originalSourceAnnulusTwoChain d)
      (canonical_original_integral_annulus_normalized d) p hp).symm

#print axioms positive_two_cube_integral_radius_independent
#print axioms original_source_integral_plane_unit_normalization
#print axioms original_source_integral_plane_compares_canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralPlaneNormalization
