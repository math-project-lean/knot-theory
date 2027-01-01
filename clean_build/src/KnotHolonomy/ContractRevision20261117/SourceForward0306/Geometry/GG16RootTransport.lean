import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16BracketTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16RootAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open Geometry.GG13Physical

theorem originalNative_Cartan_root_decomposition (a : AdjointModel) :
    a = (nativeHilbertEquiv a).fst • originalNativeH +
      originalNativeLowerRoot (rootFlip (nativeHilbertEquiv a).snd) := by
  apply nativeHilbertEquiv.injective
  simp only [map_add,map_smul,originalNativeH,originalNativeLowerRoot,
    LinearEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [SU2HilbertTrace.diagonal,lowerRoot,root,rootFlip]
  · simp [SU2HilbertTrace.diagonal,lowerRoot,root,rootFlip]

theorem originalNative_root_plane (a : AdjointModel) :
    inner ℝ originalNativeH a = 0 ↔ ∃ c : ℂ, a = originalNativeLowerRoot c := by
  constructor
  · intro ha
    have hh : (nativeHilbertEquiv a).fst = 0 := by
      rw [← nativeHilbertEquiv_inner] at ha
      simpa [originalNativeH,SU2HilbertTrace.diagonal,WithLp.prod_inner_apply] using ha
    exact ⟨rootFlip (nativeHilbertEquiv a).snd,by
      simpa only [hh,zero_smul,zero_add] using originalNative_Cartan_root_decomposition a⟩
  · rintro ⟨c,rfl⟩
    exact originalNativeLowerRoot_orthogonal c

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (p : Completion.Surface d) (z : Model 4) (hz : z ∈ actualStrictTail S p)
  (x : Model 4) (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))

theorem actualFlatMetricFrame_bracket (a b : AdjointModel) :
    actualFlatMetricFrame S hS hAb p z hz x hx (actualModelBracket a b) =
      actualModelBracket (actualFlatMetricFrame S hS hAb p z hz x hx a)
        (actualFlatMetricFrame S hS hAb p z hz x hx b) :=
  actual_native_frame_bracket S hS p z hz.1 x
    (actualFlatMetricBox_in_metric S hS hAb p z hz hx) a b

theorem actualFlatMetricFrame_inverse_bracket (a b : AdjointModel) :
    (actualFlatMetricFrame S hS hAb p z hz x hx).symm (actualModelBracket a b) =
      actualModelBracket ((actualFlatMetricFrame S hS hAb p z hz x hx).symm a)
        ((actualFlatMetricFrame S hS hAb p z hz x hx).symm b) := by
  apply (actualFlatMetricFrame S hS hAb p z hz x hx).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actualFlatMetricFrame_bracket,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

def actualTransportedJroot : AdjointModel →L[ℝ] AdjointModel :=
  (-1/2 : ℝ) • actualBracketCLM
    (actualFlatMetricFrame S hS hAb p z hz x hx originalNativeH)

theorem actualTransportedJroot_intertwines (a : AdjointModel) :
    actualTransportedJroot S hS hAb p z hz x hx
      (actualFlatMetricFrame S hS hAb p z hz x hx a) =
    actualFlatMetricFrame S hS hAb p z hz x hx (originalNativeJroot a) := by
  change (-1/2 : ℝ) • actualModelBracket _ _ = _
  rw [←actualFlatMetricFrame_bracket,←map_smul]
  rfl

theorem actualTransportedJroot_lower (c : ℂ) :
    actualTransportedJroot S hS hAb p z hz x hx
      (actualFlatMetricFrame S hS hAb p z hz x hx (originalNativeLowerRoot c)) =
    actualFlatMetricFrame S hS hAb p z hz x hx (originalNativeLowerRoot (Complex.I*c)) := by
  rw [actualTransportedJroot_intertwines,originalNativeJroot_lower]

theorem actualTransportedRoot_plane (a : AdjointModel) :
    inner ℝ (actualFlatMetricFrame S hS hAb p z hz x hx originalNativeH) a = 0 ↔
      ∃ c : ℂ, a = actualFlatMetricFrame S hS hAb p z hz x hx (originalNativeLowerRoot c) := by
  let E := actualFlatMetricFrame S hS hAb p z hz x hx
  have he : inner ℝ (E originalNativeH) a = inner ℝ originalNativeH (E.symm a) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using E.inner_map_map originalNativeH (E.symm a)
  rw [he,originalNative_root_plane]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,by rw [←hc,LinearIsometryEquiv.apply_symm_apply]⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,E.symm_apply_apply _⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNative_root_plane
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualFlatMetricFrame_inverse_bracket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualTransportedJroot_intertwines
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualTransportedRoot_plane
