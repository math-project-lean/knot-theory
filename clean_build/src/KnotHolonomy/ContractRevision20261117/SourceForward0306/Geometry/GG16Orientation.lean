import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16BracketTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16RootAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open Geometry.GG13Physical

/-- Determinant in the actual original orthonormal (H, upper1, upperI) coordinates.
This is fibre orientation only, not the physical base four-orientation. -/
def originalNativeVolume (a b c : AdjointModel) : ℝ :=
  let A := nativeHilbertEquiv a
  let B := nativeHilbertEquiv b
  let C := nativeHilbertEquiv c
  A.fst*(B.snd.re*C.snd.im-B.snd.im*C.snd.re) -
    A.snd.re*(B.fst*C.snd.im-B.snd.im*C.fst) +
    A.snd.im*(B.fst*C.snd.re-B.snd.re*C.fst)

theorem originalNativeVolume_det (a b c : AdjointModel) :
    originalNativeVolume a b c = Matrix.det
      ![![(nativeHilbertEquiv a).fst,(nativeHilbertEquiv a).snd.re,(nativeHilbertEquiv a).snd.im],
        ![(nativeHilbertEquiv b).fst,(nativeHilbertEquiv b).snd.re,(nativeHilbertEquiv b).snd.im],
        ![(nativeHilbertEquiv c).fst,(nativeHilbertEquiv c).snd.re,(nativeHilbertEquiv c).snd.im]] := by
  simp [Matrix.det_fin_three,originalNativeVolume]
  <;> ring

theorem originalNative_bracket_volume (a b c : AdjointModel) :
    inner ℝ (actualModelBracket a b) c = 2*originalNativeVolume a b c := by
  rw [←nativeHilbertEquiv_inner,actualModelBracket_hilbert,originalHilbert_inner_coordinates]
  simp [bracketCoordinates,originalNativeVolume,Complex.mul_re,Complex.mul_im]
  <;> ring

/-- The lower056 root ordered pair has the opposite sign to upper(1,i).
Keeping this explicit prevents silently changing the original root convention. -/
theorem originalNativeVolume_lower_order :
    originalNativeVolume originalNativeH originalNativeUnitRoot
      (originalNativeJroot originalNativeUnitRoot) = -1 := by
  change originalNativeVolume originalNativeH (originalNativeLowerRoot 1)
    (originalNativeJroot (originalNativeLowerRoot 1)) = -1
  rw [originalNativeJroot_lower,mul_one]
  simp [originalNativeVolume,originalNativeH,originalNativeLowerRoot,
    lowerRoot,rootFlip,root,diagonal]

theorem originalNativeVolume_nonzero :
    ∃ a b c : AdjointModel, originalNativeVolume a b c ≠ 0 :=
  ⟨originalNativeH,originalNativeUnitRoot,originalNativeJroot originalNativeUnitRoot,
    by rw [originalNativeVolume_lower_order]; norm_num⟩

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (p : Completion.Surface d) (z : Model 4)
  (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
  (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)

include hz hx in
theorem actual_native_frame_volume (a b c : AdjointModel) :
    originalNativeVolume (actualLocalColourField S hS p z x a)
      (actualLocalColourField S hS p z x b) (actualLocalColourField S hS p z x c) =
    originalNativeVolume a b c := by
  have h := actual_native_frame_inner S hS p z hz
    (ContinuousLinearMap.id ℝ AdjointModel) x hx (actualModelBracket a b) c
  change inner ℝ (actualLocalColourField S hS p z x (actualModelBracket a b))
    (actualLocalColourField S hS p z x c) = inner ℝ (actualModelBracket a b) c at h
  rw [actual_native_frame_bracket S hS p z hz x hx,originalNative_bracket_volume,
    originalNative_bracket_volume] at h
  linarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNativeVolume_det
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNativeVolume_lower_order
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actual_native_frame_volume
