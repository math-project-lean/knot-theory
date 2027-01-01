import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15ColourNorm

/- GG16 actual local metric-frame production prefix. SAME original model,
metric and constructed sequential transport; Lie/orientation/root compatibility
and the original strict-tail all-direction parallel binding are separate
unfinished fields. This is not a GG16Data completion record. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
local instance : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (p : Completion.Surface d) (z : Model 4)

def actualLocalColourField : Model 4 → ActualModelEnd :=
  fun x => nativeFourCoordinateFrame S hS p z (x,ContinuousLinearMap.id ℝ AdjointModel)

def actualLocalColourFrame
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := nativeReferenceColourEquiv S hS p z hz x hx

theorem actualLocalColourFrame_apply
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (a : AdjointModel) :
    actualLocalColourFrame S hS p z hz x hx a = actualLocalColourField S hS p z x a := rfl

theorem actualLocalColourField_smooth
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) :
    ContDiffOn ℝ ∞ (actualLocalColourField S hS p z)
      (fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) := by
  let D := GG14Data.ofActual S hS p z hz
  have hm : ContDiff ℝ ∞ (fun x : Model 4 => (x,ContinuousLinearMap.id ℝ AdjointModel)) :=
    contDiff_id.prodMk contDiff_const
  have h := D.native_smooth.comp hm.contDiffOn
    (show MapsTo (fun x : Model 4 => (x,ContinuousLinearMap.id ℝ AdjointModel))
      (fixedNativeBox z D.clockRadius) (fixedNativeBox z D.clockRadius ×ˢ (Set.univ : Set ActualModelEnd))
      from fun _ hx => ⟨hx,Set.mem_univ _⟩)
  exact h

/-- The isometric inverse is the actually produced backwards ODE transport,
not a new chosen inverse or new norm. -/
theorem actualLocalColourFrame_inverse
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (a : AdjointModel) :
    (actualLocalColourFrame S hS p z hz x hx).symm a =
      nativeBackwardFourCoordinateFrame S hS p z x (ContinuousLinearEquiv.refl ℝ AdjointModel) a := by
  apply (actualLocalColourFrame S hS p z hz x hx).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actualLocalColourFrame_apply]
  have h := (GG14Data.ofActual S hS p z hz).native_backwards x hx
    (ContinuousLinearEquiv.refl ℝ AdjointModel)
  have he := congrArg (fun L : ActualModelEnd => L a) h.2
  exact he.symm

/-- Original orthogonal Cartan/root-plane membership is transported in the
SAME metric. The distinguished H/root input is bound in the later actual
root-dictionary component, not replaced by a newly normalized fibre. -/
theorem actualLocalColourFrame_orthogonal_iff
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (a H0 : AdjointModel) :
    inner ℝ (actualLocalColourFrame S hS p z hz x hx a)
      (actualLocalColourFrame S hS p z hz x hx H0) = 0 ↔ inner ℝ a H0 = 0 := by
  rw [(actualLocalColourFrame S hS p z hz x hx).inner_map_map]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualLocalColourField_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualLocalColourFrame_inverse
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualLocalColourFrame_orthogonal_iff
