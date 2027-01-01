import AD021015Packet
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD02Reentry1015
/-- C0306-258: original signed subdivision and support-preserving homotopy
on the same actual AD01 species, in every degree (hence through degree nine). -/
structure AD02Data (D : SC20Data) (C : AD01Data D) where
  native : ∀ {Y : Type} [TopologicalSpace Y] (A : NativeAtlasData Y),
    SubdivisionPacket (nativeSingular A) (native_affine_closed D C A)
  smooth : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y],
    SubdivisionPacket (smoothSingularSubcomplex (Y:=Y) I) (smooth_affine_closed (Y:=Y) I D C)
namespace AD02Data

def ofActual (D : SC20Data) (C : AD01Data D) : AD02Data D C where
  native := by
    intro Y _ A
    exact subdivisionPacket (nativeSingular A) (native_affine_closed D C A)
  smooth := by
    intro E _ _ H _ I Y _ _
    exact subdivisionPacket (smoothSingularSubcomplex (Y:=Y) I) (smooth_affine_closed (Y:=Y) I D C)

def actual : AD02Data SC20.actual AD01Data.actual := ofActual SC20.actual AD01Data.actual
end AD02Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
