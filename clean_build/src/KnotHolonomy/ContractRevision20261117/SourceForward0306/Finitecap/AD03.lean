import AD031023PacketV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023
/-- C0306-259. Chain-dependent eventual subdivision and literal admissible
small cycle/filling witnesses for the same accepted AD02 operators. -/
structure AD03Data (D : SC20Data) (C : AD01Data D) (B : AD02Data D C) : Prop where
  native : ∀ {Y : Type} [TopologicalSpace Y] (A : NativeAtlasData Y),
    SmallApproximationPacket (nativeSingular A) (native_affine_closed D C A) (B.native A)
  smooth : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y],
    SmallApproximationPacket (smoothSingularSubcomplex (Y:=Y) I)
      (smooth_affine_closed (Y:=Y) I D C) (B.smooth (Y:=Y) I)
namespace AD03Data

theorem ofActual (D : SC20Data) (C : AD01Data D) (B : AD02Data D C) : AD03Data D C B where
  native := by
    intro Y _ A
    exact smallApproximationPacket _ _ (B.native A)
  smooth := by
    intro E _ _ H _ I Y _ _
    exact smallApproximationPacket _ _ (B.smooth (Y:=Y) I)

theorem actual : AD03Data SC20.actual AD01Data.actual AD02Data.actual :=
  ofActual SC20.actual AD01Data.actual AD02Data.actual
end AD03Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
