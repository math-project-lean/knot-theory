import GG06Canonical809Joint
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u v
/-- Finite selection of named genuine chart records; no geometry or cover is assumed
by the actual constructor, which supplies these fields from compactness. -/
structure NativeFinite809Presentation {X:Type u} [TopologicalSpace X]
 {ι:Type v} (family:ι→Native949ChartData X) where
 size:ℕ
 size_pos:0<size
 index:Fin size→ι
 covers:∀y:X,∃i:Fin size,∃v∈(family (index i)).domain,(family (index i)).projection v=y
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
