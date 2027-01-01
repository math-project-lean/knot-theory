import GG06Finite809Spine
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u v
/-- Generic packaging only: the actual geometry constructor supplies the finite
presentation of the literal original family at its single given beta. -/
structure NativeBetaFinite809Presentation {X:Type u} [TopologicalSpace X] {ι:Type v}
 (family:ℝ→ι→Native949ChartData X) (width:ℝ) where
 beta:ℝ
 beta_pos:0<beta
 beta_lt_width:beta<width
 finite:NativeFinite809Presentation (family beta)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
