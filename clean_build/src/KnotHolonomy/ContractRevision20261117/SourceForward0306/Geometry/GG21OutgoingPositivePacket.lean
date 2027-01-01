import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SmallMeridian
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingPositivePacket
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open GG13 GG14 GG15Transport GG17 GG21PositiveAxisPoint GG21OutgoingEndDomain GG21SmallMeridian
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

theorem exists_actual_outgoing_positive_packet (anchor : Circle) :
    ∃ D : GG17Data S hS hAb (positiveAxisSurface (d:=d) anchor) (positiveAxisPoint S anchor)
      (positiveAxisPoint_strictTail S anchor) (positiveAxisPoint_normal_zero S anchor),
      ∀t : ℝ, (D.physicalPath t).val ∈ actualEndOpen S.completion true ∧
        1 < actualAttachedTime d (D.physicalPath t).val := by
  obtain ⟨δ,hδ,hsub⟩ := exists_positive_axis_outgoing_box S anchor
  let D0 := GG17Data.ofActual S hS hAb (positiveAxisSurface (d:=d) anchor)
    (positiveAxisPoint S anchor) (positiveAxisPoint_strictTail S anchor) (positiveAxisPoint_normal_zero S anchor)
  obtain ⟨D,hD0,hDδ,hDn⟩ := exists_actual_small_meridian D0 δ hδ
  refine ⟨D,fun t=>?_⟩
  have hb : D.lift t ∈ fixedNativeBox (positiveAxisPoint S anchor) D.radius :=
    actualPositiveNativeLift_stays_in_box nu (positiveAxisPoint S anchor)
      (positiveAxisPoint_normal_zero S anchor) D.radius_pos D.normal D.normal_bound t
  have he := hsub (D.lift t) (fixedNativeBox_mono _ hDδ hb)
  exact ⟨he.2,he.1.2⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingPositivePacket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingPositivePacket.exists_actual_outgoing_positive_packet
