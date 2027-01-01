import P053RetainedPacketLaws

/-! The original physical adjoint transition is determined by the coordinate
arrow germ. Equality on the original complement extends across the retained
axis by the original full-chart density theorem. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
namespace P053.RetainedPacket
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)

local instance germColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance germColourSpace : NormedSpace ℝ AdjointModel := inferInstance

theorem arrow_colour_germ (F G : OriginalNativeArrow S)
    (hs : F.sourceChart = G.sourceChart) (ht : F.targetChart = G.targetChart)
    (x : Model 4) (hxF : x ∈ F.change.source) (hxG : x ∈ G.change.source)
    (he : (F.change : Model 4 → Model 4) =ᶠ[𝓝 x] G.change) :
    (F.linear x).toContinuousLinearEquiv.toContinuousLinearMap =
      (G.linear x).toContinuousLinearEquiv.toContinuousLinearMap := by
  rcases F with ⟨i,j,P,hPs,hPt,hP,hPi,hPb,L,hL,hLi,hT⟩
  rcases G with ⟨i',j',Q,hQs,hQt,hQ,hQi,hQb,N,hN,hNi,hU⟩
  dsimp only at hs ht hxF hxG he ⊢
  subst i'
  subst j'
  obtain ⟨W,hW,hoW,hxW⟩ := mem_nhds_iff.mp he
  let U : Set (Model 4) := W ∩ P.source ∩ Q.source
  have ho : IsOpen U := (hoW.inter P.open_source).inter Q.open_source
  have hsub : U ⊆ originalNativeDomain S i := fun y hy => hPs hy.1.2
  have hLP : ContinuousOn (fun y => (L y).toContinuousLinearEquiv.toContinuousLinearMap) U :=
    hL.continuousOn.mono (fun _ hy => hy.1.2)
  have hNQ : ContinuousOn (fun y => (N y).toContinuousLinearEquiv.toContinuousLinearMap) U :=
    hN.continuousOn.mono (fun _ hy => hy.2)
  apply originalNativeOpenSource_eqOn_of_offAxis S i ho hsub hLP hNQ _ ⟨⟨hxW,hxF⟩,hxG⟩
  intro y hy
  let z : OriginalNativeOffAxis S i := ⟨y,hy.2⟩
  let w : OriginalNativeOffAxis S j := ⟨P y, hPt (P.map_source hy.1.1.2), by
    rw [hPb y hy.1.1.2]
    exact hy.2.2⟩
  have hb : originalNativePoint S j w = originalNativePoint S i z :=
    Subtype.ext (hPb y hy.1.1.2)
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨T,rfl⟩ := (originalNativeFrame S i z).surjective v
  exact (hT z w hy.1.1.2 rfl hb T).trans
    (hU z w hy.1.2 (hW hy.1.1.1) hb T).symm

#print axioms arrow_colour_germ
end P053.RetainedPacket
