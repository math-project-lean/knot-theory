import P053RetainedPacketLaws
import P026GG28DeckLinear

/-! The actual retained cyclic deck orbit supplies local deck uniqueness
through the full normal axis. Regular chart decks are the literal identity. -/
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
open P026GG28DeckLinear
namespace P053.RetainedPacket
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)

theorem original_rotation_eq (hn : 0 < n) (g : ZMod n) (z : Model 4) :
    originalNativeDeckLinear n g z =
      conjugatedDeck n (ContinuousLinearEquiv.refl ℝ (Model 4)) g z := by
  letI : NeZero n := ⟨hn.ne'⟩
  change originalNativeDeckLinear n g z = deckCoordinates n (g.val : ℤ) z
  have hk : ((g.val : ℤ) : ZMod n) = g := by simp
  simpa only [hk] using originalNativeDeckLinear_intCast n (g.val : ℤ) z

theorem chart_selfLift_local (i : OriginalNativeChart S) (U : Set (Model 4))
    (hU : IsOpen U) (f : Model 4 → Model 4) (hf : ContDiffOn ℝ ∞ f U)
    (hsource : U ⊆ originalNativeDomain S i)
    (htarget : MapsTo f U (originalNativeDomain S i))
    (hbase : ∀ z ∈ U, originalNativeProjection S i (f z) = originalNativeProjection S i z)
    (z : Model 4) (hz : z ∈ U) :
    ∃ g : ZMod (originalNativeOrder S i), f =ᶠ[𝓝 z] originalNativeDeck S i g := by
  cases i with
  | inl p =>
      have ho : ∀ w ∈ U, ∃ g : ZMod n,
          f w = conjugatedDeck n (ContinuousLinearEquiv.refl ℝ (Model 4)) g w := by
        intro w hw
        obtain ⟨g,hg⟩ := (originalNativeProjection_fibres S (.inl p) w (f w)
          (hsource hw) (htarget hw)).mp (hbase w hw).symm
        exact ⟨g,hg.symm.trans (original_rotation_eq (S.atlas.charts p).positive_order g w)⟩
      obtain ⟨g,hg⟩ := original_rotation_branch_locality n (S.atlas.charts p).positive_order
        (ContinuousLinearEquiv.refl ℝ (Model 4)) U hU f hf ho z hz
      refine ⟨g, hg.trans ?_⟩
      filter_upwards [] with w
      exact (original_rotation_eq (S.atlas.charts p).positive_order g w).symm
  | inr a =>
      refine ⟨0,?_⟩
      filter_upwards [hU.mem_nhds hz] with w hw
      obtain ⟨g,hg⟩ := (originalNativeProjection_fibres S (.inr a) w (f w)
        (hsource hw) (htarget hw)).mp (hbase w hw).symm
      exact hg.symm

#print axioms original_rotation_eq
#print axioms chart_selfLift_local
end P053.RetainedPacket
