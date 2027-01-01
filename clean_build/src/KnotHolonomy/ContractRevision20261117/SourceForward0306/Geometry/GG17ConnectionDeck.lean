import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17RootCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)

theorem actualDeck_offAxis (k : ℤ) (z : Model 4)
    (hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    deckCoordinates nu k z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart := by
  refine ⟨(S.atlas.charts p).deck_source k z hz.1,?_⟩
  rw [(S.atlas.charts p).deck_base k z hz.1]
  exact hz.2

def actualDeckPoint (k : ℤ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart :=
  ⟨deckCoordinates nu k z.val,actualDeck_offAxis S p k z.val z.property⟩

theorem actualDeckPoint_base (k : ℤ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    coverPoint nu (S.atlas.charts p).chart (actualDeckPoint S p k z) =
      coverPoint nu (S.atlas.charts p).chart z := by
  apply Subtype.ext
  exact (S.atlas.charts p).deck_base k z.val z.property.1

/-- The literal original section lift transforms by the original isotropy,
using actual deck fibre compatibility and actual equal basepoints. -/
theorem actual_localLift_deck (k : ℤ) (T : Section S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    localLift S.bundle (S.atlas.charts p) T (deckCoordinates nu k z.val) =
      (S.atlas.charts p).isotropy k (localLift S.bundle (S.atlas.charts p) T z.val) := by
  let w := actualDeckPoint S p k z
  have hb := actualDeckPoint_base S p k z
  have hf := (S.atlas.charts p).deck_fibers k z w rfl hb
    (T (coverPoint nu (S.atlas.charts p).chart z))
  have castT {x y : Complement S.completion} (h : y = x) :
      h.symm ▸ T x = T y := by cases h; rfl
  rw [castT hb] at hf
  simpa only [w,actualDeckPoint,localLift,dif_pos z.property,dif_pos (actualDeck_offAxis S p k z.val z.property)] using hf

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck.actualDeck_offAxis
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck.actualDeckPoint_base
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck.actual_localLift_deck
