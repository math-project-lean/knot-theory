import KnotHolonomy.Dots.Development.FlatCorrespondence.PathRepresentation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Representation frames on genuine simply connected open sets

Frames are built from actual paths inside each open subtype. Their transition
loops are proved locally constant by simple connectivity and actual overlap
paths; local constancy is not an assumed transition certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Set Topology Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] {b : X}

/-- The native fundamental-groupoid functor sends actual concatenation to concatenation. -/
theorem pathClass_map_trans {Y : Type*} [TopologicalSpace Y] (f : C(X, Y))
    {x y z : X} (γ : Path.Homotopic.Quotient x y) (η : Path.Homotopic.Quotient y z) :
    (γ.trans η).map f = (γ.map f).trans (η.map f) :=
  (FundamentalGroupoid.map f).map_comp γ η

/-- A genuine local frame built from a path to a center and paths inside the set. -/
def localPathFrame (p : (x : X) → Path.Homotopic.Quotient b x)
    {U : Set X} (hU : IsSimplyConnected U) (x : U) : Path.Homotopic.Quotient b x.val := by
  letI : SimplyConnectedSpace U := hU
  let c : U := ⟨hU.nonempty.choose, hU.nonempty.choose_spec⟩
  exact (p c.val).trans (Path.Homotopic.Quotient.map
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath c x))
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))

/-- Append any actual path contained in the simply connected set; its local frame
is then forced by homotopy uniqueness inside that set. -/
theorem localPathFrame_append (p : (x : X) → Path.Homotopic.Quotient b x)
    {U : Set X} (hU : IsSimplyConnected U) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (γ : Path x y) (hγ : ∀ t, γ t ∈ U) :
    localPathFrame p hU ⟨y, hy⟩ = (localPathFrame p hU ⟨x, hx⟩).trans ⟦γ⟧ := by
  let : SimplyConnectedSpace U := hU
  let c : U := ⟨hU.nonempty.choose, hU.nonempty.choose_spec⟩
  let δ : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ := {
    toFun t := ⟨γ t, hγ t⟩
    continuous_toFun := γ.continuous.subtype_mk _
    source' := Subtype.ext γ.source
    target' := Subtype.ext γ.target }
  have h : Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath c ⟨y, hy⟩) =
      Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath c ⟨x, hx⟩))
      (Path.Homotopic.Quotient.mk δ) :=
    @Subsingleton.elim (Path.Homotopic.Quotient c ⟨y, hy⟩) inferInstance _ _
  change (p c.val).trans (Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath c ⟨y, hy⟩))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))) =
    ((p c.val).trans (Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath c ⟨x, hx⟩))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))).trans ⟦γ⟧
  rw [h, pathClass_map_trans, ← Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- Totalize only the set-theoretic frame. Values off U play no part in its local atlas. -/
def localFrameAt (p : (x : X) → Path.Homotopic.Quotient b x)
    {U : Set X} (hU : IsSimplyConnected U) (x : X) : Path.Homotopic.Quotient b x := by
  classical
  exact if hx : x ∈ U then localPathFrame p hU ⟨x, hx⟩ else p x

@[simp] theorem localFrameAt_of_mem (p : (x : X) → Path.Homotopic.Quotient b x)
    {U : Set X} (hU : IsSimplyConnected U) {x : X} (hx : x ∈ U) :
    localFrameAt p hU x = localPathFrame p hU ⟨x, hx⟩ := by
  simp [localFrameAt, hx]

/-- Reversing a native path-class concatenation uses the native groupoid inverse. -/
theorem pathClass_symm_trans {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (η : Path.Homotopic.Quotient y z) : (γ.trans η).symm = η.symm.trans γ.symm :=
  by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
    induction η using Path.Homotopic.Quotient.ind with | mk η =>
    exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm γ η)

/-- Frame transitions do not change along actual paths inside an overlap. -/
theorem frameChangeLoop_eq_of_joinedIn
    (p : (x : X) → Path.Homotopic.Quotient b x) {U V : Set X}
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V) {x y : X}
    (hxy : JoinedIn (U ∩ V) x y) :
    frameChangeLoop (localFrameAt p hU y) (localFrameAt p hV y) =
      frameChangeLoop (localFrameAt p hU x) (localFrameAt p hV x) := by
  rcases hxy with ⟨γ, hγ⟩
  have hx : x ∈ U ∩ V := by simpa using hγ 0
  have hy : y ∈ U ∩ V := by simpa using hγ 1
  rw [localFrameAt_of_mem p hU hy.1, localFrameAt_of_mem p hV hy.2,
    localFrameAt_of_mem p hU hx.1, localFrameAt_of_mem p hV hx.2,
    localPathFrame_append p hU hx.1 hy.1 γ (fun t => (hγ t).1),
    localPathFrame_append p hV hx.2 hy.2 γ (fun t => (hγ t).2)]
  unfold frameChangeLoop
  rw [pathClass_symm_trans, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (⟦γ⟧ : Path.Homotopic.Quotient x y) (Path.Homotopic.Quotient.symm ⟦γ⟧),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The overlap transition is constant on an actual neighborhood in the base. -/
theorem frameChangeLoop_eventually_eq [LocallyPathConnectedSpace X]
    (p : (x : X) → Path.Homotopic.Quotient b x) {U V : Set X}
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hoU : IsOpen U) (hoV : IsOpen V) {x : X} (hx : x ∈ U ∩ V) :
    ∀ᶠ y in 𝓝 x,
      frameChangeLoop (localFrameAt p hU y) (localFrameAt p hV y) =
        frameChangeLoop (localFrameAt p hU x) (localFrameAt p hV x) := by
  have hnh : pathComponentIn (U ∩ V) x ∈ 𝓝 x :=
    ((hoU.inter hoV).pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)
  filter_upwards [hnh] with y hy
  exact frameChangeLoop_eq_of_joinedIn p hU hV hy

/-- Local constancy is derived from actual open overlap path components. -/
theorem frameChangeLoop_locallyConstant [LocallyPathConnectedSpace X]
    (p : (x : X) → Path.Homotopic.Quotient b x) {U V : Set X}
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hoU : IsOpen U) (hoV : IsOpen V) :
    IsLocallyConstant (fun x : ↥(U ∩ V) =>
      frameChangeLoop (localFrameAt p hU x.val) (localFrameAt p hV x.val)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hnh : pathComponentIn (U ∩ V) x.val ∈ 𝓝 x.val :=
    ((hoU.inter hoV).pathComponentIn x.val).mem_nhds (mem_pathComponentIn_self x.property)
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hnh] with y hy
  exact frameChangeLoop_eq_of_joinedIn p hU hV hy

end KnotHolonomy.Dots.Development.FlatCorrespondence
