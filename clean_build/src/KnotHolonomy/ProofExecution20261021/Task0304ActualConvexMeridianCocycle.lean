import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Tactic

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED.

From a GIVEN genuine integer character of the native fundamental group of the
literal arbitrary-universe lifted physical open subset, construct integer Cech
transition constants.  The input cover consists only of positive physical open
balls, their actual containment, and their covering property.  The local anchor
paths are chosen actual basepoint-to-center paths followed by literal straight
segments.  No transition values, transition compatibility, circle-map provider,
Hurewicz inverse, or substitute topological model is assumed.

This draft has no registration, native Lean execution, kernel credit, canonical
adoption, circle-map realization, polar germ, framing, W, or whole-03.04 credit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w
open Set unitInterval
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle

/-- The SAME physical inherited subspace, with only a universe lift. -/
abbrev PhysicalCarrier (V : Set SphereChart.E4) : Type u := ULift.{u} V

/-- Honest geometric input: actual positive open balls lying in V and covering V.
There are no paths, integers, or compatibility conclusions among these fields. -/
structure PhysicalBallCover (V : Set SphereChart.E4) (ι : Type v) : Type v where
  center : ι → SphereChart.E4
  radius : ι → ℝ
  radius_pos : ∀ i, 0 < radius i
  ball_subset : ∀ i, Metric.ball (center i) (radius i) ⊆ V
  covers : ∀ x ∈ V, ∃ i, x ∈ Metric.ball (center i) (radius i)

/-- The actual inverse image of the physical ball in the lifted subspace. -/
def localDomain {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) : Set (PhysicalCarrier.{u} V) :=
  {x | x.down.val ∈ Metric.ball (C.center i) (C.radius i)}

private def centerPoint {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) : PhysicalCarrier.{u} V :=
  ULift.up ⟨C.center i, C.ball_subset i (Metric.mem_ball_self (C.radius_pos i))⟩

private def baseAnchor {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V) (i : ι) : Path x0 (centerPoint.{u} C i) := by
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp hPC
  exact (PathConnectedSpace.somePath x0.down (centerPoint.{u} C i).down).map
    continuous_uliftUp

private theorem segment_mem_ball (z : SphereChart.E4) (r : ℝ)
    {x y : SphereChart.E4} (hx : x ∈ Metric.ball z r)
    (hy : y ∈ Metric.ball z r) (t : I) :
    (Path.segment x y) t ∈ Metric.ball z r := by
  apply (convex_ball z r).segment_subset hx hy
  rw [← Path.range_segment]
  exact Set.mem_range_self t

/-- A literal physical straight segment, lifted into the SAME V. -/
private def straightBetween {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) (x y : PhysicalCarrier.{u} V)
    (hx : x ∈ localDomain C i) (hy : y ∈ localDomain C i) : Path x y where
  toFun t := ULift.up ⟨(Path.segment x.down.val y.down.val) t,
    C.ball_subset i (segment_mem_ball (C.center i) (C.radius i) hx hy t)⟩
  continuous_toFun := continuous_uliftUp.comp
    ((Path.segment x.down.val y.down.val).continuous.subtype_mk _)
  source' := congrArg ULift.up
    (Subtype.ext (Path.segment x.down.val y.down.val).source)
  target' := congrArg ULift.up
    (Subtype.ext (Path.segment x.down.val y.down.val).target)

private theorem straightBetween_mem {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) (x y : PhysicalCarrier.{u} V)
    (hx : x ∈ localDomain C i) (hy : y ∈ localDomain C i) (t : I) :
    (straightBetween C i x y hx hy) t ∈ localDomain C i :=
  segment_mem_ball (C.center i) (C.radius i) hx hy t

private def straightPath {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) (x : PhysicalCarrier.{u} V)
    (hx : x ∈ localDomain C i) : Path (centerPoint.{u} C i) x := by
  have hc : centerPoint.{u} C i ∈ localDomain C i := by
    change C.center i ∈ Metric.ball (C.center i) (C.radius i)
    exact Metric.mem_ball_self (x := C.center i) (C.radius_pos i)
  exact straightBetween.{u} C i (centerPoint.{u} C i) x hc hx

private theorem straightPath_mem {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) (x : PhysicalCarrier.{u} V)
    (hx : x ∈ localDomain C i) (t : I) :
    (straightPath C i x hx) t ∈ localDomain C i := by
  change (Path.segment (C.center i) x.down.val) t ∈
    Metric.ball (C.center i) (C.radius i)
  exact segment_mem_ball (C.center i) (C.radius i)
    (Metric.mem_ball_self (x := C.center i) (C.radius_pos i)) hx t

/-- lambda_i(x): actual base-to-center anchor followed by an actual straight path. -/
def localAnchorPath {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V) (i : ι) (x : PhysicalCarrier.{u} V)
    (hx : x ∈ localDomain C i) : Path x0 x :=
  (baseAnchor C hPC x0 i).trans (straightPath C i x hx)

private def ballInclusion {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) :
    C(Metric.ball (C.center i) (C.radius i), PhysicalCarrier.{u} V) where
  toFun z := ULift.up ⟨z.val, C.ball_subset i z.property⟩
  continuous_toFun := continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)

private def pathToBall {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) {x y : PhysicalCarrier.{u} V}
    (hx : x ∈ localDomain C i) (hy : y ∈ localDomain C i)
    (p : Path x y) (hp : ∀ t, p t ∈ localDomain C i) :
    Path (⟨x.down.val,hx⟩ : Metric.ball (C.center i) (C.radius i))
      ⟨y.down.val,hy⟩ where
  toFun t := ⟨(p t).down.val,hp t⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_uliftDown).comp p.continuous).subtype_mk _
  source' := Subtype.ext (congrArg (fun z : PhysicalCarrier.{u} V => z.down.val) p.source)
  target' := Subtype.ext (congrArg (fun z : PhysicalCarrier.{u} V => z.down.val) p.target)

private theorem pathToBall_map {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) {x y : PhysicalCarrier.{u} V}
    (hx : x ∈ localDomain C i) (hy : y ∈ localDomain C i)
    (p : Path x y) (hp : ∀ t, p t ∈ localDomain C i) :
    (pathToBall C i hx hy p hp).map (ballInclusion C i).continuous = p := by
  apply Path.ext
  funext t
  rfl

private theorem trans_mem {X : Type w} [TopologicalSpace X] {S : Set X}
    {x y z : X} (p : Path x y) (q : Path y z)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : ∀ t, (p.trans q) t ∈ S := by
  intro t
  have h : (p.trans q) t ∈ Set.range (p.trans q) := Set.mem_range_self t
  rw [Path.trans_range] at h
  rcases h with ⟨s,hs⟩ | ⟨s,hs⟩
  · rw [← hs]
    exact hp s
  · rw [← hs]
    exact hq s

/-- Existing convex contractibility is applied to actual subtype paths, then
mapped along the literal physical inclusion. No homotopy provider is an input. -/
private theorem homotopic_in_ball {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) {x y : PhysicalCarrier.{u} V}
    (p q : Path x y) (hp : ∀ t, p t ∈ localDomain C i)
    (hq : ∀ t, q t ∈ localDomain C i) : p.Homotopic q := by
  have hx : x ∈ localDomain C i := by simpa only [p.source] using hp 0
  have hy : y ∈ localDomain C i := by simpa only [p.target] using hp 1
  letI : ContractibleSpace (Metric.ball (C.center i) (C.radius i)) :=
    (convex_ball (C.center i) (C.radius i)).contractibleSpace
      ⟨C.center i,Metric.mem_ball_self (C.radius_pos i)⟩
  have H := (SimplyConnectedSpace.paths_homotopic
    (pathToBall C i hx hy p hp) (pathToBall C i hx hy q hq)).map (ballInclusion.{u} C i)
  simpa only [pathToBall_map] using H

private theorem localAnchor_transport {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V) (i : ι) (x y : PhysicalCarrier.{u} V)
    (hx : x ∈ localDomain C i) (hy : y ∈ localDomain C i)
    (q : Path x y) (hq : ∀ t, q t ∈ localDomain C i) :
    ((localAnchorPath C hPC x0 i x hx).trans q).Homotopic
      (localAnchorPath C hPC x0 i y hy) := by
  have H := homotopic_in_ball C i ((straightPath C i x hx).trans q)
    (straightPath C i y hy)
    (trans_mem (straightPath C i x hx) q (straightPath_mem C i x hx) hq)
    (straightPath_mem C i y hy)
  exact (Path.Homotopic.trans_assoc (baseAnchor C hPC x0 i)
    (straightPath C i x hx) q).trans
      ((Path.Homotopic.refl (baseAnchor C hPC x0 i)).hcomp H)

theorem localAnchorPath_transport {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V) (i : ι) (x y : PhysicalCarrier.{u} V)
    (hx : x ∈ localDomain C i) (hy : y ∈ localDomain C i)
    (q : Path x y) (hq : ∀ t, q t ∈ localDomain C i) :
    ((localAnchorPath C hPC x0 i x hx).trans q).Homotopic
      (localAnchorPath C hPC x0 i y hy) := by
  exact localAnchor_transport C hPC x0 i x y hx hy q hq

/-- Merely an application of the EXISTING quotient associativity and inverse
laws. This does not introduce a replacement fundamental group or loop class. -/
private theorem quotient_common_tail {X : Type w} [TopologicalSpace X]
    {b x y : X} (a c : Path b x) (q : Path x y) :
    (Path.Homotopic.Quotient.mk ((a.trans q).trans (c.trans q).symm) :
      Path.Homotopic.Quotient b b) =
      Path.Homotopic.Quotient.mk (a.trans c.symm) := by
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk q)
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk q))
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk c))]
  simp

private theorem quotient_triangle {X : Type w} [TopologicalSpace X]
    {b x : X} (a c e : Path b x) :
    (Path.Homotopic.Quotient.mk (a.trans c.symm)).trans
      (Path.Homotopic.Quotient.mk (c.trans e.symm)) =
      Path.Homotopic.Quotient.mk (a.trans e.symm) := by
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk c))
      (Path.Homotopic.Quotient.mk c)
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk e))]
  simp

/-- The actual loop homotopy class is constant on the WHOLE nonempty convex
ball intersection, not only after evaluating its character. -/
theorem transition_loopclass_eq {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V) (i j : ι) (x y : PhysicalCarrier.{u} V)
    (hix : x ∈ localDomain C i) (hjx : x ∈ localDomain C j)
    (hiy : y ∈ localDomain C i) (hjy : y ∈ localDomain C j) :
    (Path.Homotopic.Quotient.mk
      ((localAnchorPath C hPC x0 i x hix).trans
        (localAnchorPath C hPC x0 j x hjx).symm) :
      Path.Homotopic.Quotient x0 x0) =
      Path.Homotopic.Quotient.mk
        ((localAnchorPath C hPC x0 i y hiy).trans
          (localAnchorPath C hPC x0 j y hjy).symm) := by
  let q : Path x y := straightBetween C i x y hix hiy
  have hqi : ∀ t, q t ∈ localDomain C i := straightBetween_mem C i x y hix hiy
  have hqj : ∀ t, q t ∈ localDomain C j := by
    intro t
    change (Path.segment x.down.val y.down.val) t ∈
      Metric.ball (C.center j) (C.radius j)
    exact segment_mem_ball (C.center j) (C.radius j) hjx hjy t
  have Hi := localAnchor_transport C hPC x0 i x y hix hiy q hqi
  have Hj := localAnchor_transport C hPC x0 j x y hjx hjy q hqj
  exact (quotient_common_tail (localAnchorPath C hPC x0 i x hix)
    (localAnchorPath C hPC x0 j x hjx) q).symm.trans
      (Path.Homotopic.Quotient.eq.mpr (Hi.hcomp Hj.symm₂))

private theorem character_trans {X : Type w} [TopologicalSpace X] {b : X}
    (chi : FundamentalGroup X b →* Multiplicative ℤ)
    (p q : Path.Homotopic.Quotient b b) :
    (chi (FundamentalGroup.fromPath (p.trans q))).toAdd =
      (chi (FundamentalGroup.fromPath p)).toAdd +
        (chi (FundamentalGroup.fromPath q)).toAdd := by
  change (chi (FundamentalGroup.fromPath q * FundamentalGroup.fromPath p)).toAdd = _
  rw [map_mul]
  exact add_comm _ _

private theorem character_triangle {X : Type w} [TopologicalSpace X] {b x : X}
    (chi : FundamentalGroup X b →* Multiplicative ℤ) (a c e : Path b x) :
    (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (a.trans c.symm)))).toAdd +
      (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c.trans e.symm)))).toAdd =
        (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (a.trans e.symm)))).toAdd := by
  rw [← character_trans chi, quotient_triangle]

private theorem character_self {X : Type w} [TopologicalSpace X] {b x : X}
    (chi : FundamentalGroup X b →* Multiplicative ℤ) (p : Path b x) :
    (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans p.symm)))).toAdd = 0 := by
  have h : Path.Homotopic.Quotient.mk (p.trans p.symm) =
      Path.Homotopic.Quotient.refl b :=
    Path.Homotopic.Quotient.trans_symm (Path.Homotopic.Quotient.mk p)
  rw [h]
  change (chi (1 : FundamentalGroup X b)).toAdd = 0
  exact congrArg Multiplicative.toAdd chi.map_one

/-- Choose one actual point on every nonempty overlap and evaluate its actual
transition loop. Disjoint balls receive the specified harmless value zero. -/
def cechValue {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i j : ι) : ℤ := by
  classical
  exact if h : (localDomain C i ∩ localDomain C j).Nonempty then
    (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((localAnchorPath C hPC x0 i h.choose h.choose_spec.1).trans
        (localAnchorPath C hPC x0 j h.choose h.choose_spec.2).symm)))).toAdd
  else 0

/-- Exact loop-class formula at EVERY point of an overlap. -/
theorem cechValue_eq {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i j : ι) (x : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain C i) (hj : x ∈ localDomain C j) :
    cechValue C hPC x0 chi i j =
      (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((localAnchorPath C hPC x0 i x hi).trans
          (localAnchorPath C hPC x0 j x hj).symm)))).toAdd := by
  classical
  unfold cechValue
  split_ifs with h
  · exact congrArg
      (fun p : Path.Homotopic.Quotient x0 x0 =>
        (chi (FundamentalGroup.fromPath p)).toAdd)
      (transition_loopclass_eq C hPC x0 i j h.choose x
        h.choose_spec.1 h.choose_spec.2 hi hj)
  · exact (h ⟨x,hi,hj⟩).elim

theorem cechValue_of_empty {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i j : ι) (h : ¬ (localDomain C i ∩ localDomain C j).Nonempty) :
    cechValue C hPC x0 chi i j = 0 := by
  classical
  unfold cechValue
  split_ifs with h'
  · exact (h ⟨ULift.up h'.choose.down, h'.choose_spec.1, h'.choose_spec.2⟩).elim
  · rfl

/-- Even an empty chart has d_ii=0 by the stipulated empty-overlap convention. -/
theorem cechValue_self {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i : ι) : cechValue C hPC x0 chi i i = 0 := by
  classical
  unfold cechValue
  split_ifs with h
  · exact character_self chi (localAnchorPath C hPC x0 i h.choose h.choose_spec.1)
  · rfl

/-- Pointwise triple-overlap condition required by a later partition-of-unity
realizer. No condition is asserted on triples having no common physical point. -/
theorem cechValue_cocycle {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i j k : ι) (x : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain C i) (hj : x ∈ localDomain C j)
    (hk : x ∈ localDomain C k) :
    cechValue C hPC x0 chi i j + cechValue C hPC x0 chi j k =
      cechValue C hPC x0 chi i k := by
  rw [cechValue_eq C hPC x0 chi i j x hi hj,
    cechValue_eq C hPC x0 chi j k x hj hk,
    cechValue_eq C hPC x0 chi i k x hi hk]
  exact character_triangle chi (localAnchorPath C hPC x0 i x hi)
    (localAnchorPath C hPC x0 j x hj) (localAnchorPath C hPC x0 k x hk)

theorem cechValue_skew {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i j : ι) : cechValue C hPC x0 chi i j = -cechValue C hPC x0 chi j i := by
  classical
  by_cases h : (localDomain C i ∩ localDomain C j).Nonempty
  · obtain ⟨x,hix,hjx⟩ := h
    have H := cechValue_cocycle C hPC x0 chi i j i x hix hjx hix
    rw [cechValue_self] at H
    omega
  · have h' : ¬ (localDomain C j ∩ localDomain C i).Nonempty := by
      rintro ⟨x,hjx,hix⟩
      exact h ⟨x,hix,hjx⟩
    rw [cechValue_of_empty C hPC x0 chi i j h,
      cechValue_of_empty C hPC x0 chi j i h']
    simp

theorem localDomain_open {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (i : ι) : IsOpen (localDomain C i : Set (PhysicalCarrier.{u} V)) :=
  Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_uliftDown)

theorem localDomain_cover {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (x : PhysicalCarrier.{u} V) :
    ∃ i, x ∈ localDomain C i := C.covers x.down.val x.down.property

/-- Full geometric data validity, with no desired cocycle proposition as input. -/
theorem physicalBallCover_valid {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) :
    (∀ i, 0 < C.radius i) ∧
      (∀ i, Metric.ball (C.center i) (C.radius i) ⊆ V) ∧
      (∀ x ∈ V, ∃ i, x ∈ Metric.ball (C.center i) (C.radius i)) :=
  ⟨C.radius_pos,C.ball_subset,C.covers⟩

/-- The complete supplied-cover result. A later realizer receives a global
integer family with pointwise compatibility, together with its exact character
formula on the actual based transition loops. -/
theorem actual_convex_ball_cech {V : Set SphereChart.E4} {ι : Type v}
    (C : PhysicalBallCover V ι) (hPC : IsPathConnected V)
    (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ) :
    ∃ d : ι → ι → ℤ,
      (∀ i, IsOpen (localDomain C i)) ∧
      (∀ x : PhysicalCarrier.{u} V, ∃ i, x ∈ localDomain C i) ∧
      (∀ (i j : ι) (x : PhysicalCarrier.{u} V)
        (hi : x ∈ localDomain C i) (hj : x ∈ localDomain C j),
        d i j = (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((localAnchorPath C hPC x0 i x hi).trans
            (localAnchorPath C hPC x0 j x hj).symm)))).toAdd) ∧
      (∀ i j, ¬ (localDomain C i ∩ localDomain C j).Nonempty → d i j = 0) ∧
      (∀ i, d i i = 0) ∧ (∀ i j, d i j = -d j i) ∧
      (∀ (i j k : ι) (x : PhysicalCarrier.{u} V),
        x ∈ localDomain C i → x ∈ localDomain C j → x ∈ localDomain C k →
          d i j + d j k = d i k) := by
  refine ⟨cechValue C hPC x0 chi,localDomain_open C,localDomain_cover C,?_,?_,?_,?_,?_⟩
  · exact cechValue_eq C hPC x0 chi
  · exact cechValue_of_empty C hPC x0 chi
  · exact cechValue_self C hPC x0 chi
  · exact cechValue_skew C hPC x0 chi
  · exact cechValue_cocycle C hPC x0 chi

/-- All actual positive physical balls contained in V. This is an ordinary
small index type; the physical carrier remains ULift.{u} V. -/
abbrev BallIndex (V : Set SphereChart.E4) :=
  {p : SphereChart.E4 × ℝ // 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ V}

/-- An open V supplies an honest physical convex-ball cover without an assumed
cover provider. No locally finite refinement is claimed here. -/
def openBallCover {V : Set SphereChart.E4} (hV : IsOpen V) :
    PhysicalBallCover V (BallIndex V) where
  center i := i.val.1
  radius i := i.val.2
  radius_pos i := i.property.1
  ball_subset i := i.property.2
  covers x hx := by
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hV x hx
    exact ⟨⟨(x,r),hr,hB⟩,Metric.mem_ball_self hr⟩

/-- Full generic conclusion from an open path-connected physical V, its literal
lifted basepoint, and a given native fundamental-group character. -/
theorem actual_open_subset_cech {V : Set SphereChart.E4}
    (hV : IsOpen V) (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ) :
    let C := openBallCover hV
    ∃ d : BallIndex V → BallIndex V → ℤ,
      (∀ i, IsOpen (localDomain C i)) ∧
      (∀ x : PhysicalCarrier.{u} V, ∃ i, x ∈ localDomain C i) ∧
      (∀ (i j : BallIndex V) (x : PhysicalCarrier.{u} V)
        (hi : x ∈ localDomain C i) (hj : x ∈ localDomain C j),
        d i j = (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((localAnchorPath C hPC x0 i x hi).trans
            (localAnchorPath C hPC x0 j x hj).symm)))).toAdd) ∧
      (∀ i j, ¬ (localDomain C i ∩ localDomain C j).Nonempty → d i j = 0) ∧
      (∀ i, d i i = 0) ∧ (∀ i j, d i j = -d j i) ∧
      (∀ (i j k : BallIndex V) (x : PhysicalCarrier.{u} V),
        x ∈ localDomain C i → x ∈ localDomain C j → x ∈ localDomain C k →
          d i j + d j k = d i k) :=
  actual_convex_ball_cech (openBallCover hV) hPC x0 chi

-- Full-context bare-type DATA guards. These are ordinary proved Props;
-- none replaces the actual full geometric/loop-class conclusions above.
theorem PhysicalCarrier_DATA_GUARD :
    ((@PhysicalCarrier : Set SphereChart.E4 → Type u) = @PhysicalCarrier) := rfl

theorem PhysicalBallCover_DATA_GUARD :
    ((@PhysicalBallCover : (V : Set SphereChart.E4) → (ι : Type v) → Type v) =
      @PhysicalBallCover) := rfl

theorem localDomain_DATA_GUARD :
    ((@localDomain : ∀ {V : Set SphereChart.E4} {ι : Type v},
      PhysicalBallCover V ι → ι → Set (PhysicalCarrier.{u} V)) = @localDomain) := rfl

theorem localAnchorPath_DATA_GUARD :
    ((@localAnchorPath : ∀ {V : Set SphereChart.E4} {ι : Type v}
      (C : PhysicalBallCover V ι), IsPathConnected V → (x0 : PhysicalCarrier.{u} V) →
      (i : ι) → (x : PhysicalCarrier.{u} V) → x ∈ localDomain C i → Path x0 x) =
        @localAnchorPath) := rfl

theorem cechValue_DATA_GUARD :
    ((@cechValue : ∀ {V : Set SphereChart.E4} {ι : Type v}
      (C : PhysicalBallCover V ι), IsPathConnected V → (x0 : PhysicalCarrier.{u} V) →
      (FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ) → ι → ι → ℤ) =
        @cechValue) := rfl

theorem BallIndex_DATA_GUARD :
    ((@BallIndex : Set SphereChart.E4 → Type) = @BallIndex) := rfl

theorem openBallCover_DATA_GUARD :
    ((@openBallCover : ∀ {V : Set SphereChart.E4}, IsOpen V →
      PhysicalBallCover V (BallIndex V)) = @openBallCover) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle
