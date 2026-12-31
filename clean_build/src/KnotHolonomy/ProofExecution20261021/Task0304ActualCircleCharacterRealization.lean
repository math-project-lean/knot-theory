import KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle
import KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Tactic

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED.

The SAME arbitrary-universe ULift of an actual open path-connected physical
subset V of E4 is used throughout. A given native fundamental-group character
produces the M284 actual convex-ball cocycle, the M285 actual weighted local
potentials and circle map, and the actual real covering lift of every literal
based loop. The endpoint displacement is compared to the character, with the
positive sign fixed by d_ij = chi(lambda_i lambda_j^-1) and a_i-a_j=d_ij.

The global comparison uses an actual finite open-cover subdivision, actual
subpaths and their existing relative endpoint homotopies, anchor transport in
the actual balls, and uniqueness for the actual R -> AddCircle 1 covering.
There is no circle map, desired winding identity, Hurewicz inverse, replacement
space, or desired monodromy provider among the inputs.

M284/M285 and this consumer are SOURCE ONLY. No registration, native execution,
kernel/adoption credit, complement-connectivity theorem, exact polar germ,
coherent framing, smoothing, W, Gauss, or whole-03.04 completion is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w
open Set unitInterval
open scoped BigOperators Topology
open KnotHolonomy.Unknotting
open KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCircleCharacterRealization

/-- The integer family is the actual M284 character evaluation, not supplied data. -/
def actualTransition {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ) :
    BallIndex V → BallIndex V → ℤ :=
  cechValue (openBallCover hV) hPC x0 chi

/-- The real local lifts are the actual M285 weighted sums for this same family. -/
def actualPotential {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
    (i : BallIndex V) : C(PhysicalCarrier.{u} V, ℝ) :=
  localPotential (PhysicalCarrier.{u} V) (BallIndex V) phi
    (actualTransition hV hPC x0 chi) i

/-- The actual globally glued quotient map obtained from those weighted sums. -/
def actualCircleMap {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
    (hsub : phi.IsSubordinate (localDomain (openBallCover hV))) :
    C(PhysicalCarrier.{u} V, AddCircle (1 : ℝ)) :=
  circleMap (PhysicalCarrier.{u} V) (BallIndex V)
    (localDomain (openBallCover hV)) (localDomain_open (openBallCover hV))
    (localDomain_cover (openBallCover hV)) (actualTransition hV hPC x0 chi)
    (cechValue_cocycle (openBallCover hV) hPC x0 chi) phi hsub

/-- The exact integer formula at every actual overlap point. -/
theorem actualTransition_loop_formula {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i j : BallIndex V) (x : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain (openBallCover hV) i)
    (hj : x ∈ localDomain (openBallCover hV) j) :
    actualTransition hV hPC x0 chi i j =
      (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((localAnchorPath (openBallCover hV) hPC x0 i x hi).trans
          (localAnchorPath (openBallCover hV) hPC x0 j x hj).symm)))).toAdd :=
  cechValue_eq (openBallCover hV) hPC x0 chi i j x hi hj

/-- No local real lift is chosen abstractly: this is the literal weighted sum. -/
theorem actualCircleMap_local_formula {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
    (hsub : phi.IsSubordinate (localDomain (openBallCover hV)))
    (i : BallIndex V) (x : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain (openBallCover hV) i) :
    actualCircleMap hV hPC x0 chi phi hsub x =
      (actualPotential hV hPC x0 chi phi i x : AddCircle (1 : ℝ)) :=
  circleMap_local_formula (PhysicalCarrier.{u} V) (BallIndex V)
    (localDomain (openBallCover hV)) (localDomain_open (openBallCover hV))
    (localDomain_cover (openBallCover hV)) (actualTransition hV hPC x0 chi)
    (cechValue_cocycle (openBallCover hV) hPC x0 chi) phi hsub i x hi

/-- Exact real transition, with the sign used in the endpoint calculation. -/
theorem actualPotential_sub {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
    (hsub : phi.IsSubordinate (localDomain (openBallCover hV)))
    (i j : BallIndex V) (x : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain (openBallCover hV) i)
    (hj : x ∈ localDomain (openBallCover hV) j) :
    actualPotential hV hPC x0 chi phi i x - actualPotential hV hPC x0 chi phi j x =
      (actualTransition hV hPC x0 chi i j : ℝ) :=
  localPotential_sub (PhysicalCarrier.{u} V) (BallIndex V)
    (localDomain (openBallCover hV)) (actualTransition hV hPC x0 chi)
    (cechValue_cocycle (openBallCover hV) hPC x0 chi) phi hsub i j x hi hj

private theorem labelledSubdivision {V : Set SphereChart.E4} (hV : IsOpen V)
    {x y : PhysicalCarrier.{u} V} (gamma : Path x y) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ N, ∀ n ≥ N, t n = 1) ∧
      ∃ label : ℕ → BallIndex V, ∀ n (s : I),
        gamma.subpath (t n) (t (n + 1)) s ∈ localDomain (openBallCover hV) (label n) := by
  classical
  let U : BallIndex V → Set I := fun i => gamma ⁻¹' localDomain (openBallCover hV) i
  have hopen : ∀ i, IsOpen (U i) :=
    fun i => (localDomain_open (openBallCover hV) i).preimage gamma.continuous
  have hcover : Set.univ ⊆ ⋃ i, U i := by
    intro s _
    obtain ⟨i, hi⟩ := localDomain_cover (openBallCover hV) (gamma s)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht0, htmono, ht1, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hopen hcover
  choose label hlabel using ht
  refine ⟨t, ht0, htmono, ht1, label, ?_⟩
  intro n s
  have hs : gamma.subpath (t n) (t (n + 1)) s ∈
      Set.range (gamma.subpath (t n) (t (n + 1))) := Set.mem_range_self s
  rw [Path.range_subpath_of_le gamma (t n) (t (n + 1)) (htmono n.le_succ)] at hs
  obtain ⟨r, hr, hrs⟩ := hs
  rw [← hrs]
  exact hlabel n hr

/-- A genuine finite labelled decomposition of the SAME path. Concatenation is
homotopic to that original path with only its literal endpoint casts. -/
theorem actual_finite_labelled_subpaths {V : Set SphereChart.E4} (hV : IsOpen V)
    {x y : PhysicalCarrier.{u} V} (gamma : Path x y) :
    ∃ (N : ℕ) (t : Fin (N + 1) → I) (label : Fin N → BallIndex V)
      (ht0 : t 0 = 0) (ht1 : t (Fin.last N) = 1),
      Monotone t ∧
      (∀ (k : Fin N) (s : I),
        gamma.subpath (t k.castSucc) (t k.succ) s ∈
          localDomain (openBallCover hV) (label k)) ∧
      (Path.concat (gamma ∘ t) (fun k => gamma.subpath (t k.castSucc) (t k.succ))).Homotopic
        (gamma.cast (by simpa only [Function.comp_apply, ht0] using gamma.source)
          (by simpa only [Function.comp_apply, ht1] using gamma.target)) := by
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, label, hlabel⟩ := labelledSubdivision hV gamma
  let tf : Fin (N + 1) → I := fun k => t k.val
  have htf0 : tf 0 = 0 := ht0
  have htf1 : tf (Fin.last N) = 1 := hN N le_rfl
  refine ⟨N, tf, (fun k => label k.val), htf0, htf1, ?_, ?_, ?_⟩
  · exact fun i j hij => htmono hij
  · exact fun k s => hlabel k.val s
  · have he : gamma.subpath (tf 0) (tf (Fin.last N)) =
        gamma.cast (by simpa only [htf0] using gamma.source)
          (by simpa only [htf1] using gamma.target) := by
      apply Path.ext
      funext r
      change gamma ((Set.Icc.convexComb (tf 0) (tf (Fin.last N))) r) = gamma r
      rw [htf0, htf1]
      simp
    have H := Path.Homotopic.concat_subpath gamma tf
    rw [he] at H
    exact H

private def classValue {X : Type w} [TopologicalSpace X] {b : X}
    (chi : FundamentalGroup X b →* Multiplicative ℤ)
    (p : Path.Homotopic.Quotient b b) : ℤ :=
  (chi (FundamentalGroup.fromPath p)).toAdd

private theorem classValue_trans {X : Type w} [TopologicalSpace X] {b : X}
    (chi : FundamentalGroup X b →* Multiplicative ℤ)
    (p q : Path.Homotopic.Quotient b b) :
    classValue chi (p.trans q) = classValue chi p + classValue chi q := by
  change (chi (FundamentalGroup.fromPath q * FundamentalGroup.fromPath p)).toAdd = _
  rw [map_mul]
  exact add_comm _ _

private theorem quotient_triangle {X : Type w} [TopologicalSpace X] {b x : X}
    (a c e : Path b x) :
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

/-- Character error of an actual based path against the actual anchor at its endpoint. -/
private def anchorCharge {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i : BallIndex V) (x : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain (openBallCover hV) i) (p : Path x0 x) : ℤ :=
  classValue chi (Path.Homotopic.Quotient.mk
    (p.trans (localAnchorPath (openBallCover hV) hPC x0 i x hi).symm))

private theorem anchorCharge_congr {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i : BallIndex V) (x : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain (openBallCover hV) i) (p q : Path x0 x)
    (H : p.Homotopic q) :
    anchorCharge hV hPC x0 chi i x hi p = anchorCharge hV hPC x0 chi i x hi q := by
  apply congrArg (classValue chi)
  exact Path.Homotopic.Quotient.eq.mpr (H.hcomp (Path.Homotopic.refl _))

private theorem anchorCharge_transition {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i j : BallIndex V) (x : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain (openBallCover hV) i)
    (hj : x ∈ localDomain (openBallCover hV) j) (p : Path x0 x) :
    anchorCharge hV hPC x0 chi i x hi p + actualTransition hV hPC x0 chi i j =
      anchorCharge hV hPC x0 chi j x hj p := by
  rw [actualTransition_loop_formula hV hPC x0 chi i j x hi hj]
  change classValue chi (Path.Homotopic.Quotient.mk
      (p.trans (localAnchorPath (openBallCover hV) hPC x0 i x hi).symm)) +
    classValue chi (Path.Homotopic.Quotient.mk
      ((localAnchorPath (openBallCover hV) hPC x0 i x hi).trans
        (localAnchorPath (openBallCover hV) hPC x0 j x hj).symm)) = _
  rw [← classValue_trans]
  exact congrArg (classValue chi) (quotient_triangle p
    (localAnchorPath (openBallCover hV) hPC x0 i x hi)
    (localAnchorPath (openBallCover hV) hPC x0 j x hj))

private theorem anchorCharge_transport {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i : BallIndex V) (x y : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain (openBallCover hV) i)
    (hj : y ∈ localDomain (openBallCover hV) i)
    (p : Path x0 x) (q : Path x y)
    (hq : ∀ s, q s ∈ localDomain (openBallCover hV) i) :
    anchorCharge hV hPC x0 chi i y hj (p.trans q) =
      anchorCharge hV hPC x0 chi i x hi p := by
  have H := localAnchorPath_transport (openBallCover hV) hPC x0 i x y hi hj q hq
  have Hq := Path.Homotopic.Quotient.eq.mpr
    ((Path.Homotopic.refl (p.trans q)).hcomp H.symm₂)
  exact congrArg (classValue chi) (Hq.symm.trans
    (quotient_common_tail p (localAnchorPath (openBallCover hV) hPC x0 i x hi) q))

private theorem anchorCharge_cast {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i : BallIndex V) (x y : PhysicalCarrier.{u} V)
    (hi : x ∈ localDomain (openBallCover hV) i)
    (hj : y ∈ localDomain (openBallCover hV) i) (h : y = x) (p : Path x0 x) :
    anchorCharge hV hPC x0 chi i y hj (p.cast rfl h) =
      anchorCharge hV hPC x0 chi i x hi p := by
  subst y
  rfl

private def basedPrefix {X : Type w} [TopologicalSpace X] {b : X}
    (gamma : Path b b) (t : I) : Path b (gamma t) :=
  (gamma.subpath 0 t).cast gamma.source.symm rfl

private theorem basedPrefix_trans {X : Type w} [TopologicalSpace X] {b : X}
    (gamma : Path b b) (s t : I) :
    ((basedPrefix gamma s).trans (gamma.subpath s t)).Homotopic (basedPrefix gamma t) := by
  simpa only [basedPrefix, Path.cast_trans, Path.cast_rfl_rfl] using
    (Path.Homotopic.subpath_trans_subpath gamma 0 s t).pathCast gamma.source.symm rfl

private theorem basedPrefix_zero {X : Type w} [TopologicalSpace X] {b : X}
    (gamma : Path b b) :
    (basedPrefix gamma 0).cast rfl gamma.source.symm = Path.refl b := by
  apply Path.ext
  funext s
  change gamma ((Set.Icc.convexComb 0 0) s) = b
  simpa using gamma.source

private theorem basedPrefix_one {X : Type w} [TopologicalSpace X] {b : X}
    (gamma : Path b b) : (basedPrefix gamma 1).cast rfl gamma.target.symm = gamma := by
  apply Path.ext
  funext s
  change gamma ((Set.Icc.convexComb 0 1) s) = gamma s
  simp

private theorem anchorCharge_loop_difference {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (i : BallIndex V) (hi : x0 ∈ localDomain (openBallCover hV) i) (gamma : Path x0 x0) :
    anchorCharge hV hPC x0 chi i x0 hi gamma -
      anchorCharge hV hPC x0 chi i x0 hi (Path.refl x0) =
      (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk gamma))).toAdd := by
  change classValue chi (Path.Homotopic.Quotient.mk
      (gamma.trans (localAnchorPath (openBallCover hV) hPC x0 i x0 hi).symm)) -
    classValue chi (Path.Homotopic.Quotient.mk
      ((Path.refl x0).trans (localAnchorPath (openBallCover hV) hPC x0 i x0 hi).symm)) =
      classValue chi (Path.Homotopic.Quotient.mk gamma)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans]
  rw [classValue_trans]
  omega

/-- On an actual contained subpath, uniqueness for the actual additive-circle
covering makes the real lift difference equal the actual local-potential difference. -/
private theorem lifted_local_increment {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
    (hsub : phi.IsSubordinate (localDomain (openBallCover hV)))
    (gamma : Path x0 x0) (Gamma : C(I, ℝ))
    (hGamma : ∀ r, (Gamma r : AddCircle (1 : ℝ)) = actualCircleMap hV hPC x0 chi phi hsub (gamma r))
    (i : BallIndex V) (s t : I)
    (hseg : ∀ r, gamma.subpath s t r ∈ localDomain (openBallCover hV) i) :
    Gamma t - Gamma s = actualPotential hV hPC x0 chi phi i (gamma t) -
      actualPotential hV hPC x0 chi phi i (gamma s) := by
  let delta : I → ℝ := fun r => Gamma ((Set.Icc.convexComb s t) r) -
    actualPotential hV hPC x0 chi phi i (gamma.subpath s t r)
  have hcont : Continuous delta :=
    (Gamma.continuous.comp (by fun_prop)).sub
      ((actualPotential hV hPC x0 chi phi i).continuous.comp (gamma.subpath s t).continuous)
  have hq (r : I) : (delta r : AddCircle (1 : ℝ)) = 0 := by
    rw [show delta r = Gamma ((Set.Icc.convexComb s t) r) -
      actualPotential hV hPC x0 chi phi i (gamma ((Set.Icc.convexComb s t) r)) from rfl]
    have hr : gamma ((Set.Icc.convexComb s t) r) ∈
        localDomain (openBallCover hV) i := hseg r
    rw [AddCircle.coe_sub, hGamma,
      actualCircleMap_local_formula hV hPC x0 chi phi hsub i _ hr, sub_self]
  have H := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp hcont
    (fun r r' => (hq r).trans (hq r').symm) 1 0
  have H' : Gamma t - actualPotential hV hPC x0 chi phi i (gamma t) =
      Gamma s - actualPotential hV hPC x0 chi phi i (gamma s) := by
    simpa only [delta, Set.Icc.convexComb_zero, Set.Icc.convexComb_one,
      Path.source, Path.target] using H
  linarith

/-- The calculation is first made for any actual continuous lift. Its hypotheses
are only the ordinary lifting equation, never the desired endpoint conclusion. -/
private theorem lifted_character {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
    (hsub : phi.IsSubordinate (localDomain (openBallCover hV)))
    (gamma : Path x0 x0) (Gamma : C(I, ℝ))
    (hGamma : ∀ r, (Gamma r : AddCircle (1 : ℝ)) = actualCircleMap hV hPC x0 chi phi hsub (gamma r)) :
    Gamma 1 - Gamma 0 =
      ((chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk gamma))).toAdd : ℝ) := by
  classical
  obtain ⟨i0, hi0⟩ := localDomain_cover (openBallCover hV) x0
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, label, hlabel⟩ := labelledSubdivision hV gamma
  have hstart : gamma 0 ∈ localDomain (openBallCover hV) i0 := by simpa using hi0
  have hend : gamma 1 ∈ localDomain (openBallCover hV) i0 := by simpa using hi0
  let defect (s : I) (i : BallIndex V)
      (hi : gamma s ∈ localDomain (openBallCover hV) i) : ℝ :=
    Gamma s - actualPotential hV hPC x0 chi phi i (gamma s) -
      (anchorCharge hV hPC x0 chi i (gamma s) hi (basedPrefix gamma s) : ℝ)
  have chart_eq (s : I) (i j : BallIndex V)
      (hi : gamma s ∈ localDomain (openBallCover hV) i)
      (hj : gamma s ∈ localDomain (openBallCover hV) j) :
      defect s i hi = defect s j hj := by
    have Ha := actualPotential_sub hV hPC x0 chi phi hsub i j (gamma s) hi hj
    have Hc := anchorCharge_transition hV hPC x0 chi i j (gamma s) hi hj (basedPrefix gamma s)
    have HcR : (anchorCharge hV hPC x0 chi i (gamma s) hi (basedPrefix gamma s) : ℝ) +
        (actualTransition hV hPC x0 chi i j : ℝ) =
          (anchorCharge hV hPC x0 chi j (gamma s) hj (basedPrefix gamma s) : ℝ) := by
      exact_mod_cast Hc
    dsimp only [defect]
    linarith
  have hleft (n : ℕ) : gamma (t n) ∈ localDomain (openBallCover hV) (label n) := by
    simpa only [Path.source] using hlabel n 0
  have hright (n : ℕ) : gamma (t (n + 1)) ∈ localDomain (openBallCover hV) (label n) := by
    simpa only [Path.target] using hlabel n 1
  have step (n : ℕ) :
      defect (t (n + 1)) (label n) (hright n) = defect (t n) (label n) (hleft n) := by
    have Ha := lifted_local_increment hV hPC x0 chi phi hsub gamma Gamma hGamma
      (label n) (t n) (t (n + 1)) (hlabel n)
    have Hc := anchorCharge_transport hV hPC x0 chi (label n)
      (gamma (t n)) (gamma (t (n + 1))) (hleft n) (hright n)
      (basedPrefix gamma (t n)) (gamma.subpath (t n) (t (n + 1))) (hlabel n)
    have Hh := anchorCharge_congr hV hPC x0 chi (label n)
      (gamma (t (n + 1))) (hright n)
      ((basedPrefix gamma (t n)).trans (gamma.subpath (t n) (t (n + 1))))
      (basedPrefix gamma (t (n + 1))) (basedPrefix_trans gamma (t n) (t (n + 1)))
    have Hceq := Hh.symm.trans Hc
    dsimp only [defect]
    rw [Hceq]
    linarith
  have induction_step (n : ℕ) : ∀ (i : BallIndex V)
      (hi : gamma (t n) ∈ localDomain (openBallCover hV) i),
      defect (t n) i hi = defect 0 i0 hstart := by
    induction n with
    | zero =>
      intro i hi
      simpa only [ht0] using
        chart_eq 0 i i0 (by simpa only [ht0] using hi) hstart
    | succ n ih =>
      intro i hi
      exact (chart_eq (t (n + 1)) i (label n) hi (hright n)).trans
        ((step n).trans (ih (label n) (hleft n)))
  have htN : t N = 1 := hN N le_rfl
  have Hfinal : defect 1 i0 hend = defect 0 i0 hstart := by
    simpa only [htN] using induction_step N i0 (by simpa only [htN] using hend)
  have HstartCharge : anchorCharge hV hPC x0 chi i0 (gamma 0) hstart (basedPrefix gamma 0) =
      anchorCharge hV hPC x0 chi i0 x0 hi0 (Path.refl x0) := by
    have H := anchorCharge_cast hV hPC x0 chi i0 (gamma 0) x0 hstart hi0
      gamma.source.symm (basedPrefix gamma 0)
    rw [basedPrefix_zero] at H
    exact H.symm
  have HendCharge : anchorCharge hV hPC x0 chi i0 (gamma 1) hend (basedPrefix gamma 1) =
      anchorCharge hV hPC x0 chi i0 x0 hi0 gamma := by
    have H := anchorCharge_cast hV hPC x0 chi i0 (gamma 1) x0 hend hi0
      gamma.target.symm (basedPrefix gamma 1)
    rw [basedPrefix_one] at H
    exact H.symm
  have Hcharge := anchorCharge_loop_difference hV hPC x0 chi i0 hi0 gamma
  have HchargeR : (anchorCharge hV hPC x0 chi i0 x0 hi0 gamma : ℝ) -
      (anchorCharge hV hPC x0 chi i0 x0 hi0 (Path.refl x0) : ℝ) =
      ((chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk gamma))).toAdd : ℝ) := by
    exact_mod_cast Hcharge
  dsimp only [defect] at Hfinal
  rw [HstartCharge, HendCharge, gamma.source, gamma.target] at Hfinal
  linarith

/-- The actual chosen covering lift, with any specified lift of the basepoint. -/
def actualCirclePathLift {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
    (hsub : phi.IsSubordinate (localDomain (openBallCover hV)))
    (gamma : Path x0 x0) (e : ℝ)
    (he : actualCircleMap hV hPC x0 chi phi hsub x0 = (e : AddCircle (1 : ℝ))) : C(I, ℝ) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
    ((actualCircleMap hV hPC x0 chi phi hsub).comp gamma.toContinuousMap) e
    (by simpa using he)

/-- The chosen object really lifts the literal composite loop and starts at e. -/
theorem actualCirclePathLift_spec {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
    (hsub : phi.IsSubordinate (localDomain (openBallCover hV)))
    (gamma : Path x0 x0) (e : ℝ)
    (he : actualCircleMap hV hPC x0 chi phi hsub x0 = (e : AddCircle (1 : ℝ))) :
    actualCirclePathLift hV hPC x0 chi phi hsub gamma e he 0 = e ∧
      ∀ s, (actualCirclePathLift hV hPC x0 chi phi hsub gamma e he s : AddCircle (1 : ℝ)) =
        actualCircleMap hV hPC x0 chi phi hsub (gamma s) := by
  constructor
  · exact (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero _ _ _
  · intro s
    exact congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts
      ((actualCircleMap hV hPC x0 chi phi hsub).comp gamma.toContinuousMap) e
      (by simpa using he)) s

/-- The actual covering-lift displacement of EVERY literal based loop is exactly
its given native fundamental-group character, with the positive sign. -/
theorem actualCirclePathLift_character {V : Set SphereChart.E4} (hV : IsOpen V)
    (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
    (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
    (hsub : phi.IsSubordinate (localDomain (openBallCover hV)))
    (gamma : Path x0 x0) (e : ℝ)
    (he : actualCircleMap hV hPC x0 chi phi hsub x0 = (e : AddCircle (1 : ℝ))) :
    actualCirclePathLift hV hPC x0 chi phi hsub gamma e he 1 - e =
      ((chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk gamma))).toAdd : ℝ) := by
  have Hspec := actualCirclePathLift_spec hV hPC x0 chi phi hsub gamma e he
  have H := lifted_character hV hPC x0 chi phi hsub gamma
    (actualCirclePathLift hV hPC x0 chi phi hsub gamma e he) Hspec.2
  rwa [Hspec.1] at H

/-- Honest generic realization on the SAME actual open path-connected physical
subset. Existence of the subordinate POU is obtained from its inherited metric.
The output is the actual map, exact local lifts and d formula, and the actual
covering-lift endpoint comparison for every literal based loop. -/
theorem exists_actual_open_subset_circle_character {V : Set SphereChart.E4}
    (hV : IsOpen V) (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
    (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ) :
    ∃ (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
      (hsub : phi.IsSubordinate (localDomain (openBallCover hV))),
      (∀ (i : BallIndex V) (x : PhysicalCarrier.{u} V),
        x ∈ localDomain (openBallCover hV) i →
          actualCircleMap hV hPC x0 chi phi hsub x =
            (actualPotential hV hPC x0 chi phi i x : AddCircle (1 : ℝ))) ∧
      (∀ (i j : BallIndex V) (x : PhysicalCarrier.{u} V),
        x ∈ localDomain (openBallCover hV) i → x ∈ localDomain (openBallCover hV) j →
          actualPotential hV hPC x0 chi phi i x - actualPotential hV hPC x0 chi phi j x =
            (actualTransition hV hPC x0 chi i j : ℝ)) ∧
      (∀ (i j : BallIndex V) (x : PhysicalCarrier.{u} V)
        (hi : x ∈ localDomain (openBallCover hV) i)
        (hj : x ∈ localDomain (openBallCover hV) j),
        actualTransition hV hPC x0 chi i j =
          (chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            ((localAnchorPath (openBallCover hV) hPC x0 i x hi).trans
              (localAnchorPath (openBallCover hV) hPC x0 j x hj).symm)))).toAdd) ∧
      (∀ (gamma : Path x0 x0) (e : ℝ)
        (he : actualCircleMap hV hPC x0 chi phi hsub x0 = (e : AddCircle (1 : ℝ))),
        actualCirclePathLift hV hPC x0 chi phi hsub gamma e he 1 - e =
          ((chi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk gamma))).toAdd : ℝ)) := by
  have hcover : (Set.univ : Set (PhysicalCarrier.{u} V)) ⊆
      ⋃ i, localDomain (openBallCover hV) i := by
    intro x _
    obtain ⟨i, hi⟩ := localDomain_cover (openBallCover hV) x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨phi, hsub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (localDomain (openBallCover hV)) (localDomain_open (openBallCover hV)) hcover
  refine ⟨phi, hsub, actualCircleMap_local_formula hV hPC x0 chi phi hsub,
    actualPotential_sub hV hPC x0 chi phi hsub, actualTransition_loop_formula hV hPC x0 chi,
    actualCirclePathLift_character hV hPC x0 chi phi hsub⟩

-- Named full-context bare-type Props for all public DATA. All original model,
-- universe, topology, cover and character inputs remain visible in these types.
theorem actualTransition_DATA_GUARD :
    ((@actualTransition : ∀ {V : Set SphereChart.E4}, IsOpen V → IsPathConnected V →
      (x0 : PhysicalCarrier.{u} V) →
      (FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ) →
      BallIndex V → BallIndex V → ℤ) = @actualTransition) := rfl

theorem actualPotential_DATA_GUARD :
    ((@actualPotential : ∀ {V : Set SphereChart.E4}, IsOpen V → IsPathConnected V →
      (x0 : PhysicalCarrier.{u} V) →
      (FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ) →
      PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ →
      BallIndex V → C(PhysicalCarrier.{u} V, ℝ)) = @actualPotential) := rfl

theorem actualCircleMap_DATA_GUARD :
    ((@actualCircleMap : ∀ {V : Set SphereChart.E4} (hV : IsOpen V), IsPathConnected V →
      (x0 : PhysicalCarrier.{u} V) →
      (FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ) →
      (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ) →
      phi.IsSubordinate (localDomain (openBallCover hV)) →
      C(PhysicalCarrier.{u} V, AddCircle (1 : ℝ))) = @actualCircleMap) := rfl

theorem actualCirclePathLift_DATA_GUARD :
    ((@actualCirclePathLift : ∀ {V : Set SphereChart.E4} (hV : IsOpen V)
      (hPC : IsPathConnected V) (x0 : PhysicalCarrier.{u} V)
      (chi : FundamentalGroup (PhysicalCarrier.{u} V) x0 →* Multiplicative ℤ)
      (phi : PartitionOfUnity (BallIndex V) (PhysicalCarrier.{u} V) Set.univ)
      (hsub : phi.IsSubordinate (localDomain (openBallCover hV)))
      (gamma : Path x0 x0) (e : ℝ),
      actualCircleMap hV hPC x0 chi phi hsub x0 = (e : AddCircle (1 : ℝ)) → C(I, ℝ)) =
        @actualCirclePathLift) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualCircleCharacterRealization