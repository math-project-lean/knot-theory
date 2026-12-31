import KnotHolonomy.Geometry.SurfaceClassificationHomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Convex.Contractible

noncomputable section
open Set CategoryTheory
open KnotHolonomy.Geometry.SurfaceClassificationHomology
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open LeanEval.Topology.ClassificationOfSurfaces
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ModelBoundaryCommutator

private abbrev Model := Quot (OrientableRel 1 1)
private abbrev vertex (a : ℝ) : Model := actualModelVertex (OrientableRel 1 1) 7 a
private abbrev arc (a b : ℝ) := actualModelArc (OrientableRel 1 1) 7 a b

private theorem arc_trans (a b c : ℝ) :
    Path.Homotopic ((arc a b).trans (arc b c)) (arc a c) := by
  have h := SimplyConnectedSpace.paths_homotopic
    ((actualRealAffinePath a b).trans (actualRealAffinePath b c))
    (actualRealAffinePath a c)
  have hm := h.map (actualModelAngleMap (OrientableRel 1 1) 7)
  simp only [Path.map_trans, ← actualModelArc_eq_map] at hm
  simpa only [arc, actualModelAngleMap] using hm

private theorem cast_trans {Y : Type u} [TopologicalSpace Y]
    {a b c a' b' c' : Y} (p : Path a b) (q : Path b c) (r : Path a c)
    (h : Path.Homotopic (p.trans q) r) (ha : a' = a) (hb : b' = b) (hc : c' = c) :
    Path.Homotopic ((p.cast ha hb).trans (q.cast hb hc)) (r.cast ha hc) := by
  convert h.pathCast ha hc using 1 <;> apply Path.ext <;> funext t <;> rfl

private def mappedArc {X : Type u} [TopologicalSpace X] (f : C(Model, X)) (a b : ℝ) :
    Path (f (vertex a)) (f (vertex b)) := (arc a b).map f.continuous

private theorem mapped_arc_trans {X : Type u} [TopologicalSpace X]
    (f : C(Model, X)) (a b c : ℝ) :
    Path.Homotopic ((mappedArc f a b).trans (mappedArc f b c)) (mappedArc f a c) := by
  simpa only [mappedArc, Path.map_trans] using (arc_trans a b c).map f

/-- The two complementary actual boundary arcs have homotopic maps because
both lift to paths in the SAME contractible original closed disc. -/
private theorem complementary_arcs {X : Type u} [TopologicalSpace X]
    (f : C(Model, X)) (h4 : f (vertex 0) = f (vertex 4))
    (hn3 : f (vertex 0) = f (vertex (-3))) :
    Path.Homotopic ((mappedArc f 0 4).cast rfl h4)
      ((mappedArc f 0 (-3)).cast rfl hn3) := by
  let z : ℝ → Complex.ClosedUnitDisc := fun a => Complex.ClosedUnitDisc.bdyPtOfReal (a / 7)
  let zmap : C(ℝ, Complex.ClosedUnitDisc) :=
    ⟨z, continuous_actualDiscBoundaryPoints.comp (by fun_prop)⟩
  let p : Path (z 0) (z 4) := (actualRealAffinePath 0 4).map zmap.continuous
  let q : Path (z 0) (z (-3)) := (actualRealAffinePath 0 (-3)).map zmap.continuous
  have hz : z 4 = z (-3) := by
    change Complex.ClosedUnitDisc.bdyPtOfReal (4 / 7 : ℝ) =
      Complex.ClosedUnitDisc.bdyPtOfReal ((-3) / 7 : ℝ)
    convert actualDiscBoundaryPoints_period ((-3) / 7) using 1 <;> norm_num
  letI : ContractibleSpace Complex.ClosedUnitDisc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have h := (SimplyConnectedSpace.paths_homotopic p (q.cast rfl hz)).map
    (f.comp (actualDiscQuotientMap (OrientableRel 1 1)))
  have hs : f (vertex 0) =
      (f.comp (actualDiscQuotientMap (OrientableRel 1 1))) (z 0) := rfl
  have ht : f (vertex 0) =
      (f.comp (actualDiscQuotientMap (OrientableRel 1 1))) (z 4) := h4
  convert h.pathCast hs ht using 1 <;> apply Path.ext <;> funext t <;> rfl

/-- A nullhomotopy of the actual written h loop kills its connector conjugate.
The proof keeps the original negative boundary clock and the literal c gluing. -/
private theorem negative_arc_null {X : Type u} [TopologicalSpace X]
    (f : C(Model, X))
    (hboundary : Path.Homotopic
      ((orientableWrittenHLoop 1 1 0).map f.continuous) (Path.refl _))
    (hn3 : f (vertex 0) = f (vertex (-3))) :
    Path.Homotopic ((mappedArc f 0 (-3)).cast rfl hn3) (Path.refl (f (vertex 0))) := by
  let h := (orientableWrittenHLoop 1 1 0).map f.continuous
  let y := f ((orientableBoundaryCircle 1 1 0) 1)
  have hvalues (t : unitInterval) : h t = mappedArc f (-1) (-2) t := by
    change f (orientableBoundaryCircle 1 1 0 (positiveLoop t)) =
      f (actualModelArc (OrientableRel 1 1) 7 (-1) (-2) t)
    rw [orientableBoundaryCircle_positiveLoop]
    apply congrArg f
    change Quot.mk _ _ = Quot.mk _ _
    congr 2
    norm_num [orientableBoundaryParameter]
    ring
  have hm1 : y = f (vertex (-1)) := by
    simpa only [Path.source] using hvalues 0
  have hm2 : y = f (vertex (-2)) := by
    simpa only [Path.target] using hvalues 1
  let c : Path (f (vertex 0)) y := (mappedArc f 0 (-1)).cast rfl hm1
  let d : Path y (f (vertex 0)) := (mappedArc f (-2) (-3)).cast hm2 hn3
  have hmid : (mappedArc f (-1) (-2)).cast hm1 hm2 = h := by
    apply Path.ext
    funext t
    exact (hvalues t).symm
  have hd : d = c.symm := by
    apply Path.ext
    funext t
    let s : unitInterval := ⟨1 - (t : ℝ), by constructor <;> linarith [t.2.1,t.2.2]⟩
    change f (actualModelArc (OrientableRel 1 1) 7 (-2) (-3) t) =
      f (actualModelArc (OrientableRel 1 1) 7 0 (-1) s)
    have he : actualModelArc (OrientableRel 1 1) 7 0 (-1) s =
        actualModelArc (OrientableRel 1 1) 7 (-3) (-2) s := by
      have hg := orientable_c_whole 1 1 (0 : Fin 1) s
      norm_num [actualModelArc] at hg ⊢
      exact hg
    rw [he]
    apply congrArg f
    change Quot.mk _ _ = Quot.mk _ _
    congr 2
    dsimp [s]
    ring
  have hfirst := cast_trans (mappedArc f 0 (-1)) (mappedArc f (-1) (-2))
    (mappedArc f 0 (-2)) (mapped_arc_trans f 0 (-1) (-2)) rfl hm1 hm2
  rw [hmid] at hfirst
  have hsecond := cast_trans (mappedArc f 0 (-2)) (mappedArc f (-2) (-3))
    (mappedArc f 0 (-3)) (mapped_arc_trans f 0 (-2) (-3)) rfl hm2 hn3
  have hjoin : Path.Homotopic ((c.trans h).trans d)
      ((mappedArc f 0 (-3)).cast rfl hn3) :=
    (hfirst.hcomp (Path.Homotopic.refl d)).trans hsecond
  have hreduce : Path.Homotopic (c.trans h) c :=
    ((Path.Homotopic.refl c).hcomp hboundary).trans (Path.Homotopic.trans_refl c)
  have hcancel : Path.Homotopic (c.trans d) (Path.refl (f (vertex 0))) := by
    rw [hd]
    exact Path.Homotopic.trans_symm c
  exact hjoin.symm.trans ((hreduce.hcomp (Path.Homotopic.refl d)).trans hcancel)

private theorem null_commutator_commutes {X : Type u} [TopologicalSpace X]
    {x : X} (alpha beta : Path x x)
    (h : Path.Homotopic (((alpha.trans beta).trans alpha.symm).trans beta.symm)
      (Path.refl x)) : Path.Homotopic (alpha.trans beta) (beta.trans alpha) := by
  let A : FundamentalGroup X x := Path.Homotopic.Quotient.mk alpha
  let B : FundamentalGroup X x := Path.Homotopic.Quotient.mk beta
  have hq := (Path.Homotopic.Quotient.eq).2 h
  have hg : B⁻¹ * A⁻¹ * B * A = 1 := by
    simpa only [A, B, FundamentalGroup.mul_def, FundamentalGroup.inv_def,
      FundamentalGroup.one_def, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_assoc] using hq
  have hh := congrArg (fun z : FundamentalGroup X x => (A * B) * z) hg
  have hab : B * A = A * B := by
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using hh
  apply Path.Homotopic.Quotient.exact
  change (B * A : FundamentalGroup X x) = A * B
  exact hab

/-- The actual one-handle model relation is used at the based path level.
No vanishing singular H1 or abelian path quotient is used as a nullhomotopy. -/
theorem model_boundary_nullhomotopy_implies_handle_commute
    (X : Type u) [TopologicalSpace X]
    (f : C(Quot (OrientableRel 1 1), X))
    (hboundary : Path.Homotopic
      ((orientableWrittenHLoop 1 1 0).map f.continuous) (Path.refl _)) :
    Path.Homotopic
      (((orientableHandleALoop 1 1 0).map f.continuous).trans
        ((orientableHandleBLoop 1 1 0).map f.continuous))
      (((orientableHandleBLoop 1 1 0).map f.continuous).trans
        ((orientableHandleALoop 1 1 0).map f.continuous)) := by
  let x := f (vertex 0)
  have hbase : x = f (actualModelVertex (OrientableRel 1 1)
      (4 * ((1 : ℕ) : ℝ) + 3 * ((1 : ℕ) : ℝ)) (4 * ((0 : Fin 1).val : ℝ))) := by
    norm_num [x, vertex]
  let alpha : Path x x := ((orientableHandleALoop 1 1 0).map f.continuous).cast hbase hbase
  let beta : Path x x := ((orientableHandleBLoop 1 1 0).map f.continuous).cast hbase hbase
  have corners := orientableHandleCorners 1 1 (0 : Fin 1)
  have h1 : x = f (vertex 1) := by simpa [x, vertex, show (4 : ℝ) + 3 = 7 by norm_num] using congrArg f corners.1.symm
  have h2 : x = f (vertex 2) := by simpa [x, vertex, show (4 : ℝ) + 3 = 7 by norm_num] using congrArg f corners.2.1.symm
  have h3 : x = f (vertex 3) := by simpa [x, vertex, show (4 : ℝ) + 3 = 7 by norm_num] using congrArg f corners.2.2.1.symm
  have h4 : x = f (vertex 4) := by simpa [x, vertex, show (4 : ℝ) + 3 = 7 by norm_num] using congrArg f corners.2.2.2.symm
  have hn3 : x = f (vertex (-3)) := by
    have he := congrArg f (orientable_c_whole 1 1 (0 : Fin 1) (0 : unitInterval))
    simpa only [Path.source, x, vertex, Fin.val_zero, Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, zero_add, neg_zero, show (4 : ℝ) + 3 = 7 by norm_num] using he
  let p01 : Path x x := (mappedArc f 0 1).cast rfl h1
  let p12 : Path x x := (mappedArc f 1 2).cast h1 h2
  let p23 : Path x x := (mappedArc f 2 3).cast h2 h3
  let p34 : Path x x := (mappedArc f 3 4).cast h3 h4
  have h01 : p01 = alpha := by
    apply Path.ext
    funext t
    change f (actualModelArc (OrientableRel 1 1) 7 0 1 t) =
      f (orientableHandleALoop 1 1 0 t)
    norm_num [orientableHandleALoop, actualModelArc]
  have h12 : p12 = beta := by
    apply Path.ext
    funext t
    change f (actualModelArc (OrientableRel 1 1) 7 1 2 t) =
      f (orientableHandleBLoop 1 1 0 t)
    norm_num [orientableHandleBLoop, actualModelArc]
  have h23 : p23 = alpha.symm := by
    change p23 = (((orientableHandleALoop 1 1 0).symm).map f.continuous).cast hbase hbase
    rw [← orientableHandleAInverseLoop_eq]
    apply Path.ext
    funext t
    change f (actualModelArc (OrientableRel 1 1) 7 2 3 t) =
      f (orientableHandleAInverseLoop 1 1 0 t)
    norm_num [orientableHandleAInverseLoop, actualModelArc]
  have h34 : p34 = beta.symm := by
    change p34 = (((orientableHandleBLoop 1 1 0).symm).map f.continuous).cast hbase hbase
    rw [← orientableHandleBInverseLoop_eq]
    apply Path.ext
    funext t
    change f (actualModelArc (OrientableRel 1 1) 7 3 4 t) =
      f (orientableHandleBInverseLoop 1 1 0 t)
    norm_num [orientableHandleBInverseLoop, actualModelArc]
  have hab := cast_trans (mappedArc f 0 1) (mappedArc f 1 2) (mappedArc f 0 2)
    (mapped_arc_trans f 0 1 2) rfl h1 h2
  have habc := cast_trans (mappedArc f 0 2) (mappedArc f 2 3) (mappedArc f 0 3)
    (mapped_arc_trans f 0 2 3) rfl h2 h3
  have habcd := cast_trans (mappedArc f 0 3) (mappedArc f 3 4) (mappedArc f 0 4)
    (mapped_arc_trans f 0 3 4) rfl h3 h4
  have hblock : Path.Homotopic (((p01.trans p12).trans p23).trans p34)
      ((mappedArc f 0 4).cast rfl h4) :=
    (((hab.hcomp (Path.Homotopic.refl p23)).trans habc).hcomp
      (Path.Homotopic.refl p34)).trans habcd
  rw [h01, h12, h23, h34] at hblock
  have hresult := null_commutator_commutes alpha beta
    (hblock.trans ((complementary_arcs f h4 hn3).trans
      (negative_arc_null f hboundary hn3)))
  convert hresult.pathCast hbase.symm hbase.symm using 1 <;>
    apply Path.ext <;> funext t <;> rfl

end KnotHolonomy.ProofExecution20261021.Task0304ModelBoundaryCommutator
