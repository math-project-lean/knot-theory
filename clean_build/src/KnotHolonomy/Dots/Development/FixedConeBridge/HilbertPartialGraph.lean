import KnotHolonomy.Dots.Development.FixedConeBridge.GraphMaximalityPerturbation
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# The Hilbert carrier of an unchanged closed partial graph

Only the graph carrier is transported from the product maximum norm to the
ordinary Hilbert product.  The partial operator, its literal first domain,
and its values are preserved.  A second closed operator defined on that first
domain gives a continuous graph map by the proved closed graph theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hilbert product coordinates for the literal old closed graph. -/
def hilbertPartialGraph (T : H →ₗ.[ℝ] H) (hT : T.IsClosed) :
    ClosedSubmodule ℝ (WithLp 2 (H × H)) :=
  (⟨T.graph,hT⟩ : ClosedSubmodule ℝ (H × H)).mapEquiv
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm

theorem mem_hilbertPartialGraph (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (w : WithLp 2 (H × H)) :
    w ∈ hilbertPartialGraph T hT ↔ WithLp.ofLp w ∈ T.graph := by
  rw [hilbertPartialGraph,ClosedSubmodule.mem_mapEquiv_iff]
  rfl

/-- First projection to the original, unrenormed partial-map domain. -/
def hilbertPartialGraphToDomain (T : H →ₗ.[ℝ] H) (hT : T.IsClosed) :
    hilbertPartialGraph T hT →ₗ[ℝ] T.domain where
  toFun g := ⟨g.val.fst,LinearPMap.mem_domain_of_mem_graph
    ((mem_hilbertPartialGraph T hT g.val).mp g.property)⟩
  map_add' _g _h := Subtype.ext rfl
  map_smul' _c _g := Subtype.ext rfl

theorem hilbertPartialGraph_output (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (g : hilbertPartialGraph T hT) :
    g.val.snd = T (hilbertPartialGraphToDomain T hT g) :=
  (LinearPMap.image_iff (hilbertPartialGraphToDomain T hT g).property).mpr
    ((mem_hilbertPartialGraph T hT g.val).mp g.property)

/-- An alternative closed operator is applied to the same literal first value. -/
def hilbertPartialGraphOtherLinear (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (S : H →ₗ.[ℝ] H) (hd : T.domain ≤ S.domain) :
    hilbertPartialGraph T hT →ₗ[ℝ] H :=
  S.toFun.comp ((Submodule.inclusion hd).comp (hilbertPartialGraphToDomain T hT))

theorem hilbertPartialGraphOtherLinear_isClosed (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (S : H →ₗ.[ℝ] H) (hS : S.IsClosed) (hd : T.domain ≤ S.domain) :
    IsClosed ((hilbertPartialGraphOtherLinear T hT S hd).graph :
      Set (hilbertPartialGraph T hT × H)) := by
  have he : ((hilbertPartialGraphOtherLinear T hT S hd).graph :
      Set (hilbertPartialGraph T hT × H)) =
      (fun p : hilbertPartialGraph T hT × H => (p.1.val.fst,p.2)) ⁻¹'
        (S.graph : Set (H × H)) := by
    ext p
    change p ∈ (hilbertPartialGraphOtherLinear T hT S hd).graph ↔
      (p.1.val.fst,p.2) ∈ S.graph
    rw [LinearMap.mem_graph_iff]
    exact LinearPMap.image_iff (hd (hilbertPartialGraphToDomain T hT p.1).property)
  rw [he]
  apply hS.preimage
  have hc : Continuous (fun g : hilbertPartialGraph T hT => g.val.fst) :=
    continuous_fst.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).continuous.comp
      continuous_subtype_val)
  exact (hc.comp continuous_fst).prodMk continuous_snd

variable [CompleteSpace H]

/-- Closed graph supplies continuity; no boundedness of the first domain in
its inherited value norm is assumed. -/
def hilbertPartialGraphOtherOutput (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (S : H →ₗ.[ℝ] H) (hS : S.IsClosed) (hd : T.domain ≤ S.domain) :
    hilbertPartialGraph T hT →L[ℝ] H :=
  ContinuousLinearMap.ofIsClosedGraph
    (hilbertPartialGraphOtherLinear_isClosed T hT S hS hd)

/-- The true graph map retains the first value and changes only its operator output. -/
def hilbertPartialGraphMap (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (S : H →ₗ.[ℝ] H) (hS : S.IsClosed) (hd : T.domain ≤ S.domain) :
    hilbertPartialGraph T hT →L[ℝ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    (((WithLp.fstL 2 ℝ H H).comp (hilbertPartialGraph T hT).toSubmodule.subtypeL).prod
      (hilbertPartialGraphOtherOutput T hT S hS hd))

theorem hilbertPartialGraphMap_apply (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (S : H →ₗ.[ℝ] H) (hS : S.IsClosed) (hd : T.domain ≤ S.domain)
    (g : hilbertPartialGraph T hT) :
    hilbertPartialGraphMap T hT S hS hd g =
      WithLp.toLp 2 (g.val.fst,
        S ⟨g.val.fst,hd (hilbertPartialGraphToDomain T hT g).property⟩) := rfl

theorem hilbertPartialGraphMap_mem (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (S : H →ₗ.[ℝ] H) (hS : S.IsClosed) (hd : T.domain ≤ S.domain)
    (g : hilbertPartialGraph T hT) :
    WithLp.ofLp (hilbertPartialGraphMap T hT S hS hd g) ∈ S.graph :=
  S.mem_graph ⟨g.val.fst,hd (hilbertPartialGraphToDomain T hT g).property⟩

/-- The graph displacement has exactly the old output-difference norm. -/
theorem hilbertPartialGraphMap_sub_norm (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (S : H →ₗ.[ℝ] H) (hS : S.IsClosed) (hd : T.domain ≤ S.domain)
    (g : hilbertPartialGraph T hT) :
    ‖hilbertPartialGraphMap T hT S hS hd g - g.val‖ =
      ‖S ⟨g.val.fst,hd (hilbertPartialGraphToDomain T hT g).property⟩ -
        T (hilbertPartialGraphToDomain T hT g)‖ := by
  have he : hilbertPartialGraphMap T hT S hS hd g - g.val =
      WithLp.toLp 2 ((0 : H),
        S ⟨g.val.fst,hd (hilbertPartialGraphToDomain T hT g).property⟩ -
          T (hilbertPartialGraphToDomain T hT g)) := by
    apply (WithLp.linearEquiv 2 ℝ (H × H)).injective
    apply Prod.ext
    · exact sub_self _
    · exact congrArg (fun y =>
        S ⟨g.val.fst,hd (hilbertPartialGraphToDomain T hT g).property⟩ - y)
        (hilbertPartialGraph_output T hT g)
  rw [he,WithLp.norm_toLp_snd]

/-- An actual old-domain output estimate bounds the genuine Hilbert graph map. -/
theorem hilbertPartialGraphMap_sub_norm_le (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (S : H →ₗ.[ℝ] H) (hS : S.IsClosed) (hd : T.domain ≤ S.domain)
    (k : ℝ) (hk : 0 ≤ k)
    (hb : ∀ u : T.domain,
      ‖S ⟨u.val,hd u.property⟩ - T u‖ ≤ k * max ‖u.val‖ ‖T u‖) :
    ‖hilbertPartialGraphMap T hT S hS hd -
      (hilbertPartialGraph T hT).toSubmodule.subtypeL‖ ≤ k := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro g
  change ‖hilbertPartialGraphMap T hT S hS hd g - g.val‖ ≤ k * ‖g‖
  rw [hilbertPartialGraphMap_sub_norm]
  apply (hb (hilbertPartialGraphToDomain T hT g)).trans
  apply mul_le_mul_of_nonneg_left _ hk
  change max ‖g.val.fst‖ ‖T (hilbertPartialGraphToDomain T hT g)‖ ≤ ‖g.val‖
  rw [← hilbertPartialGraph_output]
  exact max_le (WithLp.norm_fst_le H g.val) (WithLp.norm_snd_le H g.val)

end KnotHolonomy.Dots.Development.FixedConeBridge
