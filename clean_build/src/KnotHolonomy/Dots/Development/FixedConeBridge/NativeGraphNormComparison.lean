import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphDomain
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences

/-!
# Conditional graph-norm transfer on the genuine native compact core

Unlike an H-bounded perturbation, a graph-bounded difference may contain a
singular coefficient.  These lemmas complete actual core graph Cauchy sequences
and compare the original minimal domains.  The analytic core estimates remain
explicit inputs: this file is not the native Hardy or weak regularity theorem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis.FixedCone SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

private theorem closure_graph_transfer_of_core_bound
    {D E F : Type*} [AddCommGroup D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (i : D → E) (T S : D → F)
    (hi : ∀ u v, i (u-v) = i u - i v)
    (hT : ∀ u v, T (u-v) = T u - T v)
    (hS : ∀ u v, S (u-v) = S u - S v) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ u : D, ‖(i u, S u)‖ ≤ C * ‖(i u, T u)‖)
    (x : E × F)
    (hx : x ∈ closure (Set.range (fun u : D => (i u, T u)))) :
    ∃ y : F, (x.1,y) ∈ closure (Set.range (fun u : D => (i u, S u))) ∧
      ‖(x.1,y)‖ ≤ C * ‖x‖ := by
  obtain ⟨q,hq,hqt⟩ := mem_closure_iff_seq_limit.mp hx
  choose u hu using hq
  have ht : Tendsto (fun n => (i (u n), T (u n))) atTop (𝓝 x) := by
    simpa only [hu] using hqt
  have hd (m n : ℕ) : dist (S (u m)) (S (u n)) ≤ C * dist (q m) (q n) := by
    rw [dist_eq_norm, dist_eq_norm, ← hu m, ← hu n]
    calc
      ‖S (u m) - S (u n)‖ ≤ ‖(i (u m - u n), S (u m - u n))‖ := by
        simp only [hi,hS,Prod.norm_def]
        exact le_max_right _ _
      _ ≤ C * ‖(i (u m - u n), T (u m - u n))‖ := hb _
      _ = _ := by simp only [hi,hT]; rfl
  obtain ⟨b,hb0,hbb,hbt⟩ := cauchySeq_iff_le_tendsto_0.mp hqt.cauchySeq
  have hc : CauchySeq (fun n => S (u n)) := by
    apply cauchySeq_of_le_tendsto_0 (fun n => C * b n)
    · intro m n N hm hn
      exact (hd m n).trans (mul_le_mul_of_nonneg_left (hbb m n N hm hn) hC)
    · simpa only [mul_zero] using tendsto_const_nhds.mul hbt
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  have hf : Tendsto (fun n => i (u n)) atTop (𝓝 x.1) :=
    (continuous_fst.tendsto x).comp ht
  have hg : Tendsto (fun n => (i (u n), S (u n))) atTop (𝓝 (x.1,y)) :=
    hf.prodMk_nhds hy
  refine ⟨y,?_,?_⟩
  · exact isClosed_closure.mem_of_tendsto hg
      (Eventually.of_forall fun n => subset_closure ⟨u n,rfl⟩)
  · exact le_of_tendsto_of_tendsto hg.norm (tendsto_const_nhds.mul ht.norm)
      (Eventually.of_forall fun n => hb (u n))

private theorem partial_domain_and_norm_transfer_of_core_bound
    {D E F : Type*} [AddCommGroup D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (i : D → E) (T S : D → F)
    (hi : ∀ u v, i (u-v) = i u - i v)
    (hT : ∀ u v, T (u-v) = T u - T v)
    (hS : ∀ u v, S (u-v) = S u - S v) (P Q : E →ₗ.[ℝ] F)
    (hP : (P.graph : Set (E × F)) = closure (Set.range (fun u => (i u,T u))))
    (hQ : (Q.graph : Set (E × F)) = closure (Set.range (fun u => (i u,S u))))
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ u : D, ‖(i u,S u)‖ ≤ C * ‖(i u,T u)‖) :
    P.domain ≤ Q.domain ∧
      ∀ x (hx : x ∈ P.domain) (hx' : x ∈ Q.domain),
        max ‖x‖ ‖Q ⟨x,hx'⟩‖ ≤ C * max ‖x‖ ‖P ⟨x,hx⟩‖ := by
  have htransfer (x : E) (hx : x ∈ P.domain) :
      ∃ y : F, (x,y) ∈ Q.graph ∧ ‖(x,y)‖ ≤ C * ‖(x,P ⟨x,hx⟩)‖ := by
    have hg : (x,P ⟨x,hx⟩) ∈ closure (Set.range (fun u => (i u,T u))) := by
      rw [← hP]
      exact P.mem_graph ⟨x,hx⟩
    obtain ⟨y,hy,hb'⟩ := closure_graph_transfer_of_core_bound i T S hi hT hS C hC hb _ hg
    refine ⟨y,?_,hb'⟩
    change (x,y) ∈ (Q.graph : Set (E × F))
    rw [hQ]
    exact hy
  constructor
  · intro x hx
    obtain ⟨y,hy,_⟩ := htransfer x hx
    exact LinearPMap.mem_domain_of_mem_graph hy
  · intro x hx hx'
    obtain ⟨y,hy,hb'⟩ := htransfer x hx
    have he : y = Q ⟨x,hx'⟩ := (LinearPMap.image_iff hx').mpr hy
    simpa only [he,Prod.norm_def] using hb'

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (A' : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA' : ∀ p v, A' p v ∈ su2)
  (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))

set_option maxHeartbeats 200000

/-- The original native graph is precisely the closure of the actual core graph range. -/
theorem native_minimal_graph_eq_closure_core_range :
    ((minimalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu)) =
      closure (Set.range (fun u : compactSmoothCore K nu z₀ =>
        (compactCoreToH K z₀ hnu u,
          compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)))) := by
  rw [minimalHessian_graph_submodule]
  rfl

/-- A one-sided estimate on every genuine compact test gives inclusion of the
literal old minimal domains, by completing its actual output Cauchy sequence. -/
theorem native_minimal_domain_le_of_core_graph_bound
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ u : compactSmoothCore K nu z₀,
      max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u)‖ ≤
      C * max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)‖) :
    (minimalHessian K hnu z₀ A hA hreg).domain ≤
      (minimalHessian K hnu z₀ A' hA' hreg').domain := by
  have h := partial_domain_and_norm_transfer_of_core_bound
    (D := compactSmoothCore K nu z₀) (E := H K nu) (F := H K nu)
    (fun u => compactCoreToH K z₀ hnu u)
    (fun u => compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u))
    (fun u => compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u))
    (fun u v => map_sub (compactCoreToH K z₀ hnu) u v)
    (by intro u v; simp only [map_sub])
    (by intro u v; simp only [map_sub])
    (minimalHessian K hnu z₀ A hA hreg) (minimalHessian K hnu z₀ A' hA' hreg')
    (native_minimal_graph_eq_closure_core_range K hnu z₀ A hA hreg)
    (native_minimal_graph_eq_closure_core_range K hnu z₀ A' hA' hreg') C hC hb
  exact h.1

/-- The same actual compact-core estimate holds on both original minimal
outputs whenever the common value is in their literal domains. -/
theorem native_minimal_graph_norm_le_of_core_graph_bound
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ u : compactSmoothCore K nu z₀,
      max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u)‖ ≤
      C * max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)‖)
    (x : H K nu)
    (hx : x ∈ (minimalHessian K hnu z₀ A hA hreg).domain)
    (hx' : x ∈ (minimalHessian K hnu z₀ A' hA' hreg').domain) :
    max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖ ≤
      C * max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ := by
  have h := partial_domain_and_norm_transfer_of_core_bound
    (D := compactSmoothCore K nu z₀) (E := H K nu) (F := H K nu)
    (fun u => compactCoreToH K z₀ hnu u)
    (fun u => compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u))
    (fun u => compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u))
    (fun u v => map_sub (compactCoreToH K z₀ hnu) u v)
    (by intro u v; simp only [map_sub])
    (by intro u v; simp only [map_sub])
    (minimalHessian K hnu z₀ A hA hreg) (minimalHessian K hnu z₀ A' hA' hreg')
    (native_minimal_graph_eq_closure_core_range K hnu z₀ A hA hreg)
    (native_minimal_graph_eq_closure_core_range K hnu z₀ A' hA' hreg') C hC hb
  exact h.2 x hx hx'

/-- Two actual core graph estimates give literal equality of the pre-existing
minimal domains.  Supplying those estimates remains a separate analytic task. -/
theorem native_minimal_domain_eq_of_core_graph_comparison
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ u : compactSmoothCore K nu z₀,
      max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u)‖ ≤
      C * max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)‖)
    (hb' : ∀ u : compactSmoothCore K nu z₀,
      max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)‖ ≤
      D * max ‖compactCoreToH K z₀ hnu u‖
        ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u)‖) :
    (minimalHessian K hnu z₀ A' hA' hreg').domain =
      (minimalHessian K hnu z₀ A hA hreg).domain :=
  (native_minimal_domain_le_of_core_graph_bound K hnu z₀ A' hA' hreg' A hA hreg D hD hb').antisymm
    (native_minimal_domain_le_of_core_graph_bound K hnu z₀ A hA hreg A' hA' hreg' C hC hb)

end KnotHolonomy.Dots.Development.FixedConeBridge
