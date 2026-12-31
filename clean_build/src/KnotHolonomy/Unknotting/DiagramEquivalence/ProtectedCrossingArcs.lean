import KnotHolonomy.Unknotting.DiagramEquivalence.FiniteDiagramCrossings
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Actual protected arcs and a smooth zero-set cutoff at a transverse crossing

The protected regularity, cross-arc tangent independence, and no-triple facts
are derived from the actual transverse tangent pair. The resulting zero set is
compact and lies in two disjoint actual angular arcs; no protected-goodness
certificate is an input.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ProtectedCrossingArcs

/-- An actual angular open arc centered at a circle point. -/
def arc (p : Circle) (r : ℝ) : Set Circle :=
  (fun s : ℝ => p * Circle.exp s) '' Ioo (-r) r

theorem arc_isOpen (p : Circle) (r : ℝ) : IsOpen (arc p r) :=
  ((isOpenMap_mul_left p).comp isLocalHomeomorph_circleExp.isOpenMap) _ isOpen_Ioo

theorem center_mem_arc (p : Circle) {r : ℝ} (hr : 0 < r) : p ∈ arc p r := by
  refine ⟨0,⟨by linarith,hr⟩,?_⟩
  simp

/-- Actual angular tangents agree with derivatives of the global angular lift. -/
theorem angularTangent_exp (γ : Circle → Plane) (θ : ℝ) :
    angularTangent γ (Circle.exp θ) = deriv (fun s : ℝ => γ (Circle.exp s)) θ := by
  have he : (fun s : ℝ => γ (Circle.exp θ * Circle.exp s)) =
      (fun s : ℝ => (fun z => γ (Circle.exp z)) (θ+s)) := by
    funext s
    dsimp only
    rw [Circle.exp_add]
  unfold angularTangent
  rw [he]
  simpa only [add_zero] using deriv_comp_const_add (fun z : ℝ => γ (Circle.exp z)) θ 0

/-- Continuity is proved for the actual derivative field by descending the open angular cover. -/
theorem angularTangent_continuous {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) : Continuous (angularTangent γ) := by
  have hq : Topology.IsQuotientMap Circle.exp :=
    isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous Circle.exp_surjective
  apply hq.continuous_iff.mpr
  have hc : ContDiff ℝ ∞ (fun s : ℝ => γ (Circle.exp s)) :=
    (hγ.comp contMDiff_circleExp).contDiff
  simpa only [Function.comp_def,angularTangent_exp] using hc.continuous_deriv (by simp)

/-- A nonzero actual tangent gives an arbitrarily small actual angular arc on
which both the parametrization and the planar curve are injective. -/
theorem exists_injective_arc {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) (p : Circle)
    (hv : angularTangent γ p ≠ 0) {W : Set Circle} (hW : W ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.pi / 2 ∧ arc p r ⊆ W ∧
      InjOn γ (arc p r) ∧ InjOn (fun s : ℝ => p * Circle.exp s) (Ioo (-r) r) := by
  let g : ℝ → Plane := fun s => γ (p * Circle.exp s)
  have hg : ContDiff ℝ ∞ g := (hγ.comp (contMDiff_const.mul contMDiff_circleExp)).contDiff
  have hd : HasDerivAt g (angularTangent γ p) 0 :=
    FiniteDiagramCrossings.angularTangent_hasDerivAt hγ p
  have hi : Injective (fderiv ℝ g 0) := by
    rw [hd.hasFDerivAt.fderiv]
    exact smul_left_injective ℝ hv
  obtain ⟨V,hV,hVi⟩ := exists_injOn_nhds_of_injective_fderiv hg hi
  have hpcont : Continuous (fun s : ℝ => p * Circle.exp s) := continuous_const.mul Circle.exp.continuous
  have hpre : (fun s : ℝ => p * Circle.exp s) ⁻¹' W ∈ 𝓝 (0 : ℝ) := by
    have hw : W ∈ 𝓝 (p * Circle.exp 0) := by simpa using hW
    exact hpcont.continuousAt.preimage_mem_nhds hw
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hpre)
  let r := min ε (Real.pi / 2)
  have hr : 0 < r := lt_min hε (by positivity)
  have hsmall : r ≤ Real.pi / 2 := min_le_right _ _
  have hinc : Ioo (-r) r ⊆ Metric.ball (0 : ℝ) ε := by
    intro s hs
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_lt.mpr hs).trans_le (min_le_left _ _)
  refine ⟨r,hr,hsmall,?_,?_,?_⟩
  · rintro z ⟨s,hs,rfl⟩
    exact (hball (hinc hs)).2
  · rintro x ⟨s,hs,rfl⟩ y ⟨t,ht,rfl⟩ he
    exact congrArg (fun u : ℝ => p * Circle.exp u)
      (hVi (hball (hinc hs)).1 (hball (hinc ht)).1 he)
  · intro s hs t ht he
    exact hVi (hball (hinc hs)).1 (hball (hinc ht)).1 (congrArg γ he)

private theorem independent_swap {u v : Plane} (h : LinearIndependent ℝ ![u,v]) :
    LinearIndependent ℝ ![v,u] := by
  have hs := h.comp Fin.rev Fin.rev_injective
  convert hs using 1
  funext i
  fin_cases i <;> rfl

/-- The two actual controlled arcs and their genuine differential properties. -/
structure ControlledArcs (γ : Circle → Plane) (p q : Circle) where
  radiusP : ℝ
  radiusQ : ℝ
  radiusP_pos : 0 < radiusP
  radiusQ_pos : 0 < radiusQ
  radiusP_small : radiusP ≤ Real.pi / 2
  radiusQ_small : radiusQ ≤ Real.pi / 2
  disjoint : Disjoint (arc p radiusP) (arc q radiusQ)
  injectiveP : InjOn γ (arc p radiusP)
  injectiveQ : InjOn γ (arc q radiusQ)
  param_injectiveP : InjOn (fun s : ℝ => p * Circle.exp s) (Ioo (-radiusP) radiusP)
  param_injectiveQ : InjOn (fun s : ℝ => q * Circle.exp s) (Ioo (-radiusQ) radiusQ)
  cross_independent : ∀ x ∈ arc p radiusP, ∀ y ∈ arc q radiusQ,
    LinearIndependent ℝ ![angularTangent γ x,angularTangent γ y]

/-- Neighborhoods of two independent values of any continuous actual vector field. -/
theorem independent_neighborhoods {v : Circle → Plane} (hv : Continuous v) {p q : Circle}
    (hli : LinearIndependent ℝ ![v p,v q]) :
    ∃ A ∈ 𝓝 p, ∃ B ∈ 𝓝 q, ∀ x ∈ A, ∀ y ∈ B, LinearIndependent ℝ ![v x,v y] := by
  have hc : Continuous (fun z : Circle × Circle => ![v z.1,v z.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hv.comp continuous_fst
    · exact hv.comp continuous_snd
  have ho : IsOpen {z : Circle × Circle | LinearIndependent ℝ ![v z.1,v z.2]} :=
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (ι := Fin 2) (E := Plane)).preimage hc
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hli)
  exact ⟨A,hA,B,hB,fun x hx y hy =>
    hAB (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩)⟩

set_option maxHeartbeats 1600000 in
/-- Actual transversality, local IFT injectivity, continuity, and Hausdorff
shrinking construct the controlled arcs; none of their properties is assumed. -/
theorem exists_controlledArcs {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) {p q : Circle} (hpq : p ≠ q)
    (hli : LinearIndependent ℝ ![angularTangent γ p,angularTangent γ q]) :
    Nonempty (ControlledArcs γ p q) := by
  obtain ⟨A,hA,B,hB,hAB⟩ := independent_neighborhoods (angularTangent_continuous hγ) hli
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := t2_separation_nhds hpq
  have hpv : angularTangent γ p ≠ 0 := hli.ne_zero 0
  have hqv : angularTangent γ q ≠ 0 := hli.ne_zero 1
  obtain ⟨r,hr,hrsmall,hrsub,hri,hrpi⟩ := exists_injective_arc hγ p hpv (inter_mem hA hP)
  obtain ⟨s,hs,hssmall,hssub,hsi,hspi⟩ := exists_injective_arc hγ q hqv (inter_mem hB hQ)
  exact ⟨{
    radiusP := r
    radiusQ := s
    radiusP_pos := hr
    radiusQ_pos := hs
    radiusP_small := hrsmall
    radiusQ_small := hssmall
    disjoint := hPQ.mono (fun _ hx => (hrsub hx).2) (fun _ hx => (hssub hx).2)
    injectiveP := hri
    injectiveQ := hsi
    param_injectiveP := hrpi
    param_injectiveQ := hspi
    cross_independent := fun x hx y hy => hAB x (hrsub hx).1 y (hssub hy).1 }⟩

namespace ControlledArcs
variable {γ : Circle → Plane} {p q : Circle} (d : ControlledArcs γ p q)

def carrier : Set Circle := arc p d.radiusP ∪ arc q d.radiusQ

theorem carrier_isOpen : IsOpen d.carrier := (arc_isOpen _ _).union (arc_isOpen _ _)
theorem mem_carrier_p : p ∈ d.carrier := Or.inl (center_mem_arc p d.radiusP_pos)
theorem mem_carrier_q : q ∈ d.carrier := Or.inr (center_mem_arc q d.radiusQ_pos)

theorem tangent_nonzero {x : Circle} (hx : x ∈ d.carrier) : angularTangent γ x ≠ 0 := by
  rcases hx with hx | hx
  · exact (d.cross_independent x hx q (center_mem_arc q d.radiusQ_pos)).ne_zero 0
  · exact (d.cross_independent p (center_mem_arc p d.radiusP_pos) x hx).ne_zero 1

theorem transverse {x y : Circle} (hx : x ∈ d.carrier) (hy : y ∈ d.carrier)
    (hne : x ≠ y) (he : γ x = γ y) : LinearIndependent ℝ ![angularTangent γ x,angularTangent γ y] := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hne (d.injectiveP hx hy he)).elim
  · exact d.cross_independent x hx y hy
  · exact independent_swap (d.cross_independent y hy x hx)
  · exact (hne (d.injectiveQ hx hy he)).elim

/-- Three equal-image protected points must repeat a point: two lie in one
injective arc. This is derived by the literal two-arc pigeonhole argument. -/
theorem noTriple {x y z : Circle} (hx : x ∈ d.carrier) (hy : y ∈ d.carrier) (hz : z ∈ d.carrier)
    (hxy : γ x = γ y) (hxz : γ x = γ z) : x = y ∨ x = z ∨ y = z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  all_goals first
    | exact Or.inl (d.injectiveP hx hy hxy)
    | exact Or.inr (Or.inl (d.injectiveP hx hz hxz))
    | exact Or.inr (Or.inr (d.injectiveP hy hz (hxy.symm.trans hxz)))
    | exact Or.inl (d.injectiveQ hx hy hxy)
    | exact Or.inr (Or.inl (d.injectiveQ hx hz hxz))
    | exact Or.inr (Or.inr (d.injectiveQ hy hz (hxy.symm.trans hxz)))
end ControlledArcs

/-- Output data; every geometric and cutoff field is constructed below. -/
structure ProtectedCutoff (γ : Circle → Plane) (p q : Circle) where
  arcs : ControlledArcs γ p q
  α : Circle → ℝ
  smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ α
  range : ∀ z, α z ∈ Icc (0 : ℝ) 1
  zero_near_p : ∀ᶠ z in 𝓝 p, α z = 0
  zero_near_q : ∀ᶠ z in 𝓝 q, α z = 0
  one_outside : ∀ z ∉ arcs.carrier, α z = 1
  zero_compact : IsCompact {z | α z = 0}
  zero_subset : {z | α z = 0} ⊆ arcs.carrier
  protected_regular : ∀ z, α z = 0 → angularTangent γ z ≠ 0
  protected_transverse : ∀ x y, x ≠ y → α x = 0 → α y = 0 → γ x = γ y →
    LinearIndependent ℝ ![angularTangent γ x,angularTangent γ y]
  protected_noTriple : ∀ x y z, α x = 0 → α y = 0 → α z = 0 → γ x = γ y → γ x = γ z →
    x = y ∨ x = z ∨ y = z

/-- Construct a smooth cutoff with exact protected zero set inside controlled
actual arcs. Transverse tangent independence alone supplies the analytic local
geometry, so the construction also applies to any specified actual crossing γp=γq. -/
theorem exists_protectedCutoffData {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) {p q : Circle} (hpq : p ≠ q)
    (hli : LinearIndependent ℝ ![angularTangent γ p,angularTangent γ q]) :
    Nonempty (ProtectedCutoff γ p q) := by
  classical
  obtain ⟨d⟩ := exists_controlledArcs hγ hpq hli
  have hs : IsClosed ({p,q} : Set Circle) := isClosed_singleton.union isClosed_singleton
  have ht : IsClosed d.carrierᶜ := d.carrier_isOpen.isClosed_compl
  have hd : Disjoint ({p,q} : Set Circle) d.carrierᶜ := by
    apply Set.disjoint_left.mpr
    intro x hx hxc
    rcases hx with rfl | hx
    · exact hxc d.mem_carrier_p
    · have he := mem_singleton_iff.mp hx
      subst x
      exact hxc d.mem_carrier_q
  obtain ⟨f,hf0,hf1,hfrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (I := 𝓡 1) hs ht hd (n := (⊤ : ℕ∞))
  have hfp : ∀ᶠ z in 𝓝 p, f z = 0 := hf0.filter_mono (nhds_le_nhdsSet (by simp))
  have hfq : ∀ᶠ z in 𝓝 q, f z = 0 := hf0.filter_mono (nhds_le_nhdsSet (by simp))
  have hsub : {z | f z = 0} ⊆ d.carrier := by
    intro z hz
    by_contra hn
    have he := hf1.self_of_nhdsSet z hn
    rw [hz] at he
    norm_num at he
  exact ⟨{
    arcs := d
    α := f
    smooth := f.contMDiff
    range := hfrange
    zero_near_p := hfp
    zero_near_q := hfq
    one_outside := fun z hz => hf1.self_of_nhdsSet z hz
    zero_compact := (isClosed_eq f.contMDiff.continuous continuous_const).isCompact
    zero_subset := hsub
    protected_regular := fun z hz => d.tangent_nonzero (hsub hz)
    protected_transverse := fun x y hxy hx hy he => d.transverse (hsub hx) (hsub hy) hxy he
    protected_noTriple := fun x y z hx hy hz hxy hxz => d.noTriple (hsub hx) (hsub hy) (hsub hz) hxy hxz }⟩

/-- Direct analytic API for relative perturbation: all zero-set properties are
proved from the actual input crossing tangents, not supplied as hypotheses. -/
theorem exists_protected_cutoff {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) {p q : Circle} (hpq : p ≠ q)
    (hli : LinearIndependent ℝ ![angularTangent γ p,angularTangent γ q]) :
    ∃ α : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ α ∧
      (∀ᶠ z in 𝓝 p, α z = 0) ∧ (∀ᶠ z in 𝓝 q, α z = 0) ∧
      IsCompact {z | α z = 0} ∧ (∀ z, α z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, α z = 0 → angularTangent γ z ≠ 0) ∧
      (∀ x y, x ≠ y → α x = 0 → α y = 0 → γ x = γ y →
        LinearIndependent ℝ ![angularTangent γ x,angularTangent γ y]) ∧
      (∀ x y z, α x = 0 → α y = 0 → α z = 0 → γ x = γ y → γ x = γ z →
        x = y ∨ x = z ∨ y = z) := by
  obtain ⟨d⟩ := exists_protectedCutoffData hγ hpq hli
  exact ⟨d.α,d.smooth,d.zero_near_p,d.zero_near_q,d.zero_compact,d.range,
    d.protected_regular,d.protected_transverse,d.protected_noTriple⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.ProtectedCrossingArcs



