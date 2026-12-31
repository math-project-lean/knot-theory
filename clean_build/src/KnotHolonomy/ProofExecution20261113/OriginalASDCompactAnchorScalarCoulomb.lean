import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention KnotHolonomy.Dots.Development SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113 ChernSimonsFunctional SourceMarkedFamilyAlignment SourceGenericRealTimeInverse Task0606TimeConvolution ContinuousLinearMap
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb

universe u v w z s

def original_rc_compact_scalar_graph_has_physical_poincare_and_exact_weak_inverseExpected : Prop :=
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (_hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let A := fun s : Bool => if s then
    SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let T := fun s : Bool =>
    minimalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth
  let D := fun s : Bool =>
    nativeClosedGraph K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth

  let cartan := referenceStabilizerH K hnu z₀
  ∀ (s : Bool) (X : Type u) (Y : Type v)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y],
  ∀ (lift : X →L[ℝ] D s) (d : X →L[ℝ] Y) (e : Y →ₗᵢ[ℝ] E),
  let i := (nativeGraphValue K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth).comp lift
  Function.Injective i →
  (∀ x : X, (i x,e (d x)) ∈ (T s).graph) →
  (s = false → cartan ∈ Set.range i) →
  ∀ C : ℝ, 0 < C →
  (∀ x : X, ‖x‖ ≤ C * (‖i x‖ + ‖d x‖)) →
  let Z := (d.ker.map i.toLinearMap)ᗮ
  let X₀ := Z.comap i.toLinearMap
  IsCompactOperator (i : X → E) ∧ FiniteDimensional ℝ d.ker ∧
  (s = true → d.ker = ⊥) ∧
  (s = false → d.ker.map i.toLinearMap = ℝ ∙ cartan) ∧
  IsClosed (Z : Set E) ∧ IsClosed (X₀ : Set X) ∧
  (∃ C₀ > (0 : ℝ), ∀ x : X, x ∈ X₀ → ‖x‖ ≤ C₀ * ‖d x‖) ∧
  ∃ R : Z →L[ℝ] X,
    (∀ f : Z, R f ∈ X₀ ∧
      ∀ v : X, inner ℝ (d (R f)) (d v) = inner ℝ (f : E) (i v)) ∧
    ∀ (f : Z) (x : X), x ∈ X₀ →
      (∀ v : X, inner ℝ (d x) (d v) = inner ℝ (f : E) (i v)) → x = R f

def original_two_hessian_graph_lifts_give_the_same_bounded_higher_scalar_inverseExpected : Prop :=
    ∀ (E : Type u) (X₁ : Type v) (Mid : Type w) (X : Type z) (F : Type s)
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
      [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    ∀ (T : E →ₗ.[ℝ] E) (i₁ : X₁ →L[ℝ] E) (im : Mid →L[ℝ] E)
      (ix : X →L[ℝ] E) (iy : F →L[ℝ] E)
      (embed : X →L[ℝ] X₁) (Rw : F →L[ℝ] X₁) (L : X →L[ℝ] F),
      Function.Injective ix → Function.Injective iy → ix = i₁.comp embed →
      (∀ f : F, ∃ v : E, (i₁ (Rw f),v) ∈ T.graph ∧ (v,iy f) ∈ T.graph) →
      (∀ (v : E) (f : F), (v,iy f) ∈ T.graph → ∃ z : Mid, im z = v) →
      (∀ (u : E) (z : Mid), (u,im z) ∈ T.graph → ∃ x : X, ix x = u) →
      (∀ x : X, ∃ v : E, (ix x,v) ∈ T.graph ∧ (v,iy (L x)) ∈ T.graph) →
      (∀ u : X₁, (∃ v : E, (i₁ u,v) ∈ T.graph ∧ (v,0) ∈ T.graph) → u = 0) →
    ∃ inv : X ≃L[ℝ] F,
      inv.toContinuousLinearMap = L ∧
      (∀ f : F, ix (inv.symm f) = i₁ (Rw f)) ∧
      (∀ f : F, ∃ v : E, (ix (inv.symm f),v) ∈ T.graph ∧ (v,iy f) ∈ T.graph) ∧
      (∃ C > (0 : ℝ), ∀ f : F, ‖inv.symm f‖ ≤ C * ‖f‖)

def original_exponential_gauge_has_an_exact_local_coulomb_retractionExpected : Prop :=
    ∀ (A : Type u) (X : Type v) (F : Type w)
      [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    ∀ (act : A × X → A) (gauge : A →L[ℝ] F) (L : X ≃L[ℝ] F) (O : Set (A × X)),
      IsOpen O → (0,0) ∈ O → ContDiffOn ℝ ∞ act O →
      (∀ a : A, (a,0) ∈ O → act (a,0) = a) →
      HasFDerivAt (fun z : A × X => gauge (act z))
        ((gauge.comp (ContinuousLinearMap.fst ℝ A X)) -
          (L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ A X))) (0,0) →
    ∃ (U : Set A) (V : Set X) (sig : A → X),
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧ sig 0 = 0 ∧
      MapsTo sig U V ∧ ContDiffOn ℝ ∞ sig U ∧
      (∀ a ∈ U, ∀ x ∈ V, (a,x) ∈ O ∧ (gauge (act (a,x)) = 0 ↔ x = sig a)) ∧
      HasFDerivAt sig (L.symm.toContinuousLinearMap.comp gauge) 0 ∧
      let r := fun a : A => act (a,sig a)
      ContDiffOn ℝ ∞ r U ∧ MapsTo r U U ∧
      (∀ a ∈ U, gauge (r a) = 0 ∧ (r a = a ↔ gauge a = 0))


private theorem graph_functional {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ.[ℝ] E) {u v w : E} (h : (u,v) ∈ T.graph) (k : (u,w) ∈ T.graph) : v = w := by
  obtain ⟨x,hx,hTx⟩ := T.mem_graph_iff.mp h
  obtain ⟨y,hy,hTy⟩ := T.mem_graph_iff.mp k
  have he : x = y := Subtype.ext (hx.trans hy.symm)
  exact hTx.symm.trans ((congrArg T he).trans hTy)

run_cmd Lean.logInfo "AGY26:HIGHER_INVERSE_BEGIN_NOT_PASS"
theorem original_two_hessian_graph_lifts_give_the_same_bounded_higher_scalar_inverse :
    original_two_hessian_graph_lifts_give_the_same_bounded_higher_scalar_inverseExpected.{u,v,w,z,s} := by
  intro E X₁ Mid X F _ _ _ _ _ _ _ _ _ _ _ _ T i₁ im ix iy embed Rw L
    hix hiy hemb hw hm hx hL hz
  have hzero (x : X) (h : L x = 0) : x = 0 := by
    obtain ⟨v,hv,hv'⟩ := hL x
    have he : embed x = 0 := hz (embed x) ⟨v, by simpa only [hemb, ContinuousLinearMap.comp_apply] using hv,
      by simpa only [h, map_zero] using hv'⟩
    apply hix
    rw [hemb, ContinuousLinearMap.comp_apply, he, map_zero, map_zero]
  have hinj : Injective L := by
    intro x y h
    exact sub_eq_zero.mp (hzero (x-y) (by rw [map_sub,h,sub_self]))
  have hsurj : Surjective L := by
    intro f
    obtain ⟨v,hu,hv⟩ := hw f
    obtain ⟨a,ha⟩ := hm v f hv
    obtain ⟨x,hxx⟩ := hx (i₁ (Rw f)) a (by simpa only [ha] using hu)
    refine ⟨x, hiy ?_⟩
    obtain ⟨w,hw₁,hw₂⟩ := hL x
    have he : w = v := graph_functional T (by simpa only [hxx] using hw₁) hu
    exact graph_functional T (by simpa only [he] using hw₂) hv
  let inv := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have hvalue (f : F) : ix (inv.symm f) = i₁ (Rw f) := by
    obtain ⟨v,hu,hv⟩ := hw f
    obtain ⟨w,hw₁,hw₂⟩ := hL (inv.symm f)
    have hLf : L (inv.symm f) = f := inv.apply_symm_apply f
    have hdiff : embed (inv.symm f) - Rw f = 0 := by
      apply hz
      refine ⟨w-v, ?_, ?_⟩
      · have hd := T.graph.sub_mem hw₁ hu
        simpa only [Prod.mk_sub_mk, map_sub, hemb, ContinuousLinearMap.comp_apply] using hd
      · have hd := T.graph.sub_mem hw₂ hv
        simpa only [Prod.mk_sub_mk, hLf, sub_self] using hd
    rw [hemb, ContinuousLinearMap.comp_apply, sub_eq_zero.mp hdiff]
  refine ⟨inv,rfl,hvalue,?_,?_,?_,?_⟩
  · intro f
    obtain ⟨v,hu,hv⟩ := hw f
    exact ⟨v,by simpa only [hvalue] using hu,hv⟩
  · exact ‖inv.symm.toContinuousLinearMap‖ + 1
  · positivity
  · intro f
    exact (inv.symm.toContinuousLinearMap.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))
run_cmd Lean.logInfo "AGY26:HIGHER_INVERSE_END_NOT_PASS"

section ScalarGram
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private def graphGram (P J : V →L[ℝ] H) : V →L[ℝ] V :=
  P.adjoint.comp P + J.adjoint.comp J
private theorem graphGram_inner (P J : V →L[ℝ] H) (u v : V) :
    inner ℝ (graphGram P J u) v = inner ℝ (P u) (P v) + inner ℝ (J u) (J v) := by
  change inner ℝ (P.adjoint (P u) + J.adjoint (J u)) v = _
  rw [inner_add_left,adjoint_inner_left,adjoint_inner_left]

private theorem graphGram_equiv (P J : V →L[ℝ] H)
    (c : ℝ) (hc : 0 < c) (hb : ∀ v : V, ‖v‖ ≤ c * (‖P v‖ + ‖J v‖)) :
    ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = graphGram P J := by
  let t : ℝ := (2 * c ^ 2)⁻¹
  have ht : 0 < t := inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hc))
  have hcoer (v : V) : t * ‖v‖ * ‖v‖ ≤ inner ℝ (graphGram P J v) v := by
    rw [graphGram_inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    have h := sq_le_sq₀ (norm_nonneg v) (mul_nonneg hc.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) |>.mpr (hb v)
    dsimp only [t]
    have hd : 0 < 2 * c ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hc)
    apply (mul_le_mul_iff_right₀ hd).mp
    have hi : (2 * c ^ 2) * ((2 * c ^ 2)⁻¹ * ‖v‖ * ‖v‖) = ‖v‖ ^ 2 := by
      field_simp
    rw [hi]
    nlinarith [sq_nonneg (‖P v‖ - ‖J v‖),sq_nonneg c]
  have hbound (v : V) : t * ‖v‖ ≤ ‖graphGram P J v‖ := by
    by_cases hv : 0 < ‖v‖
    · exact (mul_le_mul_iff_left₀ hv).mp ((hcoer v).trans (real_inner_le_norm _ _))
    · have hz : v = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hv) (norm_nonneg _))
      simp [hz]
  have hanti : AntilipschitzWith t⁻¹.toNNReal (graphGram P J) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro v
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr ht.le)]
    exact (le_inv_mul_iff₀ ht).mpr (hbound v)
  have hclosed : IsClosed ((graphGram P J).range : Set V) :=
    hanti.isClosed_range (graphGram P J).uniformContinuous
  have hrange : (graphGram P J).range = ⊤ := by
    letI := hclosed.completeSpace_coe
    rw [← (graphGram P J).range.orthogonal_orthogonal]
    rw [Submodule.eq_top_iff']
    intro v w hw
    have hz : w = 0 := by
      have he : inner ℝ (graphGram P J w) w = 0 := hw _ ⟨w,rfl⟩
      have hh := hcoer w
      rw [he] at hh
      have hn : ‖w‖ = 0 := by
        have hh' : ‖w‖ * ‖w‖ ≤ 0 := (mul_le_mul_iff_right₀ ht).mp (by nlinarith only [hh])
        nlinarith [norm_nonneg w]
      exact norm_eq_zero.mp hn
    subst w
    exact inner_zero_left _
  have hker : (graphGram P J).ker = ⊥ := LinearMap.ker_eq_bot.mpr hanti.injective
  exact ⟨ContinuousLinearEquiv.ofBijective (graphGram P J) hker hrange,rfl⟩

end ScalarGram


private theorem weak_inverse_from_physical_poincare
    {E X Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (i : X →L[ℝ] E) (d : X →L[ℝ] Y)
    (hfd : FiniteDimensional ℝ (d.ker.map i.toLinearMap))
    (c : ℝ) (hc : 0 < c)
    (hb : ∀ x : X, x ∈ ((d.ker.map i.toLinearMap)ᗮ).comap i.toLinearMap → ‖x‖ ≤ c * ‖d x‖) :
    let Z := (d.ker.map i.toLinearMap)ᗮ
    let X₀ := Z.comap i.toLinearMap
    ∃ R : Z →L[ℝ] X,
      (∀ f : Z, R f ∈ X₀ ∧ ∀ v : X, inner ℝ (d (R f)) (d v) = inner ℝ (f : E) (i v)) ∧
      ∀ (f : Z) (x : X), x ∈ X₀ →
        (∀ v : X, inner ℝ (d x) (d v) = inner ℝ (f : E) (i v)) → x = R f := by
  classical
  let K := d.ker.map i.toLinearMap
  let Z := Kᗮ
  let X₀ := Z.comap i.toLinearMap
  have hclosed : IsClosed (X₀ : Set X) := K.isClosed_orthogonal.preimage i.continuous
  letI : CompleteSpace X₀ := hclosed.completeSpace_coe
  letI : FiniteDimensional ℝ K := hfd
  let P : X₀ →L[ℝ] Y := d.comp X₀.subtypeL
  let J : X₀ →L[ℝ] E := i.comp X₀.subtypeL
  obtain ⟨e,he⟩ := graphGram_equiv P 0 c hc (by
    intro x
    change ‖(x : X)‖ ≤ c * (‖d x‖ + ‖(0 : Y)‖)
    simpa only [norm_zero,add_zero] using hb x x.property)
  let S : Z →L[ℝ] X₀ := e.symm.toContinuousLinearMap.comp (J.adjoint.comp Z.subtypeL)
  let R : Z →L[ℝ] X := X₀.subtypeL.comp S
  have hS (f : Z) (v : X₀) : inner ℝ (d (R f)) (d (v : X)) = inner ℝ (f : E) (i (v : X)) := by
    have h : graphGram P 0 (S f) = J.adjoint (f : E) := by
      rw [← he]
      exact e.apply_symm_apply _
    have hi := graphGram_inner P 0 (S f) v
    rw [h,adjoint_inner_left] at hi
    change inner ℝ (f : E) (i (v : X)) = inner ℝ (d (R f)) (d (v : X)) + inner ℝ (0 : Y) 0 at hi
    simpa only [inner_zero_left,add_zero] using hi.symm
  have hweak (f : Z) (v : X) : inner ℝ (d (R f)) (d v) = inner ℝ (f : E) (i v) := by
    obtain ⟨k,hk,horth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) (i v)
    obtain ⟨w,hw,hwk⟩ := hk
    change i w = k at hwk
    have hdw : d w = 0 := hw
    have h0 : v-w ∈ X₀ := by
      change i (v-w) ∈ Z
      simpa only [map_sub,hwk] using horth
    have h := hS f ⟨v-w,h0⟩
    have hfk : inner ℝ (f : E) (i w) = 0 := by
      exact (real_inner_comm _ _).trans (f.property _ ⟨w,hw,rfl⟩)
    simpa only [map_sub,hdw,sub_zero,inner_sub_right,hfk,sub_zero] using h
  refine ⟨R,fun f => ⟨(S f).property,hweak f⟩,?_⟩
  intro f x hx hxf
  have hinner : inner ℝ (d (x-R f)) (d (x-R f)) = 0 := by
    have he : inner ℝ (d x - d (R f)) (d (x-R f)) = 0 := by
      rw [inner_sub_left,hxf,hweak,sub_self]
    simpa only [← map_sub] using he
  have hd : d (x-R f) = 0 := inner_self_eq_zero.mp hinner
  have hn := hb (x-R f) (X₀.sub_mem hx (S f).property)
  rw [hd,norm_zero,mul_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))


run_cmd Lean.logInfo "AGY26:PHYSICAL_SCALAR_BEGIN_NOT_PASS"
theorem original_rc_compact_scalar_graph_has_physical_poincare_and_exact_weak_inverse :
    original_rc_compact_scalar_graph_has_physical_poincare_and_exact_weak_inverseExpected.{u,v} := by
  classical
  intro m hm n hnu hlarge z₀ lambda hlo K E A T D cartan s X Y _ _ _ _ _ _ lift d e i
    hi hgraph hcart C hC hnorm Z X₀
  have hcompact : IsCompactOperator (i : X → E) :=
    (OriginalASDEndHessianCylinderParametrix.end_adjoint_and_compact
      m hm n hnu hlarge z₀ lambda s).2.comp_clm lift
  obtain ⟨hne,hR,hS⟩ := OriginalASDEndHessianCylinderParametrix.CartanDetails.end_kernel_values
    m hm n hnu hlarge z₀ lambda hlo
  have hkernel (x : X) : d x = 0 ↔ (i x,0) ∈ (T s).graph := by
    constructor
    · intro hx
      simpa only [hx,map_zero] using hgraph x
    · intro hx
      have hz := graph_functional (T s) (hgraph x) hx
      exact e.injective (hz.trans e.map_zero.symm)
  have htrue (hs : s = true) : d.ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro x y hxy
    change d x = d y at hxy
    apply sub_eq_zero.mp
    apply hi
    have hd : d (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    have hh : (i (x-y),0) ∈ (T true).graph := by simpa only [hs] using (hkernel _).mp hd
    have hz := (hS _).mp hh
    simpa only [map_zero] using hz
  have hfalse (hs : s = false) : d.ker.map i.toLinearMap = ℝ ∙ cartan := by
    apply le_antisymm
    · rintro u ⟨x,hx,rfl⟩
      have hg : (i x,0) ∈ (T false).graph := by simpa only [hs] using (hkernel x).mp hx
      obtain ⟨c,hc⟩ := (hR _).mp hg
      change i x ∈ ℝ ∙ cartan
      change i x = c • cartan at hc
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    · apply Submodule.span_le.mpr
      intro a ha
      have ha0 : a = cartan := Set.mem_singleton_iff.mp ha
      subst a
      obtain ⟨x,hx⟩ := hcart hs
      refine ⟨x,?_,hx⟩
      apply (hkernel x).mpr
      rw [hx,hs]
      exact (hR _).mpr ⟨1,by change cartan = 1 • cartan; rw [one_smul]⟩
  have himfd : FiniteDimensional ℝ (d.ker.map i.toLinearMap) := by
    have hle : d.ker.map i.toLinearMap ≤ ℝ ∙ cartan := by
      rintro u ⟨x,hx,rfl⟩
      change i x ∈ ℝ ∙ cartan
      have hg := (hkernel x).mp hx
      cases s
      · obtain ⟨a,ha⟩ := (hR _).mp hg
        change i x = a • cartan at ha
        rw [ha]
        exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
      · have he : i x = 0 := (hS _).mp hg
        rw [he]
        exact Submodule.zero_mem _
    exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  let ik : d.ker →ₗ[ℝ] d.ker.map i.toLinearMap :=
    { toFun := fun x => ⟨i x,⟨x,x.property,rfl⟩⟩
      map_add' := by intros; apply Subtype.ext; exact i.map_add _ _
      map_smul' := by intros; apply Subtype.ext; exact i.map_smul _ _ }
  letI := himfd
  have hfd : FiniteDimensional ℝ d.ker := FiniteDimensional.of_injective ik (by
    intro x y h
    exact Subtype.ext (hi (congrArg Subtype.val h)))
  have hzclosed : IsClosed (Z : Set E) := (d.ker.map i.toLinearMap).isClosed_orthogonal
  have hxclosed : IsClosed (X₀ : Set X) := hzclosed.preimage i.continuous
  obtain ⟨eta,heta,hgap⟩ := OriginalASDEndHessianCylinderParametrix.end_positive_gap
    m hm n hnu hlarge z₀ lambda s
  have hbound (x : X) (hx : x ∈ X₀) : ‖i x‖ ≤ eta⁻¹ * ‖d x‖ := by
    obtain ⟨u,hu,hTu⟩ := (T s).mem_graph_iff.mp (hgraph x)
    have horth (v : (T s).domain) (hv : T s v = 0) :
        inner ℝ (u : E) (v : E) = 0 := by
      have hg : ((v : E),0) ∈ (T s).graph := by simpa only [hv] using (T s).mem_graph v
      have hmem : (v : E) ∈ d.ker.map i.toLinearMap := by
        cases s
        · rw [hfalse rfl]
          obtain ⟨a,ha⟩ := (hR _).mp hg
          rw [ha]
          exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
        · rw [(hS _).mp hg]
          exact Submodule.zero_mem _
      have hh := hx _ hmem
      change inner ℝ (v : E) (i x) = 0 at hh
      rw [hu]
      exact (real_inner_comm _ _).trans hh
    have hh : eta * ‖(u : E)‖ ≤ ‖T s u‖ := hgap u horth
    rw [hu,hTu] at hh
    change eta * ‖i x‖ ≤ ‖e (d x)‖ at hh
    rw [e.norm_map] at hh
    exact (le_inv_mul_iff₀ heta).mpr hh
  let c := C * (eta⁻¹ + 1)
  have hc : 0 < c := mul_pos hC (by positivity)
  have hb (x : X) (hx : x ∈ X₀) : ‖x‖ ≤ c * ‖d x‖ := by
    calc
      ‖x‖ ≤ C * (‖i x‖ + ‖d x‖) := hnorm x
      _ ≤ C * (eta⁻¹ * ‖d x‖ + ‖d x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hbound x hx) le_rfl) hC.le
      _ = c * ‖d x‖ := by dsimp only [c]; ring
  refine ⟨hcompact,hfd,htrue,hfalse,hzclosed,hxclosed,⟨c,hc,hb⟩,?_⟩
  exact weak_inverse_from_physical_poincare i d himfd c hc hb
run_cmd Lean.logInfo "AGY26:PHYSICAL_SCALAR_END_NOT_PASS"

-- Reused elementary implicit graph argument from the verified AGY24 source; no extra import.
private theorem smooth_implicit_graph {A Z : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (g : A × Z → Z) (O : Set (A × Z)) (hO : IsOpen O) (h0 : (0,0) ∈ O)
    (hg : ContDiffOn ℝ ∞ g O) (hg0 : g (0,0) = 0)
    (hi : ((fderiv ℝ g (0,0)).comp (ContinuousLinearMap.inr ℝ A Z)).IsInvertible) :
    ∃ (U : Set A) (V : Set Z) (ψ : A → Z),
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧ ψ 0 = 0 ∧ MapsTo ψ U V ∧
      ContDiffOn ℝ ∞ ψ U ∧
      (∀ p ∈ U, ∀ q ∈ V, (p,q) ∈ O ∧ (g (p,q) = 0 ↔ q = ψ p)) ∧
      ∀ p ∈ U,
        ((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inr ℝ A Z)).IsInvertible ∧
        HasFDerivAt ψ
          (-(((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inr ℝ A Z)).inverse.comp
             ((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inl ℝ A Z)))) p := by
  classical
  have hbase : ContDiffAt ℝ ∞ g (0,0) := hg.contDiffAt (hO.mem_nhds h0)
  let ψ := hbase.implicitFunction (by simp) hi
  have hp0 : ψ 0 = 0 := hbase.implicitFunction_apply_self (by simp) hi
  have hpc : ContinuousAt ψ 0 := (hbase.contDiffAt_implicitFunction (by simp) hi).continuousAt
  have hpe : ∀ᶠ z in 𝓝 ((0:A),(0:Z)), g z = 0 ↔ z.2 = ψ z.1 := by
    filter_upwards [hbase.eventually_apply_eq_iff_implicitFunction (by simp) hi] with z hz
    simpa only [hg0, eq_comm] using hz
  have hcont : ContinuousAt (fun z : A × Z =>
      (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ A Z)) (0,0) := by
    have := hbase.continuousAt_fderiv (by simp)
    fun_prop
  have hei := hcont.tendsto.eventually hi.eventually_nhds
  have hall : {z : A × Z | z ∈ O ∧ (g z = 0 ↔ z.2 = ψ z.1) ∧
      ((fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ A Z)).IsInvertible} ∈ 𝓝 (0,0) := by
    filter_upwards [hO.mem_nhds h0, hpe, hei] with z hz he hi
    exact ⟨hz,he,hi⟩
  obtain ⟨U₀,V,hU₀,h0U₀,hV,h0V,hrect⟩ := mem_nhds_prod_iff'.mp hall
  have hsmall : U₀ ∩ ψ ⁻¹' V ∈ 𝓝 (0:A) :=
    inter_mem (hU₀.mem_nhds h0U₀) (hpc.tendsto (by simpa [hp0] using hV.mem_nhds h0V))
  obtain ⟨U,hsub,hU,h0U⟩ := mem_nhds_iff.mp hsmall
  have hmap : MapsTo ψ U V := fun p hp => (hsub hp).2
  have hgraph (p : A) (hp : p ∈ U) (q : Z) (hq : q ∈ V) :
      (p,q) ∈ O ∧ (g (p,q) = 0 ↔ q = ψ p) :=
    (hrect (show (p,q) ∈ U₀ ×ˢ V from ⟨(hsub hp).1,hq⟩)).imp_right And.left
  have hlocal (p : A) (hp : p ∈ U) :
      ContDiffAt ℝ ∞ ψ p ∧
      HasFDerivAt ψ
        (-(((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inr ℝ A Z)).inverse.comp
          ((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inl ℝ A Z)))) p := by
    have hpt := hgraph p hp (ψ p) (hmap hp)
    have hz : g (p,ψ p) = 0 := hpt.2.mpr rfl
    have hc : ContDiffAt ℝ ∞ g (p,ψ p) := hg.contDiffAt (hO.mem_nhds hpt.1)
    have hj := (hrect (show (p,ψ p) ∈ U₀ ×ˢ V from ⟨(hsub hp).1,hmap hp⟩)).2.2
    let τ := hc.implicitFunction (by simp) hj
    have ht : τ p = ψ p := hc.implicitFunction_apply_self (by simp) hj
    have htc : ContinuousAt τ p := (hc.contDiffAt_implicitFunction (by simp) hj).continuousAt
    have hτV : ∀ᶠ a in 𝓝 p, τ a ∈ V := htc.tendsto (by simpa [ht] using hV.mem_nhds (hmap hp))
    have heq : ψ =ᶠ[𝓝 p] τ := by
      filter_upwards [hU.mem_nhds hp, hτV,
        hc.eventually_apply_implicitFunction (by simp) hj] with a ha hta hga
      exact ((hgraph a ha (τ a) hta).2.mp (hga.trans hz)).symm
    exact ⟨(hc.contDiffAt_implicitFunction (by simp) hj).congr_of_eventuallyEq heq,
      (hc.hasStrictFDerivAt_implicitFunction (by simp) hj).hasFDerivAt.congr_of_eventuallyEq heq⟩
  refine ⟨U,V,ψ,hU,hV,h0U,h0V,hp0,hmap,?_,hgraph,?_⟩
  · intro p hp
    exact (hlocal p hp).1.contDiffWithinAt
  · intro p hp
    exact ⟨(hrect (show (p,ψ p) ∈ U₀ ×ˢ V from ⟨(hsub hp).1,hmap hp⟩)).2.2, (hlocal p hp).2⟩





run_cmd Lean.logInfo "AGY26:COULOMB_RETRACTION_BEGIN_NOT_PASS"
theorem original_exponential_gauge_has_an_exact_local_coulomb_retraction :
    original_exponential_gauge_has_an_exact_local_coulomb_retractionExpected.{u,v,w} := by
  classical
  intro A X F _ _ _ _ _ _ _ _ _ act gauge L O hO h0 hact hid hder
  let B : A →L[ℝ] X := L.symm.toContinuousLinearMap.comp gauge
  let g : A × X → X := fun p => L.symm (gauge (act p))
  have hg : ContDiffOn ℝ ∞ g O :=
    L.symm.contDiff.comp_contDiffOn (gauge.contDiff.comp_contDiffOn hact)
  have hg0 : g (0,0) = 0 := by
    change L.symm (gauge (act (0,0))) = 0
    rw [hid 0 h0,map_zero,map_zero]
  have hdg : HasFDerivAt g
      (B.comp (ContinuousLinearMap.fst ℝ A X) - ContinuousLinearMap.snd ℝ A X) (0,0) := by
    have h := L.symm.toContinuousLinearMap.hasFDerivAt.comp (0,0) hder
    change HasFDerivAt g (L.symm.toContinuousLinearMap.comp
      (gauge.comp (ContinuousLinearMap.fst ℝ A X) -
        L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ A X))) (0,0) at h
    have he : B.comp (ContinuousLinearMap.fst ℝ A X) - ContinuousLinearMap.snd ℝ A X =
        L.symm.toContinuousLinearMap.comp (gauge.comp (ContinuousLinearMap.fst ℝ A X) -
          L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ A X)) := by
      ext p <;> simp [B]
    rw [← he] at h
    exact h
  have hright : (fderiv ℝ g (0,0)).comp (ContinuousLinearMap.inr ℝ A X) =
      (ContinuousLinearEquiv.neg ℝ : X ≃L[ℝ] X).toContinuousLinearMap := by
    rw [hdg.fderiv]
    ext x
    simp
  have hleft : (fderiv ℝ g (0,0)).comp (ContinuousLinearMap.inl ℝ A X) = B := by
    rw [hdg.fderiv]
    ext a
    simp
  have hi : ((fderiv ℝ g (0,0)).comp (ContinuousLinearMap.inr ℝ A X)).IsInvertible :=
    ⟨ContinuousLinearEquiv.neg ℝ,hright.symm⟩
  obtain ⟨W,V,sig,hW,hV,h0W,h0V,hs0,hmap,hs,hgraph,hds⟩ :=
    smooth_implicit_graph g O hO h0 hg hg0 hi
  have heq (a : A) (ha : a ∈ W) (x : X) (hx : x ∈ V) :
      (a,x) ∈ O ∧ (gauge (act (a,x)) = 0 ↔ x = sig a) := by
    refine ⟨(hgraph a ha x hx).1,?_⟩
    have he : g (a,x) = 0 ↔ gauge (act (a,x)) = 0 := by
      change L.symm (gauge (act (a,x))) = 0 ↔ _
      exact L.symm.map_eq_zero_iff
    exact he.symm.trans (hgraph a ha x hx).2
  have hds0 : HasFDerivAt sig B 0 := by
    have h := (hds 0 h0W).2
    rw [hs0,hright,hleft,ContinuousLinearMap.inverse_equiv] at h
    convert h using 1
    ext a
    simp
  let r : A → A := fun a => act (a,sig a)
  have hr : ContDiffOn ℝ ∞ r W :=
    hact.comp (contDiffOn_id.prodMk hs) (fun a ha => (heq a ha (sig a) (hmap ha)).1)
  have hrzero (a : A) (ha : a ∈ W) : gauge (r a) = 0 :=
    (heq a ha (sig a) (hmap ha)).2.mpr rfl
  have hfixed (a : A) (ha : a ∈ W) : r a = a ↔ gauge a = 0 := by
    constructor
    · intro h
      rw [← h]
      exact hrzero a ha
    · intro h
      have hσ : (0 : X) = sig a := (heq a ha 0 h0V).2.mp (by
        rw [hid a (heq a ha 0 h0V).1]
        exact h)
      change act (a,sig a) = a
      rw [← hσ]
      exact hid a (heq a ha 0 h0V).1
  have hr0 : r 0 = 0 := (hfixed 0 h0W).mpr gauge.map_zero
  let U := W ∩ r ⁻¹' W
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    exact inter_mem (hW.mem_nhds ha.1)
      ((hr.continuousOn.continuousAt (hW.mem_nhds ha.1)).preimage_mem_nhds (hW.mem_nhds ha.2))
  have h0U : (0 : A) ∈ U := ⟨h0W,by change r 0 ∈ W; rw [hr0]; exact h0W⟩
  refine ⟨U,V,sig,hU,hV,h0U,h0V,hs0,fun a ha => hmap ha.1,
    hs.mono (fun a ha => ha.1),fun a ha => heq a ha.1,hds0,
    hr.mono (fun a ha => ha.1),?_,?_⟩
  · intro a ha
    refine ⟨ha.2,?_⟩
    change r (r a) ∈ W
    rw [(hfixed (r a) ha.2).mpr (hrzero a ha.1)]
    exact ha.2
  · intro a ha
    exact ⟨hrzero a ha.1,hfixed a ha.1⟩
run_cmd Lean.logInfo "AGY26:COULOMB_RETRACTION_END_NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
