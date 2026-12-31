import KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalScalarLowGraphHasBothActualCompactBodySlots
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeReferenceCompactness
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollaredCommonDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Family.KnotComplement
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Dots.Development.FixedConeBridge ReferenceConnection ManifoldConnections KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix.GraphGap
open Module CovariantSobolev KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 560000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl
universe u

section Boundary
variable (L : Representative)
    (B : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection L)
def fullGraph {ν : ℝ} (hν : 0 < ν) (z₀ : Circle) :
    ClosedSubmodule ℝ (FixedCone.H L ν × FixedCone.H L ν) :=
  ⟨(minimalHessian L hν z₀ B.val B.property.1 B.property.2).graph,
    minimalHessian_isClosed L hν z₀ B.val B.property.1 B.property.2⟩

theorem fullCompact {ν : ℕ} (hν : 0 < (ν : ℝ)) (z₀ : Circle)
    (ell : ℕ) (omega : ℝ) (he : (ν : ℝ) * omega = (ell : ℝ))
    (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hs : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hn : NativeCollarNormalForm L B.val omega β R) :
    IsCompactOperator (closedGraphValue (fullGraph L B hν z₀)) := by
  let q : ℚ := (ell : ℚ) / ν
  have hq : (q : ℝ) = omega := by
    dsimp [q]
    push_cast
    apply (div_eq_iff hν.ne').mpr
    rw [mul_comm, he]
  have hc := nativeReferenceRationalGraphValue_isCompact L
    (Nat.ne_of_gt (Nat.cast_pos.mp hν)) ell z₀
    (Classical.choice (complement_nonempty L)) q (by rw [hq, he])
  rw [hq] at hc
  have hD := native_collared_minimal_domain_eq_reference L hν z₀
    B.val B.property.1 B.property.2 omega β hs R hR hn
  obtain ⟨C,hC₁,hC⟩ := native_collared_reference_graph_norm_equiv L hν z₀
    B.val B.property.1 B.property.2 omega β hs R hR hn
  obtain ⟨S, hS, hsub⟩ := hc.image_closedBall_subset_compact C
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (closedGraphValue (fullGraph L B hν z₀)).toLinearMap (show (0:ℝ) < 1 by norm_num)).mpr
  refine ⟨S, hS, ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  apply hsub
  let d := minimalHessian L hν z₀ B.val B.property.1 B.property.2
  let d₀ := minimalHessian L hν z₀ (referenceConnection L omega)
    (referenceConnection_mem_su2 L omega) (referenceConnection_contMDiff L omega)
  have hgr : (g.val.1, g.val.2) ∈ d.graph := g.property
  have hx : g.val.1 ∈ d.domain := LinearPMap.mem_domain_of_mem_graph hgr
  have hx₀ : g.val.1 ∈ d₀.domain := by
    change _ ∈ (minimalHessian L hν z₀ (referenceConnection L omega)
      (referenceConnection_mem_su2 L omega) (referenceConnection_contMDiff L omega)).domain
    rw [hD]
    exact hx
  have hsnd : g.val.2 = d ⟨g.val.1,hx⟩ := (LinearPMap.image_iff hx).mpr hgr
  refine ⟨⟨(g.val.1, d₀ ⟨g.val.1,hx₀⟩), d₀.mem_graph ⟨_,hx₀⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hg ⊢
  change max ‖g.val.1‖ ‖g.val.2‖ ≤ 1 at hg
  change max ‖g.val.1‖ ‖d₀ ⟨g.val.1,hx₀⟩‖ ≤ C
  apply (hC g.val.1 hx hx₀).1.trans
  rw [hsnd] at hg
  exact (mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ C)).trans (by simp)
end Boundary
theorem fullGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (G : ClosedSubmodule ℝ (E × E)) (M : ℝ)
    (hgap : ∀ g : G, g.val.1 ∈ (closedGraphValueKernel G).toSubmoduleᗮ →
      ‖g.val.1‖ ≤ M * ‖g.val.2‖) :
    ∀ x y : E, (x,y) ∈ G →
      ‖x - (closedGraphValueKernel G).toSubmodule.starProjection x‖ ≤ M * ‖y‖ := by
  let Z := (closedGraphValueKernel G).toSubmodule
  have hp (x : E) : (Z.starProjection x,0) ∈ G := Z.starProjection_apply_mem x
  intro x y hx
  have hv : (x - Z.starProjection x,y) ∈ G := by
    have hr := G.toSubmodule.sub_mem hx (hp x)
    change (x - Z.starProjection x, y - (0 : E)) ∈ G at hr
    simpa only [sub_zero] using hr
  have hw : x - Z.starProjection x ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal x
  exact hgap ⟨_,hv⟩ hw

section Energy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (D : Submodule ℝ E) [D.HasOrthogonalProjection]

def probe (a : ℝ) (x y : E) :=
  a^2 • (x - (2:ℝ) • D.starProjection x) + a • D.starProjection y

def flux (a : ℝ) (x y : E) : ℝ :=
  -(a^2) * ⟪y, x - (2:ℝ) • D.starProjection x⟫_ℝ -
    (a/2) * ⟪D.starProjection y,D.starProjection y⟫_ℝ +
    a^3 * ⟪x,x⟫_ℝ - (5*a^3/2) * ⟪D.starProjection x,D.starProjection x⟫_ℝ

def rate (a : ℝ) (x y z : E) : ℝ :=
  -(a^2) * (⟪y,y-(2:ℝ) • D.starProjection y⟫_ℝ + ⟪z,x-(2:ℝ) • D.starProjection x⟫_ℝ) -
    (a/2) * (⟪D.starProjection y,D.starProjection z⟫_ℝ + ⟪D.starProjection z,D.starProjection y⟫_ℝ) +
    a^3 * (⟪x,y⟫_ℝ + ⟪y,x⟫_ℝ) -
    (5*a^3/2) * (⟪D.starProjection x,D.starProjection y⟫_ℝ + ⟪D.starProjection y,D.starProjection x⟫_ℝ)

theorem rate_at (a : ℝ) {u v : ℝ → E} {t : ℝ} {z : E}
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v z t) :
    HasDerivAt (fun s => flux D a (u s) (v s)) (rate D a (u t) (v t) z) t := by
  have h₁ : HasDerivAt (fun s => D.starProjection (u s)) (D.starProjection (v t)) t :=
    D.starProjection.hasFDerivAt.comp_hasDerivAt t hu
  have h₂ : HasDerivAt (fun s => D.starProjection (v s)) (D.starProjection z) t :=
    D.starProjection.hasFDerivAt.comp_hasDerivAt t hv
  exact ((((hv.inner ℝ (hu.sub (h₁.const_smul (2:ℝ)))).const_mul (-(a^2))).sub
    ((h₂.inner ℝ h₂).const_mul (a/2))).add ((hu.inner ℝ hu).const_mul (a^3))).sub
      ((h₁.inner ℝ h₁).const_mul (5*a^3/2))

theorem pairProj (x y : E) :
    ⟪x,D.starProjection y⟫_ℝ = ⟪D.starProjection x,D.starProjection y⟫_ℝ := by
  have h : ⟪D.starProjection y,x-D.starProjection x⟫_ℝ = 0 :=
    D.sub_starProjection_mem_orthogonal x _ (D.starProjection_apply_mem y)
  rw [real_inner_comm, inner_sub_left] at h
  exact sub_eq_zero.mp h

theorem reflectNorm (x : E) : ‖x - (2:ℝ) • D.starProjection x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    pairProj D x x, real_inner_comm x (D.starProjection x), pairProj D x x, real_inner_self_eq_norm_sq]
  ring

theorem project_bound (x : E) : ‖D.starProjection x‖ ≤ ‖x‖ :=
  (D.starProjection.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) D.starProjection_norm_le)

theorem signedIdentity (a : ℝ) (x y z W : E) (q : ℝ)
    (hw : ∀ w, ⟪D.starProjection w,W⟫_ℝ = 0) (hq : ⟪x,W⟫_ℝ = q) :
    ⟪W - z - (2*(-a)) • y - (-a)^2 • x, probe D a x y⟫_ℝ - rate D a x y z =
    a^2 * (‖y‖^2 + a^2*‖x‖^2 + q - 2*a^2*‖x-D.starProjection x‖^2) := by
  simp only [probe, rate, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x W, hq, real_inner_comm (D.starProjection x) W,
      real_inner_comm (D.starProjection y) W, hw, hw, real_inner_comm x y,
      real_inner_comm x (D.starProjection x),pairProj D x x,pairProj D y x,
      pairProj D x y,pairProj D y y,pairProj D z y,
      real_inner_comm (D.starProjection x) (D.starProjection y),
      real_inner_comm (D.starProjection y) (D.starProjection z)]
  ring

theorem energy_rate (a : ℝ) (ha : 0 < a) (x y z W R : E) (q : ℝ)
    (hw : ∀ w, ⟪D.starProjection w,W⟫_ℝ = 0) (hq : ⟪x,W⟫_ℝ = q)
    (hgap : 2*a^2*‖x-D.starProjection x‖^2 ≤ q)
    (hr : R = W - z - (2*(-a)) • y - (-a)^2 • x) :
    rate D a x y z + a^2/2*(‖y‖^2+a^2*‖x‖^2) ≤ ‖R‖^2 := by
  have hh := signedIdentity D a x y z W q hw hq
  rw [← hr] at hh
  have htest : ‖probe D a x y‖ ≤ a^2*‖x‖+a*‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg a), Real.norm_of_nonneg ha.le,
      reflectNorm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (project_bound D y) ha.le)
  have hb := (real_inner_le_norm R (probe D a x y)).trans
    (mul_le_mul_of_nonneg_left htest (norm_nonneg R))
  linarith only [hh,hb,mul_le_mul_of_nonneg_left hgap (sq_nonneg a),
    sq_nonneg (‖R‖-a^2*‖x‖),sq_nonneg (‖R‖-a*‖y‖)]

theorem ramp_rate (a : ℝ) (ha : 0 < a) (x y z : E) (l g : ℝ)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hg : 0 ≤ g)
    (hr : rate D a x y z + a^2/2*(‖y‖^2+a^2*‖x‖^2) ≤ g) :
    2*l*flux D a x y + l^2*rate D a x y z ≤ g + 2*a^2*(1+a)*‖x‖^2 := by
  have hf : flux D a x y ≤ a^2*‖y‖*‖x‖ + a^3*‖x‖^2 := by
    have hh := real_inner_le_norm (-y) (x - (2:ℝ) • D.starProjection x)
    rw [inner_neg_left,norm_neg,reflectNorm] at hh
    simp only [flux,real_inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg a),
      show 0 ≤ a*‖D.starProjection y‖^2 by positivity,
      show 0 ≤ a^3*‖D.starProjection x‖^2 by positivity]
  have h₁ : l^2*g ≤ g := mul_le_of_le_one_left hg (by nlinarith)
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg l),h₁,
    mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*l by positivity),
    sq_nonneg (a*l*‖y‖-2*a*‖x‖), sq_nonneg (l*a^2*‖x‖),
    mul_le_of_le_one_left (show 0 ≤ a^3*‖x‖^2 by positivity) hl']

theorem integrate_rate {b c : ℝ} (hbc : b ≤ c) (F F' f : ℝ → ℝ)
    (hd : ∀ t ∈ Icc b c, HasDerivAt F (F' t) t)
    (hc : ContinuousOn F' (Icc b c))
    (hf : IntegrableOn f (Ioc b c)) (hm : ∀ t ∈ Icc b c, F' t ≤ f t) :
    F c - F b ≤ ∫ t in Ioc b c, f t := by
  have hi : IntervalIntegrable F' volume b c :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hbc])
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := F') (by rwa [uIcc_of_le hbc]) hi, intervalIntegral.integral_of_le hbc]
  exact setIntegral_mono_on (hi.1) hf measurableSet_Ioc
    fun t ht => hm t (Ioc_subset_Icc_self ht)

theorem time_estimate (a : ℝ) (ha : 0 < a) (T : ℝ) (hT : 3 ≤ T)
    (u v w : ℝ → E) (f g : ℝ → ℝ)
    (hu : ∀ t : ℝ, 1 < t → HasDerivAt u (v t) t ∧ HasDerivAt v (w t) t ∧
      ContinuousAt w t ∧ f t = ‖u t‖^2 ∧ 0 ≤ g t ∧
      rate D a (u t) (v t) (w t) + a^2/2*(‖v t‖^2+a^2*‖u t‖^2) ≤ g t)
    (hzero : ∀ᶠ t in 𝓝 T, u t = 0)
    (hf : IntegrableOn f (Ioc 2 3)) (hg : IntegrableOn g (Ioc 2 3))
    (hf' : IntegrableOn f (Ioc 3 T)) (hg' : IntegrableOn g (Ioc 3 T)) :
    a^4 * (∫ t in Ioc 3 T, f t) ≤
      2 * ((∫ t in Ioc 2 3, g t)+(∫ t in Ioc 3 T, g t)) +
        4*a^2*(1+a)*(∫ t in Ioc 2 3, f t) := by
  let F := fun t => flux D a (u t) (v t)
  let G := fun t => rate D a (u t) (v t) (w t)
  have hd (t : ℝ) (ht : 1 < t) : HasDerivAt F (G t) t :=
    rate_at D a (hu t ht).1 (hu t ht).2.1
  have hr (t : ℝ) (ht : 1 < t) : ContinuousAt G t := by
    have cu := (hu t ht).1.continuousAt
    have cv := (hu t ht).2.1.continuousAt
    have cw := (hu t ht).2.2.1
    unfold G rate
    fun_prop
  have h₀ : v T = 0 :=
    (hu T (by linarith)).1.unique ((hasDerivAt_const T (0:E)).congr_of_eventuallyEq hzero)
  have hz : F T = 0 := by simp [F,flux,h₀,hzero.self_of_nhds]
  have h₂ := integrate_rate (show (2:ℝ) ≤ 3 by norm_num)
    (fun t => (t-2)^2*F t) (fun t => 2*(t-2)*F t+(t-2)^2*G t)
    (fun t => g t+2*a^2*(1+a)*f t)
    (by
      intro t ht
      have h : HasDerivAt (fun s : ℝ => (s-2)^2) (2*(t-2)) t := by
        have hx := ((hasDerivAt_id' t).sub_const (2:ℝ)).pow 2
        change HasDerivAt (fun s : ℝ => (s-2)^2) _ t at hx
        simpa using hx
      exact h.mul (hd t (by linarith [ht.1])))
    (by
      intro t ht
      have hs : 1 < t := by linarith [ht.1]
      have hF := (hd t hs).continuousAt
      have hG := hr t hs
      apply ContinuousAt.continuousWithinAt
      fun_prop)
    (hg.add (hf.const_mul _))
    (by
      intro t ht
      obtain ⟨_,_,_,he,hn,hb⟩ := hu t (by linarith [ht.1])
      rw [he]
      exact ramp_rate D a ha _ _ _ (t-2) _ (sub_nonneg.mpr ht.1) (by linarith [ht.2]) hn hb)
  have h₃ := integrate_rate hT F G (fun t => g t-a^4/2*f t)
    (fun t ht => hd t (by linarith [ht.1]))
    (fun t ht => (hr t (by linarith [ht.1])).continuousWithinAt)
    (hg'.sub (hf'.const_mul _))
    (by
      intro t ht
      obtain ⟨_,_,_,he,_,hb⟩ := hu t (by linarith [ht.1])
      rw [he]
      unfold G
      linarith only [hb,sq_nonneg (a*‖v t‖)])
  rw [integral_add hg (hf.const_mul _), integral_const_mul] at h₂
  rw [hz, integral_sub hg' (hf'.const_mul _), integral_const_mul] at h₃
  linarith only [h₂,h₃]

end Energy

section Transport
variable {P B Z : Type*} [MeasurableSpace P] [MeasurableSpace B] {μ : Measure P}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem real_l2 (x : Lp Z 2 μ) :
    ‖x‖^2 = ∫ p, ‖x p‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem real_l2_read (x : Lp Z 2 μ) (f : P → ℝ)
    (hx : ∀ᵐ p ∂μ, ‖x p‖^2 = f p) :
    Integrable f μ ∧ (∫ p, f p ∂μ) = ‖x‖^2 :=
  ⟨(Lp.memLp x).norm.integrable_sq.congr hx, (integral_congr_ae hx).symm.trans (real_l2 x).symm⟩

theorem real_l2_cut (x y : Lp Z 2 μ) (V : Set P) (f : P → ℝ)
    (hx : ∀ᵐ p ∂μ, ‖x p‖^2 = f p) (hy : (fun p => y p) =ᵐ[μ] V.indicator (fun p => x p)) :
    (∫ p, V.indicator f p ∂μ) = ‖y‖^2 := by
  refine (real_l2_read y _ ?_).2
  filter_upwards [hx,hy] with p hp h
  by_cases hv : p ∈ V <;> simp [h,hv,hp]

theorem cuts_to_real {C : Type*} [MeasurableSpace C] {m : Measure C} {β : Measure B}
    [SFinite β] (A : Set ℝ) (W : Set P)
    (r : C → ℝ × B) (j : C → P)
    (hr : MeasurableEmbedding r) (hj : MeasurableEmbedding j)
    (h₁ : Measure.map r m = (volume.restrict A).prod β)
    (h₂ : Measure.map j m = μ.restrict W) (hW : MeasurableSet W)
    (f : P → ℝ) (f' : ℝ × B → ℝ)
    (hint : Integrable f μ)
    (hm : MemLp f 1 (μ.restrict W) ↔ MemLp f' 1 ((volume.restrict A).prod β))
    (he : ∀ᵐ z ∂m, f' (r z) = f (j z)) :
    IntegrableOn (fun t => ∫ y, f' (t,y) ∂β) A ∧
    (∫ t in A, ∫ y, f' (t,y) ∂β) = ∫ p, W.indicator f p ∂μ := by
  have hi : Integrable f' ((volume.restrict A).prod β) :=
    memLp_one_iff_integrable.mp (hm.mp (memLp_one_iff_integrable.mpr hint.restrict))
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod f' hi,integral_indicator hW,← h₁,← h₂,hr.integral_map,hj.integral_map]
  exact integral_congr_ae he

def cost (a : ℝ) : ℝ := (4+4*a^2*(1+a))/a^4

theorem one_cost {a b f g₁ g₂ r j : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hj : 0 ≤ j)
    (h₁ : g₁ ≤ r) (h₂ : g₂ ≤ r) (hh : f ≤ j)
    (h : a^4*b ≤ 2*(g₁+g₂)+4*a^2*(1+a)*f) : b ≤ cost a * (r+j) := by
  unfold cost
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,h₁,h₂,hj,mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*a^2*(1+a) by positivity),
    show 0 ≤ 4*a^2*(1+a)*r by positivity]

theorem subset_int (f : P → ℝ) (h : Integrable f μ) (hp : ∀ p, 0 ≤ f p)
    {A V : Set P} (ha : MeasurableSet A) (hv : MeasurableSet V) (hs : A ⊆ V) :
    (∫ p, A.indicator f p ∂μ) ≤ ∫ p, V.indicator f p ∂μ := by
  refine integral_mono (h.indicator ha) (h.indicator hv) ?_
  intro p
  by_cases h₁ : p ∈ A
  · simp [h₁,hs h₁]
  by_cases h₂ : p ∈ V <;> simp [h₁,h₂,hp]

theorem body_plus_ends (f : P → ℝ) (hf : Integrable f μ) (hp : ∀ p, 0 ≤ f p)
    (V : Set P) (hv : MeasurableSet V) (A : Bool → Set P) (ha : ∀ e, MeasurableSet (A e))
    (hcov : ∀ p, p ∉ V → (∀ e, p ∉ A e) → f p = 0)
    (r j : ℝ) (hr : 0 ≤ r) (hj : 0 ≤ j) (hj' : (∫ p, V.indicator f p ∂μ) = j)
    (δ : Bool → ℝ) (ht : ∀ e, (∫ p, (A e).indicator f p ∂μ) ≤ cost (δ e)*(r+j)) :
    (∫ p, f p ∂μ) ≤ (1+cost (δ false)+cost (δ true))*(r+j) := by
  have h : f ≤ fun p => V.indicator f p + (A false).indicator f p + (A true).indicator f p := by
    intro p
    by_cases h₀ : p ∈ V <;> by_cases h₁ : p ∈ A false <;> by_cases h₂ : p ∈ A true <;>
      simp only [indicator_of_mem, indicator_of_notMem, h₀,h₁,h₂, Set.indicator, ite_true,ite_false,
        not_true_eq_false, not_false_eq_true] <;> try linarith only [hp p]
    rw [hcov p h₀ (by rintro (_|_) <;> assumption)]
    norm_num
  have hi := hf.indicator hv
  have h₀ := hf.indicator (ha false)
  have h₁ := hf.indicator (ha true)
  have hs := integral_mono hf ((hi.add h₀).add h₁) h
  rw [integral_add' (hi.add h₀) h₁,integral_add' hi h₀,hj'] at hs
  linarith only [hs,hr,ht false,ht true]

end Transport

def ExpectedActualWeightedReferenceLowEnergy : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  ∀ hν : 0 < (ν : ℝ), (ν : ℝ) * omega = (ell : ℝ) →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ M : ℝ, 0 < M ∧ ∀ S : ASDSetup.Raw.{u} disk ν omega, S.boundary = S₀.boundary →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  S.BoundaryIsFlat → (∀ e : Bool, 2 * (S.delta e)^2 * M^2 ≤ 1) →
  ∀ (X : Submodule ℝ (Jet 2)), (X : Set (Jet 2)) = Native 2 →
  let Δref := scalarNativeDeltaCore E J g Aref Dref;
  ∀ R : X →L[ℝ] Lp Z 2 μ,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      R x q = (φ q)⁻¹ • coef (Δref (fun p => φ p • a.val.val p)) q) →
  let V := (fun p : P => p.val) ⁻¹' originalCompletionCompactBody disk 3;
  ∃ J₀ : X →L[ℝ] Lp Z 2 μ, IsCompactOperator J₀ ∧
    (∀ x : X, (fun p => J₀ x p) =ᵐ[μ] V.indicator (fun p => x.val.ofLp 0 p)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, ‖x.val.ofLp 0‖^2 ≤ C * (‖R x‖^2 + ‖J₀ x‖^2)

theorem the_same_actual_weighted_reference_controls_the_global_zero_slot_by_the_body_and_forcing :
    ExpectedActualWeightedReferenceLowEnergy.{u} := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hcollar
  let Gb := fun e : Bool => fullGraph (ASDGeometry.endKnot (K := K) e) (S₀.boundary e) hν z₀
  have hpair : ∀ e : Bool, ∃ C : ℝ, 0 < C ∧ ∀ g : Gb e,
      g.val.1 ∈ (closedGraphValueKernel (Gb e)).toSubmoduleᗮ →
        ‖g.val.1‖ ≤ C * ‖g.val.2‖ := by
    intro e
    obtain ⟨β,R,hs,hR,hc⟩ := hcollar e
    exact closedGraph_orthogonal_coercive (Gb e)
      (fullCompact _ (S₀.boundary e) hν z₀ ell omega he β hs R hR hc)
  choose C hC hgap using hpair
  let M := max (C false) (C true)
  have hM : 0 < M := lt_of_lt_of_le (hC false) (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro S hbd G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad hS Adj AdjMap hAdj Tan TanMap hTan μ Z
  intro T coef φ Core coreJet Native Jet hWeight hFlat hsmall X hX Δref R hR V
  letI : BorelSpace P := ⟨rfl⟩
  let height := actualCompletedHeight disk
  have hδ (e : Bool) : 0 < S.delta e := hWeight.1.2.2.1 e trivial
  obtain ⟨U,readTime,p₀,hU,hd,ho,hreg,ht,hm,hr,hp,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  obtain ⟨cyl,hc,_,_,cuts,_⟩ :=
    OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime.the_same_original_end_product_measure_reads_its_actual_restricted_real_time.{u,0}
      S hS U readTime ho hreg hr
  have hstr :=
    (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hS).1
  have hdense :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hS hAdj hTan U readTime (fun _ => True) ho hd hreg ht
      (fun e => (hm e).1) (fun e => ⟨p₀ e,(hp e).1⟩) hstr hWeight 2 X hX
  obtain ⟨Jc,hcompact,hread⟩ :=
    OriginalScalarLowGraphHasBothActualCompactBodySlots.both_lower_scalar_slots_restrict_compactly_to_every_actual_ambient_compact
      S hS X hX (originalCompletionCompactBody disk 3) (original_completion_compact_body_isCompact disk 3)
  let J₀ : X →L[ℝ] Lp Z 2 μ := Jc 0
  let Z₀ : X →L[ℝ] Lp Z 2 μ := originalJetComponent μ X.subtypeL (0 : Fin 3)
  let N := 1 + cost (S.delta false) + cost (S.delta true)
  have hn : 0 < N := by
    have hc₀ := hδ false
    have hc₁ := hδ true
    unfold N cost
    positivity
  refine ⟨J₀,hcompact 0,hread 0,N,hn,?_⟩
  change ∀ x : X, ‖Z₀ x‖^2 ≤ N*(‖R x‖^2+‖J₀ x‖^2)
  intro x
  refine closure_minimal ?_ (isClosed_le (f := fun x => ‖Z₀ x‖^2)
    (g := fun x => N*(‖R x‖^2+‖J₀ x‖^2)) (by fun_prop) (by fun_prop)) (hdense x)
  clear x
  rintro x ⟨a,H,hx,hsupp,_⟩
  let F := a.val.val
  let Λ := Δref (fun p => φ p • F p)
  let f := fun p => ‖coef F p‖^2
  let g₀ := fun p => ‖(φ p)⁻¹ • coef Λ p‖^2
  have hfn (p : P) : 0 ≤ f p := sq_nonneg _
  have hgn (p : P) : 0 ≤ g₀ p := sq_nonneg _
  have hcoef (T₀ : T) (q : P) : ‖coef T₀ q‖ = ‖T₀ q 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) (p := 0)
      ad g q b (CFCMetricReadout.originalMetricONB g q) (T₀ q)
    rw [Fintype.sum_unique] at h
    refine h.trans ?_
    change ‖T₀ q _‖^2 = ‖T₀ q 0‖^2
    exact congrArg (fun w => ‖T₀ q w‖^2) (Subsingleton.elim _ _)
  have hz : ∀ᵐ p ∂μ, ‖Z₀ x p‖^2 = f p := by
    have hh : (fun p => Z₀ x p) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) F 0 := by
      change (fun p => x.val.ofLp 0 p) =ᵐ[μ] _
      rw [hx]
      exact (a.val.property.2 (0 : Fin 3)).coeFn_toLp
    filter_upwards [hh] with q hq
    rw [hq]
    apply congrArg (fun v : Z => ‖v‖^2)
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val F 0 q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (F q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun y : Adj q => CovariantSobolev.metricFiberCoefficient ad b q y i.2)
    change F q _ = F q _
    exact congrArg (F q) (Subsingleton.elim _ _)
  obtain ⟨hfi,hi⟩ := real_l2_read (Z₀ x) f hz
  obtain ⟨hgi,hg⟩ := real_l2_read (R x) g₀
    ((hR a x hx).mono fun q hq => congrArg (fun v : Z => ‖v‖^2) hq)
  have hj := real_l2_cut (Z₀ x) (J₀ x) V f hz (hread 0 x)
  have hv : MeasurableSet V :=
    ((original_completion_compact_body_isCompact disk 3).isClosed.preimage
      (show Continuous (fun p : P => p.val) from continuous_subtype_val)).measurableSet
  obtain ⟨D,hD⟩ := (original_completion_compact_body_isCompact disk H).bddAbove_image
    (actualCompletedHeight_continuous disk).continuousOn
  let t₁ := max 3 (D+1)
  have ht₁ : (3:ℝ) ≤ t₁ := le_max_left _ _
  have hD₁ : D < t₁ := lt_of_lt_of_le (by linarith : D < D+1) (le_max_right _ _)
  have hnull (p : P) (h : D < height p.val) : f p = 0 := by
    have hs : F p = 0 := hsupp p fun h' => h.not_ge (hD ⟨p.val,h',rfl⟩)
    simp [f,hcoef,hs]
  let W := fun e (A : Set ℝ) => {q : P | q ∈ U e ∧ readTime e q ∈ A}
  have meas (e : Bool) (l r : ℝ) : MeasurableSet (W e (Ioc l r)) :=
    (ho e).measurableSet.inter (measurableSet_Ioc.preimage (hm e).2)
  change ‖Z₀ x‖^2 ≤ _
  rw [← hi]
  refine body_plus_ends f hfi hfn V hv (fun e => W e (Ioc 3 t₁))
    (fun e => meas e 3 t₁) ?_ _ _ (sq_nonneg ‖R x‖) (sq_nonneg ‖J₀ x‖) hj S.delta ?_
  · intro p hv' ha'
    obtain ⟨e,z,htz,heq⟩ := original_completion_outside_compact_body_on_original_open_end G 3
      (by norm_num) p hv'
    have hmem : p ∈ U e := by
      rw [hU]
      exact ⟨z,show 1 < z.2.val by linarith,heq⟩
    have htime : height p.val = z.2.val :=
      (congrArg height heq).symm.trans (actualCompletedHeight_openEnd disk e z)
    apply hnull
    by_contra! h
    exact ha' e ⟨hmem, by rw [ht e p]; exact htz.trans_eq htime.symm,
      by rw [ht e p]; exact h.trans hD₁.le⟩
  intro e
  let Kb := ASDGeometry.endKnot (K := K) e
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb
  let μb := patchedConeMeasure Kb (ν : ℝ)
  let EndH := FixedCone.H Kb (ν : ℝ)
  letI : IsFiniteMeasure μb := patchedConeMeasure_isFinite Kb hν
  let base := fun (t : ℝ) (ht : 1 < t) (y : B) => (cyl e (y,⟨t,ht⟩)).val
  let pull := fun (w : P → ℝ) (z : ℝ × B) =>
    if h : 1 < z.1 then w (base z.1 h z.2) else 0
  let avg := fun (w : P → ℝ) (t : ℝ) => ∫ y, pull w (t,y) ∂μb
  have htransport (w : P → ℝ) (hiw : Integrable w μ) (l r : ℝ) (hl : 1 ≤ l) :
      IntegrableOn (avg w) (Ioc l r) ∧
      (∫ t in Ioc l r, avg w t) = ∫ q, (W e (Ioc l r)).indicator w q ∂μ := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := cuts e (Ioc l r) measurableSet_Ioc
      (fun _ ht => lt_of_le_of_lt hl ht.1)
    have hh (z : B × ↥(Ioi (1:ℝ))) :
        pull w (z.2.val,z.1) = w (cyl e z).val := by
      simp only [pull, dif_pos (show 1 < z.2.val from z.2.property), base]
      rfl
    exact cuts_to_real _ _ _ _ h₁ h₂ h₄ h₅ h₃ w (pull w) hiw
      (h₆ ℝ 1 w (pull w) (fun z _ => hh z)).1 (ae_of_all _ hh)
  have hheight (t : ℝ) (hh : 1 < t) (y : B) : height (base t hh y).val = t :=
    (congrArg height (hc e (y,⟨t,hh⟩))).trans (actualCompletedHeight_openEnd disk e _)
  obtain ⟨hf₂,he₂⟩ := htransport f hfi 2 3 (by norm_num)
  obtain ⟨hg₂,hg₂'⟩ := htransport g₀ hgi 2 3 (by norm_num)
  obtain ⟨hf₃,he₃⟩ := htransport f hfi 3 t₁ (by norm_num)
  obtain ⟨hg₃,hg₃'⟩ := htransport g₀ hgi 3 t₁ (by norm_num)
  have hforce (l r : ℝ) :
      (∫ p, (W e (Ioc l r)).indicator g₀ p ∂μ) ≤ ‖R x‖^2 := by
    rw [← hg]
    apply integral_mono (hgi.indicator (meas e l r)) hgi
    intro p
    by_cases hh : p ∈ W e (Ioc l r) <;> simp [hh,hgn]
  have hbody : (∫ p, (W e (Ioc 2 3)).indicator f p ∂μ) ≤ ‖J₀ x‖^2 := by
    rw [← hj]
    refine subset_int f hfi hfn (meas e 2 3) hv ?_
    intro p hp'
    by_contra hn'
    obtain ⟨e',z,hh,heq⟩ := original_completion_outside_compact_body_on_original_open_end G 3
      (by norm_num) p hn'
    have he' := (ht e p).trans ((congrArg height heq).symm.trans
      (actualCompletedHeight_openEnd disk e' z))
    exact hh.not_ge (he'.symm.trans_le hp'.2.2)
  rw [← he₃]
  refine one_cost (hδ e) (sq_nonneg ‖R x‖) (sq_nonneg ‖J₀ x‖)
    (hg₂'.trans_le (hforce 2 3)) (hg₃'.trans_le (hforce 3 t₁)) (he₂.trans_le hbody) ?_
  have hm : C e ≤ M := by cases e; exact le_max_left _ _; exact le_max_right _ _
  let G₁ := fullGraph Kb (S.boundary e) hν z₀
  have hb : ∀ g : G₁, g.val.1 ∈ (closedGraphValueKernel G₁).toSubmoduleᗮ →
      ‖g.val.1‖ ≤ M * ‖g.val.2‖ := by
    dsimp only [G₁]
    rw [hbd]
    intro z hz
    exact (hgap e z hz).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have hdist := fullGap G₁ M hb
  let Zk := (closedGraphValueKernel G₁).toSubmodule
  obtain ⟨u,u₁,u₂,hu⟩ :=
    OriginalActualReferenceCoreEntersBothAngularGraphs.the_same_core_weighted_reference_enters_both_actual_angular_graphs
      S hS (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original S hWeight) e (U e) (ho e) (hreg e) hν z₀ hFlat a
  have hboth (t : ℝ) (hh : 1 < t) :
      HasDerivAt u (u₁ t) t ∧ HasDerivAt u₁ (u₂ t) t ∧ ContinuousAt u₂ t ∧
      avg f t = ‖u t‖^2 ∧ 0 ≤ avg g₀ t ∧
        rate Zk (S.delta e) (u t) (u₁ t) (u₂ t) +
        (S.delta e)^2/2*(‖u₁ t‖^2+(S.delta e)^2*‖u t‖^2) ≤ avg g₀ t := by
    let tm : Completion.PositiveTime := ⟨t,zero_lt_one.trans hh⟩
    obtain ⟨hu₀,hu₁,hu₂,v,Q,res,hv,hq,heq,hres,hp',he'⟩ := hu tm hh
    let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp' y)
    let idColor := AdjointModelIdentification.modelIdentification.val
    let read := fun (p : P) (x : Adj p) =>
        (idColor (originalActualAdjointEndCoefficient E e p x) : SU2HilbertTrace.HilbertSU2)
    have hnorm (y : B) (x : Adj (q y)) :
        ‖FixedCone.zeroFormInclusion (read (q y) x)‖ = ‖x‖ := by
      rw [FixedCone.zeroFormInclusion_norm]
      obtain ⟨F',hF⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e (y.val,tm) (hp' y)
      exact (idColor.norm_map _).trans ((congrArg norm (hF x)).trans (F'.norm_map _))
    have hpull (w : P → ℝ) (y : B) : pull w (t,y) = w (q y) := by
      simp only [pull, dif_pos hh]
      exact congrArg w (Subtype.ext (hc e (y,⟨t,hh⟩)))
    have h1 : avg f t = ‖u t‖^2 := by
      rw [real_l2]
      apply integral_congr_ae
      filter_upwards [he'] with y hy
      have he : u t y = FixedCone.zeroFormInclusion (read (q y) (F (q y) 0)) := hy.1
      rw [hpull,he,hnorm]
      exact congrArg (fun z : ℝ => z^2) (hcoef F (q y))
    have h2 : avg g₀ t = ‖res‖^2 := by
      rw [real_l2]
      apply integral_congr_ae
      filter_upwards [he'] with y hy
      have he : res y = FixedCone.zeroFormInclusion (read (q y) ((φ (q y))⁻¹ • Λ (q y) 0)) := hy.2
      rw [hpull,he,hnorm]
      simp only [g₀,norm_smul,hcoef]
    refine ⟨hu₀,hu₁,hu₂,h1,(sq_nonneg _).trans_eq h2.symm,?_⟩
    rw [h2]
    refine energy_rate Zk _ (hδ e) _ _ _ Q _ (‖v‖^2) ?_ heq ?_ hres
    · intro w
      let H₀ := FixedCone.minimalHessian Kb hν z₀ (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2
      have hm₀ : (Zk.starProjection w,0) ∈ (H₀.graph : Set (EndH × EndH)) :=
        Zk.starProjection_apply_mem w
      have hw' : (v,Q) ∈ (H₀.graph : Set (EndH × EndH)) := hq
      unfold H₀ at hm₀ hw'
      rw [FixedCone.minimalHessian_graph] at hm₀ hw'
      simpa using (FixedCone.closedCompactHessianGraph_green Kb hν z₀ (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2 hm₀ hw').symm
    · have hd₀ := hdist (u t) v hv
      calc
        _ ≤ 2 * (S.delta e)^2 * (M * ‖v‖)^2 := by gcongr
        _ = 2 * (S.delta e)^2 * M^2 * ‖v‖^2 := by ring
        _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (hsmall e)
  refine time_estimate Zk (S.delta e) (hδ e) t₁ ht₁ u u₁ u₂ (avg f) (avg g₀) hboth ?_ hf₂ hg₂ hf₃ hg₃
  filter_upwards [lt_mem_nhds hD₁,lt_mem_nhds (show 1 < t₁ by linarith)] with t htD hh
  have h₀ : avg f t = 0 := by
    have hpull (y : B) : pull f (t,y) = 0 := by
      simp only [pull,dif_pos hh]
      exact hnull _ (htD.trans_eq (hheight t hh y).symm)
    unfold avg
    simp only [hpull,integral_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((hboth t hh).2.2.2.1.symm.trans h₀))


open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl.fullCompact, [(``KnotHolonomy.Dots.Development.FixedConeFamilyBridge.nativeReferenceRationalGraphValue_isCompact, 7),
      (``KnotHolonomy.Dots.Development.FixedConeBridge.native_collared_minimal_domain_eq_reference, 13),
      (``KnotHolonomy.Dots.Development.FixedConeBridge.native_collared_reference_graph_norm_equiv, 13)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl.the_same_actual_weighted_reference_controls_the_global_zero_slot_by_the_body_and_forcing, [(``KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix.GraphGap.closedGraph_orthogonal_coercive, 3),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl.fullCompact, 11),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.the_same_core_weighted_reference_enters_both_actual_angular_graphs, 15),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl.fullGap, 5),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime.the_same_original_end_product_measure_reads_its_actual_restricted_real_time, 11),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded, 20),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalScalarLowGraphHasBothActualCompactBodySlots.both_lower_scalar_slots_restrict_compactly_to_every_actual_ambient_compact, 10),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl.cuts_to_real, 16),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl.energy_rate, 12),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl.time_estimate, 14),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl.body_plus_ends, 12)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3118 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3118 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3118_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3118 unexpected axioms {decl} {axs}"
    logInfo m!"B3118_STD3 {decl} {axs}"

#print axioms the_same_actual_weighted_reference_controls_the_global_zero_slot_by_the_body_and_forcing
end KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl
