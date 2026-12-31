import KnotHolonomy.ProofExecution20261113.OriginalASDTwoEndsHaveAllOrderRightCompactCutoffGraphDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention KnotHolonomy.Dots.Development SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113 ChernSimonsFunctional SourceMarkedFamilyAlignment SourceGenericRealTimeInverse Task0606TimeConvolution
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTwoEndsHaveTheSameHigherAdjointsAndLeftCutoffDefects

private abbrev JetWords (k : ℕ) := Σ i : Fin (k + 1), Fin (k + 1 - i.val)

private abbrev JetCarrier (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  PiLp 2 (fun _ : JetWords k => TimeL2 E)

private abbrev jetIdx (k i j : ℕ) (h : i + j ≤ k) : JetWords k :=
  ⟨⟨i, by omega⟩, ⟨j, by change j < k + 1 - i; omega⟩⟩

private theorem jetWord_bound (k : ℕ) (x : JetWords k) : x.1.val + x.2.val ≤ k := by
  have hi := x.1.isLt
  have hj := x.2.isLt
  change x.2.val < k + 1 - x.1.val at hj
  omega

private def closedSubmoduleEquivOfMemIff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : ClosedSubmodule ℝ V)
    (hAB : ∀ w : V, w ∈ A.toSubmodule ↔ w ∈ B.toSubmodule) :
    A ≃L[ℝ] B :=
  { toFun := fun u => ⟨u.val, (hAB u.val).mp u.property⟩
    invFun := fun v => ⟨v.val, (hAB v.val).mpr v.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    map_add' := fun _ _ => Subtype.ext rfl
    map_smul' := fun _ _ => Subtype.ext rfl
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }

private theorem curve_classes_ibp
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f df g dg : ℝ → E)
    (hf : ∀ t : ℝ, HasDerivAt f (df t) t)
    (hg : ∀ t : ℝ, HasDerivAt g (dg t) t)
    (F DF G DG : TimeL2 E)
    (hF : F =ᵐ[volume] f) (hDF : DF =ᵐ[volume] df)
    (hG : G =ᵐ[volume] g) (hDG : DG =ᵐ[volume] dg) :
    inner ℝ DF G = -inner ℝ F DG := by
  have hqae : (fun t : ℝ => inner ℝ (F t) (G t)) =ᵐ[volume]
      (fun t : ℝ => inner ℝ (f t) (g t)) := by
    filter_upwards [hF, hG] with t ht hgt
    exact congrArg₂ (inner ℝ) ht hgt
  have hcae : (fun t : ℝ => inner ℝ (DF t) (G t)) =ᵐ[volume]
      (fun t : ℝ => inner ℝ (df t) (g t)) := by
    filter_upwards [hDF, hG] with t ht hgt
    exact congrArg₂ (inner ℝ) ht hgt
  have hdae : (fun t : ℝ => inner ℝ (F t) (DG t)) =ᵐ[volume]
      (fun t : ℝ => inner ℝ (f t) (dg t)) := by
    filter_upwards [hF, hDG] with t ht hgt
    exact congrArg₂ (inner ℝ) ht hgt
  have hq : Integrable (fun t : ℝ => inner ℝ (f t) (g t)) :=
    (L2.integrable_inner (𝕜 := ℝ) F G).congr hqae
  have hc : Integrable (fun t : ℝ => inner ℝ (df t) (g t)) :=
    (L2.integrable_inner (𝕜 := ℝ) DF G).congr hcae
  have hd : Integrable (fun t : ℝ => inner ℝ (f t) (dg t)) :=
    (L2.integrable_inner (𝕜 := ℝ) F DG).congr hdae
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => inner ℝ (f s) (g s))
      (inner ℝ (f t) (dg t) + inner ℝ (df t) (g t)) t :=
    (hf t).inner ℝ (hg t)
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hder (hd.add hc) hq
  rw [integral_add hd hc] at hz
  rw [L2.inner_def (𝕜 := ℝ) DF G, L2.inner_def (𝕜 := ℝ) F DG,
    integral_congr_ae hcae, integral_congr_ae hdae]
  linarith only [hz]

private theorem weakTime_inner_ibp
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u du v dv : TimeL2 E)
    (hu : Task0606GenericRegularity.WeakTimeDerivative E u du)
    (hv : Task0606GenericRegularity.WeakTimeDerivative E v dv) :
    inner ℝ du v = -inner ℝ u dv := by
  have hsmooth (n : ℕ) :
      inner ℝ (orbitMean (Task0606MollifierFamily.rho n) du)
        (orbitMean (Task0606MollifierFamily.rho n) v) =
      -inner ℝ (orbitMean (Task0606MollifierFamily.rho n) u)
        (orbitMean (Task0606MollifierFamily.rho n) dv) := by
    exact curve_classes_ibp E
      (pointConvolution (Task0606MollifierFamily.rho n) u)
      (pointConvolution (Task0606MollifierFamily.rho n) du)
      (pointConvolution (Task0606MollifierFamily.rho n) v)
      (pointConvolution (Task0606MollifierFamily.rho n) dv)
      (OriginalASDEndHessianCylinderParametrix.compact_smooth_curve_hasDerivAt u du hu n)
      (OriginalASDEndHessianCylinderParametrix.compact_smooth_curve_hasDerivAt v dv hv n)
      (orbitMean (Task0606MollifierFamily.rho n) u)
      (orbitMean (Task0606MollifierFamily.rho n) du)
      (orbitMean (Task0606MollifierFamily.rho n) v)
      (orbitMean (Task0606MollifierFamily.rho n) dv)
      (orbitMean_ae_pointConvolution (Task0606MollifierFamily.rho n)
        (Task0606MollifierFamily.rho_continuous n) (Task0606MollifierFamily.rho_hasCompactSupport n) u)
      (orbitMean_ae_pointConvolution (Task0606MollifierFamily.rho n)
        (Task0606MollifierFamily.rho_continuous n) (Task0606MollifierFamily.rho_hasCompactSupport n) du)
      (orbitMean_ae_pointConvolution (Task0606MollifierFamily.rho n)
        (Task0606MollifierFamily.rho_continuous n) (Task0606MollifierFamily.rho_hasCompactSupport n) v)
      (orbitMean_ae_pointConvolution (Task0606MollifierFamily.rho n)
        (Task0606MollifierFamily.rho_continuous n) (Task0606MollifierFamily.rho_hasCompactSupport n) dv)
  have htend (w : TimeL2 E) :
      Tendsto (fun n : ℕ => orbitMean (Task0606MollifierFamily.rho n) w) atTop (𝓝 w) :=
    orbitMean_tendsto Task0606MollifierFamily.rho
      (Eventually.of_forall Task0606MollifierFamily.rho_nonneg)
      (Eventually.of_forall Task0606MollifierFamily.rho_integral_one)
      Task0606MollifierFamily.rho_support_tendsto w
  have hl : Tendsto (fun n : ℕ =>
      inner ℝ (orbitMean (Task0606MollifierFamily.rho n) du)
        (orbitMean (Task0606MollifierFamily.rho n) v))
      atTop (𝓝 (inner ℝ du v)) :=
    (htend du).inner (htend v)
  have hr : Tendsto (fun n : ℕ =>
      -inner ℝ (orbitMean (Task0606MollifierFamily.rho n) u)
        (orbitMean (Task0606MollifierFamily.rho n) dv))
      atTop (𝓝 (-inner ℝ u dv)) :=
    ((htend u).inner (htend dv)).neg
  exact tendsto_nhds_unique hl
    (hr.congr' (Eventually.of_forall fun n => (hsmooth n).symm))

private theorem l2_spatial_pairing
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hT : IsSelfAdjoint T)
    (u a v b : TimeL2 E)
    (hu : ∀ᵐ t : ℝ ∂volume, (u t, a t) ∈ T.graph)
    (hv : ∀ᵐ t : ℝ ∂volume, (v t, b t) ∈ T.graph) :
    inner ℝ a v = inner ℝ u b := by
  have hf : T.IsFormalAdjoint T := by
    have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hT] at h
  rw [L2.inner_def (𝕜 := ℝ) a v, L2.inner_def (𝕜 := ℝ) u b]
  apply integral_congr_ae
  filter_upwards [hu, hv] with t hut hvt
  obtain ⟨x, hx, hax⟩ := (LinearPMap.mem_graph_iff T).mp hut
  obtain ⟨y, hy, hay⟩ := (LinearPMap.mem_graph_iff T).mp hvt
  simpa only [hx, hy, hax, hay] using hf x y

private theorem two_sign_P_R_props
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (σ coeff : ℝ)
    (S₀ S₁ : ∀ k : ℕ, ClosedSubmodule ℝ (JetCarrier E k))
    (e : ∀ k : ℕ, S₁ k ≃L[ℝ] S₀ k)
    (he_val : ∀ k (u : S₁ k), ((e k u : S₀ k) : JetCarrier E k) = (u : JetCarrier E k))
    (P₀ : ∀ k : ℕ, S₀ (k + 1) →L[ℝ] S₀ k)
    (R₀ : ∀ k : ℕ, S₀ k →L[ℝ] S₀ (k + 1))
    (hP₀ : ∀ k (u : S₀ (k + 1)) i j (h : i + j ≤ k),
      WithLp.ofLp (P₀ k u : JetCarrier E k) (jetIdx k i j h) =
        σ • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) (i + 1) j (by omega)) +
        WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i (j + 1) (by omega)) +
        coeff • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i j (by omega)))
    (hPR₀ : ∀ k, (R₀ k).comp (P₀ k) = ContinuousLinearMap.id ℝ (S₀ (k + 1)) ∧
      (P₀ k).comp (R₀ k) = ContinuousLinearMap.id ℝ (S₀ k))
    (P₁ : ∀ k : ℕ, S₁ (k + 1) →L[ℝ] S₁ k)
    (R₁ : ∀ k : ℕ, S₁ k →L[ℝ] S₁ (k + 1))
    (hP₁ : ∀ k (u : S₁ (k + 1)) i j (h : i + j ≤ k),
      WithLp.ofLp (P₁ k u : JetCarrier E k) (jetIdx k i j h) =
        (-σ) • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) (i + 1) j (by omega)) +
        WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i (j + 1) (by omega)) +
        coeff • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i j (by omega)))
    (hPR₁ : ∀ k, (R₁ k).comp (P₁ k) = ContinuousLinearMap.id ℝ (S₁ (k + 1)) ∧
      (P₁ k).comp (R₁ k) = ContinuousLinearMap.id ℝ (S₁ k)) :
    let P : Bool → ∀ k : ℕ, S₀ (k + 1) →L[ℝ] S₀ k := fun b k =>
      match b with
      | false => P₀ k
      | true => (e k).toContinuousLinearMap.comp ((P₁ k).comp (e (k + 1)).symm.toContinuousLinearMap)
    let R : Bool → ∀ k : ℕ, S₀ k →L[ℝ] S₀ (k + 1) := fun b k =>
      match b with
      | false => R₀ k
      | true => (e (k + 1)).toContinuousLinearMap.comp ((R₁ k).comp (e k).symm.toContinuousLinearMap)
    (∀ b k (u : S₀ (k + 1)) i j (h : i + j ≤ k),
      WithLp.ofLp (P b k u : JetCarrier E k) (jetIdx k i j h) =
        (if b then -σ else σ) • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) (i + 1) j (by omega)) +
        WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i (j + 1) (by omega)) +
        coeff • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i j (by omega))) ∧
    (∀ b k, (R b k).comp (P b k) = ContinuousLinearMap.id ℝ (S₀ (k + 1)) ∧
      (P b k).comp (R b k) = ContinuousLinearMap.id ℝ (S₀ k)) := by
  have he_symm_val (k : ℕ) (u : S₀ k) : (((e k).symm u : S₁ k) : JetCarrier E k) = (u : JetCarrier E k) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using (he_val k ((e k).symm u)).symm
  constructor
  · intro b k u i j h
    cases b with
    | false => exact hP₀ k u i j h
    | true =>
      have h1 := hP₁ k ((e (k + 1)).symm u) i j h
      rw [he_symm_val (k + 1) u] at h1
      change WithLp.ofLp ((e k (P₁ k ((e (k + 1)).symm u)) : S₀ k) : JetCarrier E k) (jetIdx k i j h) = _
      rw [he_val k]
      exact h1
  · intro b k
    cases b with
    | false => exact hPR₀ k
    | true =>
      constructor
      · apply ContinuousLinearMap.ext
        intro u
        change e (k + 1) (R₁ k ((e k).symm (e k (P₁ k ((e (k + 1)).symm u))))) = u
        rw [(e k).symm_apply_apply]
        have h1 : R₁ k (P₁ k ((e (k + 1)).symm u)) = (e (k + 1)).symm u :=
          congrArg (fun F : S₁ (k + 1) →L[ℝ] S₁ (k + 1) => F ((e (k + 1)).symm u)) (hPR₁ k).1
        rw [h1, (e (k + 1)).apply_symm_apply]
      · apply ContinuousLinearMap.ext
        intro f
        change e k (P₁ k ((e (k + 1)).symm (e (k + 1) (R₁ k ((e k).symm f))))) = f
        rw [(e (k + 1)).symm_apply_apply]
        have h1 : P₁ k (R₁ k ((e k).symm f)) = (e k).symm f :=
          congrArg (fun F : S₁ k →L[ℝ] S₁ k => F ((e k).symm f)) (hPR₁ k).2
        rw [h1, (e k).apply_symm_apply]

private theorem green_and_adjoint_from_signed_slots
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hT : IsSelfAdjoint T) (σ coeff : ℝ)
    (S₀ : ∀ k : ℕ, ClosedSubmodule ℝ (JetCarrier E k))
    (hS₀ : ∀ k w, w ∈ (S₀ k).toSubmodule ↔
      (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
        Task0606GenericRegularity.WeakTimeDerivative E
          (WithLp.ofLp w (jetIdx k i j (by omega))) (WithLp.ofLp w (jetIdx k (i + 1) j h))) ∧
      (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
        ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
          (WithLp.ofLp w (jetIdx k i j (by omega)) r,
            WithLp.ofLp w (jetIdx k i (j + 1) h) r) ∈ T.graph))
    (J₀ : ∀ k : ℕ, S₀ k →L[ℝ] TimeL2 E)
    (hJ₀_inj : ∀ k, Function.Injective (J₀ k))
    (hJ₀_val : ∀ k u, J₀ k u = WithLp.ofLp (u : JetCarrier E k) (jetIdx k 0 0 (by omega)))
    (P : Bool → ∀ k : ℕ, S₀ (k + 1) →L[ℝ] S₀ k)
    (R : Bool → ∀ k : ℕ, S₀ k →L[ℝ] S₀ (k + 1))
    (hP_eval : ∀ b k (u : S₀ (k + 1)) i j (h : i + j ≤ k),
      WithLp.ofLp (P b k u : JetCarrier E k) (jetIdx k i j h) =
        (if b then -σ else σ) • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) (i + 1) j (by omega)) +
        WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i (j + 1) (by omega)) +
        coeff • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i j (by omega)))
    (hPR : ∀ b k, (R b k).comp (P b k) = ContinuousLinearMap.id ℝ (S₀ (k + 1)) ∧
      (P b k).comp (R b k) = ContinuousLinearMap.id ℝ (S₀ k)) :
    Function.Surjective (J₀ 0) ∧
    (∀ (u v : S₀ 1),
      inner ℝ (J₀ 0 (P false 0 u)) (J₀ 1 v) = inner ℝ (J₀ 1 u) (J₀ 0 (P true 0 v))) ∧
    (∀ b (f g : TimeL2 E),
      (∀ u : S₀ 1, inner ℝ (J₀ 0 (P (!b) 0 u)) f = inner ℝ (J₀ 1 u) g) ↔
        ∃ v : S₀ 1, J₀ 1 v = f ∧ J₀ 0 (P b 0 v) = g) ∧
    (∀ k, ∃ C > (0 : ℝ), ∀ b (f : TimeL2 E) (g : S₀ k),
      (∀ u : S₀ 1, inner ℝ (J₀ 0 (P (!b) 0 u)) f = inner ℝ (J₀ 1 u) (J₀ k g)) →
        J₀ (k + 1) (R b k g) = f ∧ ‖R b k g‖ ≤ C * ‖g‖) := by
  have hJ0_surj : Function.Surjective (J₀ 0) := by
    intro f
    let w : JetCarrier E 0 := WithLp.toLp 2 (fun _ : JetWords 0 => f)
    have hw : w ∈ (S₀ 0).toSubmodule :=
      (hS₀ 0 w).mpr ⟨fun i j h => by omega, fun i j h => by omega⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    rw [hJ₀_val 0 ⟨w, hw⟩]
  have hGreen : ∀ (u v : S₀ 1),
      inner ℝ (J₀ 0 (P false 0 u)) (J₀ 1 v) = inner ℝ (J₀ 1 u) (J₀ 0 (P true 0 v)) := by
    intro u v
    have hu := (hS₀ 1 u.val).mp u.property
    have hv := (hS₀ 1 v.val).mp v.property
    rw [hJ₀_val 0 (P false 0 u), hJ₀_val 1 v, hJ₀_val 1 u, hJ₀_val 0 (P true 0 v)]
    rw [hP_eval false 0 u 0 0 (by omega), hP_eval true 0 v 0 0 (by omega)]
    have ht :
        inner ℝ (WithLp.ofLp u.val (jetIdx 1 1 0 (by omega)))
          (WithLp.ofLp v.val (jetIdx 1 0 0 (by omega))) =
        -inner ℝ (WithLp.ofLp u.val (jetIdx 1 0 0 (by omega)))
          (WithLp.ofLp v.val (jetIdx 1 1 0 (by omega))) :=
      weakTime_inner_ibp E _ _ _ _ (hu.1 0 0 (by omega)) (hv.1 0 0 (by omega))
    have hx :
        inner ℝ (WithLp.ofLp u.val (jetIdx 1 0 1 (by omega)))
          (WithLp.ofLp v.val (jetIdx 1 0 0 (by omega))) =
        inner ℝ (WithLp.ofLp u.val (jetIdx 1 0 0 (by omega)))
          (WithLp.ofLp v.val (jetIdx 1 0 1 (by omega))) :=
      l2_spatial_pairing E T hT _ _ _ _ (hu.2 0 0 (by omega)) (hv.2 0 0 (by omega))
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, ht, hx]
    ring
  have hGreen_b (b : Bool) (u v : S₀ 1) :
      inner ℝ (J₀ 0 (P (!b) 0 u)) (J₀ 1 v) = inner ℝ (J₀ 1 u) (J₀ 0 (P b 0 v)) := by
    cases b with
    | true => exact hGreen u v
    | false =>
      change inner ℝ (J₀ 0 (P true 0 u)) (J₀ 1 v) = inner ℝ (J₀ 1 u) (J₀ 0 (P false 0 v))
      exact (real_inner_comm (J₀ 1 v) (J₀ 0 (P true 0 u))).trans
        ((hGreen v u).symm.trans (real_inner_comm (J₀ 1 u) (J₀ 0 (P false 0 v))))
  have hAdjoint : ∀ b (f g : TimeL2 E),
      (∀ u : S₀ 1, inner ℝ (J₀ 0 (P (!b) 0 u)) f = inner ℝ (J₀ 1 u) g) ↔
        ∃ v : S₀ 1, J₀ 1 v = f ∧ J₀ 0 (P b 0 v) = g := by
    intro b f g
    constructor
    · intro hpair
      obtain ⟨g₀, hg₀⟩ := hJ0_surj g
      let v : S₀ 1 := R b 0 g₀
      have hvP : J₀ 0 (P b 0 v) = g := by
        have hPRg : P b 0 v = g₀ :=
          congrArg (fun F : S₀ 0 →L[ℝ] S₀ 0 => F g₀) (hPR b 0).2
        rw [hPRg, hg₀]
      obtain ⟨d₀, hd₀⟩ := hJ0_surj (f - J₀ 1 v)
      let u : S₀ 1 := R (!b) 0 d₀
      have huP : J₀ 0 (P (!b) 0 u) = f - J₀ 1 v := by
        have hPRd : P (!b) 0 u = d₀ :=
          congrArg (fun F : S₀ 0 →L[ℝ] S₀ 0 => F d₀) (hPR (!b) 0).2
        rw [hPRd, hd₀]
      have h1 : inner ℝ (f - J₀ 1 v) f = inner ℝ (J₀ 1 u) (J₀ 0 (P b 0 v)) := by
        rw [← huP, hvP]
        exact hpair u
      have h2 : inner ℝ (f - J₀ 1 v) (J₀ 1 v) = inner ℝ (J₀ 1 u) (J₀ 0 (P b 0 v)) := by
        rw [← huP]
        exact hGreen_b b u v
      have h0 : inner ℝ (f - J₀ 1 v) (f - J₀ 1 v) = 0 := by
        rw [inner_sub_right, h1, h2, sub_self]
      have hfv : f - J₀ 1 v = 0 := inner_self_eq_zero.mp h0
      exact ⟨v, (sub_eq_zero.mp hfv).symm, hvP⟩
    · rintro ⟨v, rfl, rfl⟩ u
      exact hGreen_b b u v
  refine ⟨hJ0_surj, hGreen, hAdjoint, ?_⟩
  intro k
  let C : ℝ := max ‖R false k‖ ‖R true k‖ + 1
  have hCpos : 0 < C := by
    dsimp only [C]
    have h0 : (0 : ℝ) ≤ max ‖R false k‖ ‖R true k‖ :=
      le_trans (norm_nonneg (R false k)) (le_max_left ‖R false k‖ ‖R true k‖)
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro b f g hpair
  obtain ⟨v, hv_val, hv_P⟩ := (hAdjoint b f (J₀ k g)).mp hpair
  let w : S₀ (k + 1) := R b k g
  let w₁_raw : JetCarrier E 1 :=
    WithLp.toLp 2 fun x : JetWords 1 =>
      WithLp.ofLp (w : JetCarrier E (k + 1))
        (jetIdx (k + 1) x.1.val x.2.val ((jetWord_bound 1 x).trans (Nat.le_add_left 1 k)))
  have hw_jet := (hS₀ (k + 1) w.val).mp w.property
  have hw₁_mem : w₁_raw ∈ (S₀ 1).toSubmodule := by
    apply (hS₀ 1 w₁_raw).mpr
    constructor
    · intro i j h
      exact hw_jet.1 i j (by omega)
    · intro i j h
      exact hw_jet.2 i j (by omega)
  let w₁ : S₀ 1 := ⟨w₁_raw, hw₁_mem⟩
  have hw₁_J : J₀ 1 w₁ = J₀ (k + 1) w := by
    rw [hJ₀_val 1 w₁, hJ₀_val (k + 1) w]
  have hw₁_P : J₀ 0 (P b 0 w₁) = J₀ k g := by
    rw [hJ₀_val 0 (P b 0 w₁), hP_eval b 0 w₁ 0 0 (by omega)]
    have hPk : J₀ k (P b k w) = J₀ k g := by
      have hPRw : P b k w = g :=
        congrArg (fun F : S₀ k →L[ℝ] S₀ k => F g) (hPR b k).2
      rw [hPRw]
    rw [← hPk, hJ₀_val k (P b k w), hP_eval b k w 0 0 (by omega)]
  have hPeq : P b 0 w₁ = P b 0 v := hJ₀_inj 0 (hw₁_P.trans hv_P.symm)
  have hw₁_eq_v : w₁ = v := by
    have h1 : R b 0 (P b 0 w₁) = w₁ :=
      congrArg (fun F : S₀ 1 →L[ℝ] S₀ 1 => F w₁) (hPR b 0).1
    have h2 : R b 0 (P b 0 v) = v :=
      congrArg (fun F : S₀ 1 →L[ℝ] S₀ 1 => F v) (hPR b 0).1
    rw [← h1, hPeq, h2]
  refine ⟨?_, ?_⟩
  · rw [← hw₁_J, hw₁_eq_v, hv_val]
  · have hle : ‖R b k‖ ≤ C := by
      dsimp only [C]
      cases b with
      | false => linarith [le_max_left ‖R false k‖ ‖R true k‖]
      | true => linarith [le_max_right ‖R false k‖ ‖R true k‖]
    exact ((R b k).le_opNorm g).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg g))

private theorem build_two_sign_adjoints_and_lifts
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hT : IsSelfAdjoint T) (σ coeff : ℝ)
    (S₀ : ∀ k : ℕ, ClosedSubmodule ℝ (JetCarrier E k))
    (hS₀ : ∀ k w, w ∈ (S₀ k).toSubmodule ↔
      (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
        Task0606GenericRegularity.WeakTimeDerivative E
          (WithLp.ofLp w (jetIdx k i j (by omega))) (WithLp.ofLp w (jetIdx k (i + 1) j h))) ∧
      (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
        ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
          (WithLp.ofLp w (jetIdx k i j (by omega)) r,
            WithLp.ofLp w (jetIdx k i (j + 1) h) r) ∈ T.graph))
    (J₀ : ∀ k : ℕ, S₀ k →L[ℝ] TimeL2 E)
    (P₀ : ∀ k : ℕ, S₀ (k + 1) →L[ℝ] S₀ k)
    (R₀ : ∀ k : ℕ, S₀ k →L[ℝ] S₀ (k + 1))
    (hJ₀_inj : ∀ k, Function.Injective (J₀ k))
    (hJ₀_val : ∀ k u, J₀ k u = WithLp.ofLp (u : JetCarrier E k) (jetIdx k 0 0 (by omega)))
    (hP₀ : ∀ k (u : S₀ (k + 1)) i j (h : i + j ≤ k),
      WithLp.ofLp (P₀ k u : JetCarrier E k) (jetIdx k i j h) =
        σ • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) (i + 1) j (by omega)) +
        WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i (j + 1) (by omega)) +
        coeff • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i j (by omega)))
    (hPR₀ : ∀ k, (R₀ k).comp (P₀ k) = ContinuousLinearMap.id ℝ (S₀ (k + 1)) ∧
      (P₀ k).comp (R₀ k) = ContinuousLinearMap.id ℝ (S₀ k))
    (S₁ : ∀ k : ℕ, ClosedSubmodule ℝ (JetCarrier E k))
    (hS₁ : ∀ k w, w ∈ (S₁ k).toSubmodule ↔
      (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
        Task0606GenericRegularity.WeakTimeDerivative E
          (WithLp.ofLp w (jetIdx k i j (by omega))) (WithLp.ofLp w (jetIdx k (i + 1) j h))) ∧
      (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
        ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
          (WithLp.ofLp w (jetIdx k i j (by omega)) r,
            WithLp.ofLp w (jetIdx k i (j + 1) h) r) ∈ T.graph))
    (P₁ : ∀ k : ℕ, S₁ (k + 1) →L[ℝ] S₁ k)
    (R₁ : ∀ k : ℕ, S₁ k →L[ℝ] S₁ (k + 1))
    (hP₁ : ∀ k (u : S₁ (k + 1)) i j (h : i + j ≤ k),
      WithLp.ofLp (P₁ k u : JetCarrier E k) (jetIdx k i j h) =
        (-σ) • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) (i + 1) j (by omega)) +
        WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i (j + 1) (by omega)) +
        coeff • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i j (by omega)))
    (hPR₁ : ∀ k, (R₁ k).comp (P₁ k) = ContinuousLinearMap.id ℝ (S₁ (k + 1)) ∧
      (P₁ k).comp (R₁ k) = ContinuousLinearMap.id ℝ (S₁ k)) :
    ∃ (e : ∀ k : ℕ, S₁ k ≃L[ℝ] S₀ k),
      (∀ k (u : S₁ k), ((e k u : S₀ k) : JetCarrier E k) = (u : JetCarrier E k)) ∧
      ∃ (P : Bool → ∀ k : ℕ, S₀ (k + 1) →L[ℝ] S₀ k)
        (R : Bool → ∀ k : ℕ, S₀ k →L[ℝ] S₀ (k + 1)),
        (∀ k, P false k = P₀ k) ∧
        (∀ k, P true k = (e k).toContinuousLinearMap.comp ((P₁ k).comp (e (k + 1)).symm.toContinuousLinearMap)) ∧
        Function.Surjective (J₀ 0) ∧
        (∀ b k (u : S₀ (k + 1)) i j (h : i + j ≤ k),
          WithLp.ofLp (P b k u : JetCarrier E k) (jetIdx k i j h) =
            (if b then -σ else σ) • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) (i + 1) j (by omega)) +
            WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i (j + 1) (by omega)) +
            coeff • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i j (by omega))) ∧
        (∀ b k, (R b k).comp (P b k) = ContinuousLinearMap.id ℝ (S₀ (k + 1)) ∧
          (P b k).comp (R b k) = ContinuousLinearMap.id ℝ (S₀ k)) ∧
        (∀ (u v : S₀ 1),
          inner ℝ (J₀ 0 (P false 0 u)) (J₀ 1 v) = inner ℝ (J₀ 1 u) (J₀ 0 (P true 0 v))) ∧
        (∀ b (f g : TimeL2 E),
          (∀ u : S₀ 1, inner ℝ (J₀ 0 (P (!b) 0 u)) f = inner ℝ (J₀ 1 u) g) ↔
            ∃ v : S₀ 1, J₀ 1 v = f ∧ J₀ 0 (P b 0 v) = g) ∧
        (∀ k, ∃ C > (0 : ℝ), ∀ b (f : TimeL2 E) (g : S₀ k),
          (∀ u : S₀ 1, inner ℝ (J₀ 0 (P (!b) 0 u)) f = inner ℝ (J₀ 1 u) (J₀ k g)) →
            J₀ (k + 1) (R b k g) = f ∧ ‖R b k g‖ ≤ C * ‖g‖) := by
  let e : ∀ k : ℕ, S₁ k ≃L[ℝ] S₀ k := fun k =>
    closedSubmoduleEquivOfMemIff (S₁ k) (S₀ k) (fun w => (hS₁ k w).trans (hS₀ k w).symm)
  let P : Bool → ∀ k : ℕ, S₀ (k + 1) →L[ℝ] S₀ k := fun b k =>
    match b with
    | false => P₀ k
    | true => (e k).toContinuousLinearMap.comp ((P₁ k).comp (e (k + 1)).symm.toContinuousLinearMap)
  let R : Bool → ∀ k : ℕ, S₀ k →L[ℝ] S₀ (k + 1) := fun b k =>
    match b with
    | false => R₀ k
    | true => (e (k + 1)).toContinuousLinearMap.comp ((R₁ k).comp (e k).symm.toContinuousLinearMap)
  have hPR_both := two_sign_P_R_props E σ coeff S₀ S₁ e (fun _ _ => rfl)
    P₀ R₀ hP₀ hPR₀ P₁ R₁ hP₁ hPR₁
  have hGA := green_and_adjoint_from_signed_slots E T hT σ coeff
    S₀ hS₀ J₀ hJ₀_inj hJ₀_val P R hPR_both.1 hPR_both.2
  exact ⟨e, fun _ _ => rfl, P, R, fun _ => rfl, fun _ => rfl,
    hGA.1, hPR_both.1, hPR_both.2, hGA.2.1, hGA.2.2.1, hGA.2.2.2⟩

private theorem two_sign_cutoffs_and_left_right_defects
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (σ : ℝ)
    (S₀ S₁ : ∀ k : ℕ, ClosedSubmodule ℝ (JetCarrier E k))
    (e : ∀ k : ℕ, S₁ k ≃L[ℝ] S₀ k)
    (he_val : ∀ k (u : S₁ k), ((e k u : S₀ k) : JetCarrier E k) = (u : JetCarrier E k))
    (P₀ : ∀ k : ℕ, S₀ (k + 1) →L[ℝ] S₀ k)
    (P₁ : ∀ k : ℕ, S₁ (k + 1) →L[ℝ] S₁ k)
    (P : Bool → ∀ k : ℕ, S₀ (k + 1) →L[ℝ] S₀ k)
    (hP_false : ∀ k, P false k = P₀ k)
    (hP_true : ∀ k, P true k = (e k).toContinuousLinearMap.comp ((P₁ k).comp (e (k + 1)).symm.toContinuousLinearMap))
    (R : Bool → ∀ k : ℕ, S₀ k →L[ℝ] S₀ (k + 1))
    (hPR : ∀ b k, (R b k).comp (P b k) = ContinuousLinearMap.id ℝ (S₀ (k + 1)) ∧
      (P b k).comp (R b k) = ContinuousLinearMap.id ℝ (S₀ k))
    (χ : ℝ → ℝ)
    (Cut₀ : ∀ k : ℕ, S₀ k →L[ℝ] S₀ k)
    (hCut₀_ae : ∀ k (u : S₀ k) (i j : ℕ) (h : i + j ≤ k),
      (fun t : ℝ => WithLp.ofLp (Cut₀ k u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
        fun t => ∑ l : Fin (i + 1),
          ((i.choose l.val : ℝ) * Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) (i - l.val) t) •
            WithLp.ofLp (u : JetCarrier E k) (jetIdx k l.val j (by omega)) t)
    (hCut₀_supp : ∀ k (u : S₀ k) (i j : ℕ) (h : i + j ≤ k), ∀ᵐ t : ℝ ∂volume,
      t ∉ tsupport χ → WithLp.ofLp (Cut₀ k u : JetCarrier E k) (jetIdx k i j h) t = 0)
    (hD₀_ex : ∀ k : ℕ, ∃ D : S₀ (k + 1) →L[ℝ] S₀ k,
      D = (P₀ k).comp (Cut₀ (k + 1)) - (Cut₀ k).comp (P₀ k) ∧
      IsCompactOperator (D : S₀ (k + 1) → S₀ k) ∧
      (∀ (u : S₀ (k + 1)) (i j : ℕ) (h : i + j ≤ k),
        (fun t : ℝ => WithLp.ofLp (D u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
          fun t => ∑ l : Fin (i + 1),
            ((i.choose l.val : ℝ) * (σ * Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) (i - l.val + 1) t)) •
              WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) l.val j (by omega)) t))
    (Cut₁ : ∀ k : ℕ, S₁ k →L[ℝ] S₁ k)
    (hCut₁_ae : ∀ k (u : S₁ k) (i j : ℕ) (h : i + j ≤ k),
      (fun t : ℝ => WithLp.ofLp (Cut₁ k u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
        fun t => ∑ l : Fin (i + 1),
          ((i.choose l.val : ℝ) * Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) (i - l.val) t) •
            WithLp.ofLp (u : JetCarrier E k) (jetIdx k l.val j (by omega)) t)
    (hD₁_ex : ∀ k : ℕ, ∃ D : S₁ (k + 1) →L[ℝ] S₁ k,
      D = (P₁ k).comp (Cut₁ (k + 1)) - (Cut₁ k).comp (P₁ k) ∧
      IsCompactOperator (D : S₁ (k + 1) → S₁ k) ∧
      (∀ (u : S₁ (k + 1)) (i j : ℕ) (h : i + j ≤ k),
        (fun t : ℝ => WithLp.ofLp (D u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
          fun t => ∑ l : Fin (i + 1),
            ((i.choose l.val : ℝ) * ((-σ) * Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) (i - l.val + 1) t)) •
              WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) l.val j (by omega)) t)) :
    ∃ Cut : ∀ k : ℕ, S₀ k →L[ℝ] S₀ k,
      (∀ k (u : S₀ k) (i j : ℕ) (h : i + j ≤ k),
        (fun t : ℝ => WithLp.ofLp (Cut k u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
          fun t => ∑ l : Fin (i + 1),
            ((i.choose l.val : ℝ) * Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) (i - l.val) t) •
              WithLp.ofLp (u : JetCarrier E k) (jetIdx k l.val j (by omega)) t) ∧
      (∀ k (u : S₀ k) (i j : ℕ) (h : i + j ≤ k), ∀ᵐ t : ℝ ∂volume,
        t ∉ tsupport χ → WithLp.ofLp (Cut k u : JetCarrier E k) (jetIdx k i j h) t = 0) ∧
      ∀ b k, ∃ D : S₀ (k + 1) →L[ℝ] S₀ k,
        D = (P b k).comp (Cut (k + 1)) - (Cut k).comp (P b k) ∧
        IsCompactOperator (D : S₀ (k + 1) → S₀ k) ∧
        (∀ (u : S₀ (k + 1)) (i j : ℕ) (h : i + j ≤ k),
          (fun t : ℝ => WithLp.ofLp (D u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
            fun t => ∑ l : Fin (i + 1),
              ((i.choose l.val : ℝ) *
                ((if b then -σ else σ) * Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) (i - l.val + 1) t)) •
                WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) l.val j (by omega)) t) ∧
        let Lcut := (R b k).comp (Cut k)
        let Rcut := (Cut (k + 1)).comp (R b k)
        let EL := -((R b k).comp D)
        let ER := D.comp (R b k)
        Lcut.comp (P b k) = Cut (k + 1) + EL ∧
        (P b k).comp Rcut = Cut k + ER ∧
        IsCompactOperator (EL : S₀ (k + 1) → S₀ (k + 1)) ∧
        IsCompactOperator (ER : S₀ k → S₀ k) := by
  have he_symm_val (k : ℕ) (u : S₀ k) : (((e k).symm u : S₁ k) : JetCarrier E k) = (u : JetCarrier E k) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using (he_val k ((e k).symm u)).symm
  have hCut_eq (k : ℕ) :
      (e k).toContinuousLinearMap.comp ((Cut₁ k).comp (e k).symm.toContinuousLinearMap) = Cut₀ k := by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    apply PiLp.ext
    intro x
    have hx : x = jetIdx k x.1.val x.2.val (jetWord_bound k x) := by
      cases x
      rfl
    rw [hx]
    apply Lp.ext
    have h1 := hCut₁_ae k ((e k).symm u) x.1.val x.2.val (jetWord_bound k x)
    have h0 := hCut₀_ae k u x.1.val x.2.val (jetWord_bound k x)
    rw [he_symm_val k u] at h1
    change (fun t : ℝ => WithLp.ofLp ((e k (Cut₁ k ((e k).symm u)) : S₀ k) : JetCarrier E k)
      (jetIdx k x.1.val x.2.val (jetWord_bound k x)) t) =ᵐ[volume] _
    rw [he_val k]
    exact h1.trans h0.symm
  refine ⟨Cut₀, hCut₀_ae, hCut₀_supp, ?_⟩
  intro b k
  have hD_exists :
      ∃ D : S₀ (k + 1) →L[ℝ] S₀ k,
        D = (P b k).comp (Cut₀ (k + 1)) - (Cut₀ k).comp (P b k) ∧
        IsCompactOperator (D : S₀ (k + 1) → S₀ k) ∧
        (∀ (u : S₀ (k + 1)) (i j : ℕ) (h : i + j ≤ k),
          (fun t : ℝ => WithLp.ofLp (D u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
            fun t => ∑ l : Fin (i + 1),
              ((i.choose l.val : ℝ) *
                ((if b then -σ else σ) * Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) (i - l.val + 1) t)) •
                WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) l.val j (by omega)) t) := by
    cases b with
    | false =>
      rw [hP_false k]
      simpa only [Bool.false_eq_true, ↓reduceIte] using hD₀_ex k
    | true =>
      obtain ⟨D₁, hD₁_eq, hD₁_compact, hD₁_ae⟩ := hD₁_ex k
      let D : S₀ (k + 1) →L[ℝ] S₀ k :=
        (e k).toContinuousLinearMap.comp (D₁.comp (e (k + 1)).symm.toContinuousLinearMap)
      have hD_eq : D = (P true k).comp (Cut₀ (k + 1)) - (Cut₀ k).comp (P true k) := by
        apply ContinuousLinearMap.ext
        intro u
        have hCutk1 : Cut₀ (k + 1) u = e (k + 1) (Cut₁ (k + 1) ((e (k + 1)).symm u)) :=
          (congrArg (fun F : S₀ (k + 1) →L[ℝ] S₀ (k + 1) => F u) (hCut_eq (k + 1))).symm
        have hCutk : Cut₀ k (P true k u) = e k (Cut₁ k ((e k).symm (P true k u))) :=
          (congrArg (fun F : S₀ k →L[ℝ] S₀ k => F (P true k u)) (hCut_eq k)).symm
        have hD1u : D₁ ((e (k + 1)).symm u) =
            P₁ k (Cut₁ (k + 1) ((e (k + 1)).symm u)) - Cut₁ k (P₁ k ((e (k + 1)).symm u)) :=
          congrArg (fun F : S₁ (k + 1) →L[ℝ] S₁ k => F ((e (k + 1)).symm u)) hD₁_eq
        change e k (D₁ ((e (k + 1)).symm u)) = P true k (Cut₀ (k + 1) u) - Cut₀ k (P true k u)
        rw [hD1u, map_sub, hCutk1, hCutk, hP_true k]
        change e k (P₁ k (Cut₁ (k + 1) ((e (k + 1)).symm u))) -
            e k (Cut₁ k (P₁ k ((e (k + 1)).symm u))) =
          e k (P₁ k ((e (k + 1)).symm (e (k + 1) (Cut₁ (k + 1) ((e (k + 1)).symm u))))) -
            e k (Cut₁ k ((e k).symm (e k (P₁ k ((e (k + 1)).symm u)))))
        rw [(e (k + 1)).symm_apply_apply, (e k).symm_apply_apply]
      have hD_compact : IsCompactOperator (D : S₀ (k + 1) → S₀ k) :=
        (hD₁_compact.comp_clm (e (k + 1)).symm.toContinuousLinearMap).clm_comp
          (e k).toContinuousLinearMap
      refine ⟨D, hD_eq, hD_compact, ?_⟩
      intro u i j h
      have h1 := hD₁_ae ((e (k + 1)).symm u) i j h
      rw [he_symm_val (k + 1) u] at h1
      change (fun t : ℝ => WithLp.ofLp ((e k (D₁ ((e (k + 1)).symm u)) : S₀ k) : JetCarrier E k)
        (jetIdx k i j h) t) =ᵐ[volume] _
      rw [he_val k]
      simpa only [↓reduceIte] using h1
  obtain ⟨D, hDeq, hDcomp, hDae⟩ := hD_exists
  let Lcut := (R b k).comp (Cut₀ k)
  let Rcut := (Cut₀ (k + 1)).comp (R b k)
  let EL := -((R b k).comp D)
  let ER := D.comp (R b k)
  have hLP : Lcut.comp (P b k) = Cut₀ (k + 1) + EL := by
    apply ContinuousLinearMap.ext
    intro u
    have hRP : R b k (P b k (Cut₀ (k + 1) u)) = Cut₀ (k + 1) u :=
      congrArg (fun F : S₀ (k + 1) →L[ℝ] S₀ (k + 1) => F (Cut₀ (k + 1) u)) (hPR b k).1
    change R b k (Cut₀ k (P b k u)) = Cut₀ (k + 1) u + -(R b k (D u))
    rw [hDeq]
    change R b k (Cut₀ k (P b k u)) =
      Cut₀ (k + 1) u + -(R b k (P b k (Cut₀ (k + 1) u) - Cut₀ k (P b k u)))
    rw [map_sub, hRP]
    abel
  have hPRcut : (P b k).comp Rcut = Cut₀ k + ER := by
    apply ContinuousLinearMap.ext
    intro f
    have hPRf : P b k (R b k f) = f :=
      congrArg (fun F : S₀ k →L[ℝ] S₀ k => F f) (hPR b k).2
    change P b k (Cut₀ (k + 1) (R b k f)) = Cut₀ k f + D (R b k f)
    rw [hDeq]
    change P b k (Cut₀ (k + 1) (R b k f)) =
      Cut₀ k f + (P b k (Cut₀ (k + 1) (R b k f)) - Cut₀ k (P b k (R b k f)))
    rw [hPRf]
    abel
  have hEL_compact : IsCompactOperator (EL : S₀ (k + 1) → S₀ (k + 1)) := by
    have heq : EL = (-(R b k)).comp D := ContinuousLinearMap.ext fun _ => rfl
    rw [heq]
    exact hDcomp.clm_comp (-(R b k))
  have hER_compact : IsCompactOperator (ER : S₀ k → S₀ k) := hDcomp.comp_clm (R b k)
  exact ⟨D, hDeq, hDcomp, hDae, hLP, hPRcut, hEL_compact, hER_compact⟩

private abbrev SignedSlotE
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (σ coeff : ℝ) : Prop :=
  let L := TimeL2 E
  let Words := fun k : ℕ => Σ i : Fin (k + 1), Fin (k + 1 - i.val)
  let W := fun k : ℕ => PiLp 2 (fun _ : Words k => L)
  let idx := fun (k i j : ℕ) (h : i + j ≤ k) =>
    (⟨⟨i, by omega⟩, ⟨j, by change j < k + 1 - i; omega⟩⟩ : Words k)
  let jet := fun (k : ℕ) (w : W k) =>
    (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
      Task0606GenericRegularity.WeakTimeDerivative E
        (WithLp.ofLp w (idx k i j (by omega))) (WithLp.ofLp w (idx k (i + 1) j h))) ∧
    (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
        (WithLp.ofLp w (idx k i j (by omega)) r,
          WithLp.ofLp w (idx k i (j + 1) h) r) ∈ T.graph)
  ∃ S : ∀ k : ℕ, ClosedSubmodule ℝ (W k),
    (∀ k w, w ∈ (S k).toSubmodule ↔ jet k w) ∧
    ∃ (J : ∀ k : ℕ, S k →L[ℝ] L) (P : ∀ k : ℕ, S (k + 1) →L[ℝ] S k)
      (R : ∀ k : ℕ, S k →L[ℝ] S (k + 1)),
      (∀ k, Function.Injective (J k)) ∧
      (∀ k u, J k u = WithLp.ofLp (u : W k) (idx k 0 0 (by omega))) ∧
      (∀ k (u : S (k + 1)) i j (h : i + j ≤ k),
        WithLp.ofLp (P k u : W k) (idx k i j h) =
          σ • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) (i + 1) j (by omega)) +
          WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i (j + 1) (by omega)) +
          coeff • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i j (by omega))) ∧
      (∀ k, (R k).comp (P k) = ContinuousLinearMap.id ℝ (S (k + 1)) ∧
        (P k).comp (R k) = ContinuousLinearMap.id ℝ (S k)) ∧
      (∀ k, ∃ C > (0 : ℝ), ∀ (f : S k), ‖R k f‖ ≤ C * ‖f‖) ∧
      (∀ k (u : S 1) (f : S k), J 0 (P 0 u) = J k f →
        ∃ v : S (k + 1), J (k + 1) v = J 1 u) ∧
      ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioi 1 →
      let derivN : ℕ → ℝ → ℝ := fun i => Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) i
      ∃ Cut : ∀ k : ℕ, S k →L[ℝ] S k,
        (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k),
          (fun t : ℝ => WithLp.ofLp (Cut k u : W k) (idx k i j h) t) =ᵐ[volume]
            fun t => ∑ l : Fin (i + 1),
              ((i.choose l.val : ℝ) * derivN (i - l.val) t) •
                WithLp.ofLp (u : W k) (idx k l.val j (by omega)) t) ∧
        (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k), ∀ᵐ t : ℝ ∂volume,
          t ∉ tsupport χ → WithLp.ofLp (Cut k u : W k) (idx k i j h) t = 0) ∧
        ∀ k : ℕ, ∃ D : S (k + 1) →L[ℝ] S k,
          D = (P k).comp (Cut (k + 1)) - (Cut k).comp (P k) ∧
          IsCompactOperator (D : S (k + 1) → S k) ∧
          (∀ (u : S (k + 1)) (i j : ℕ) (h : i + j ≤ k),
            (fun t : ℝ => WithLp.ofLp (D u : W k) (idx k i j h) t) =ᵐ[volume]
              fun t => ∑ l : Fin (i + 1),
                ((i.choose l.val : ℝ) * (σ * derivN (i - l.val + 1) t)) •
                  WithLp.ofLp (u : W (k + 1)) (idx (k + 1) l.val j (by omega)) t) ∧
          let Rc := (Cut (k + 1)).comp (R k)
          let err := D.comp (R k)
          (P k).comp Rc = Cut k + err ∧ IsCompactOperator (err : S k → S k) ∧
          let Half := Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi 1))
          let HalfWords := PiLp 2 (fun _ : Words k => Half)
          ∃ res : S k →L[ℝ] HalfWords,
            (∀ (u : S k) (i j : ℕ) (h : i + j ≤ k),
              (fun t : ℝ => WithLp.ofLp (res u) (idx k i j h) t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)]
                fun t => WithLp.ofLp (u : W k) (idx k i j h) t) ∧
            res.comp ((P k).comp Rc) = res.comp (Cut k) + res.comp err ∧
            IsCompactOperator (res.comp err : S k → HalfWords)

private abbrev TargetConclusionE
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (σ coeff : ℝ) : Prop :=
  let L := TimeL2 E
  let Words := fun k : ℕ => Σ i : Fin (k + 1), Fin (k + 1 - i.val)
  let W := fun k : ℕ => PiLp 2 (fun _ : Words k => L)
  let idx := fun (k i j : ℕ) (h : i + j ≤ k) =>
    (⟨⟨i, by omega⟩, ⟨j, by change j < k + 1 - i; omega⟩⟩ : Words k)
  let jet := fun (k : ℕ) (w : W k) =>
    (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
      Task0606GenericRegularity.WeakTimeDerivative E
        (WithLp.ofLp w (idx k i j (by omega))) (WithLp.ofLp w (idx k (i + 1) j h))) ∧
    (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
        (WithLp.ofLp w (idx k i j (by omega)) r,
          WithLp.ofLp w (idx k i (j + 1) h) r) ∈ T.graph)
  let sign := fun dual : Bool => if dual then -σ else σ
  ∃ S : ∀ k : ℕ, ClosedSubmodule ℝ (W k),
    (∀ k w, w ∈ (S k).toSubmodule ↔ jet k w) ∧
    ∃ (J : ∀ k : ℕ, S k →L[ℝ] L)
      (P : Bool → ∀ k : ℕ, S (k + 1) →L[ℝ] S k)
      (R : Bool → ∀ k : ℕ, S k →L[ℝ] S (k + 1)),
      (∀ k, Function.Injective (J k)) ∧ Function.Surjective (J 0) ∧
      (∀ k u, J k u = WithLp.ofLp (u : W k) (idx k 0 0 (by omega))) ∧
      (∀ b k (u : S (k + 1)) i j (h : i + j ≤ k),
        WithLp.ofLp (P b k u : W k) (idx k i j h) =
          (sign b) • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) (i + 1) j (by omega)) +
          WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i (j + 1) (by omega)) +
          coeff • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i j (by omega))) ∧
      (∀ b k, (R b k).comp (P b k) = ContinuousLinearMap.id ℝ (S (k + 1)) ∧
        (P b k).comp (R b k) = ContinuousLinearMap.id ℝ (S k)) ∧
      (∀ (u v : S 1),
        inner ℝ (J 0 (P false 0 u)) (J 1 v) = inner ℝ (J 1 u) (J 0 (P true 0 v))) ∧
      (∀ b (f g : L),
        (∀ u : S 1, inner ℝ (J 0 (P (!b) 0 u)) f = inner ℝ (J 1 u) g) ↔
          ∃ v : S 1, J 1 v = f ∧ J 0 (P b 0 v) = g) ∧
      (∀ k, ∃ C > (0 : ℝ), ∀ b (f : L) (g : S k),
        (∀ u : S 1, inner ℝ (J 0 (P (!b) 0 u)) f = inner ℝ (J 1 u) (J k g)) →
          J (k + 1) (R b k g) = f ∧ ‖R b k g‖ ≤ C * ‖g‖) ∧
      ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioi 1 →
        let derivN : ℕ → ℝ → ℝ := fun i => Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) i
        ∃ Cut : ∀ k : ℕ, S k →L[ℝ] S k,
          (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k),
            (fun t : ℝ => WithLp.ofLp (Cut k u : W k) (idx k i j h) t) =ᵐ[volume]
              fun t => ∑ l : Fin (i + 1),
                ((i.choose l.val : ℝ) * derivN (i - l.val) t) •
                  WithLp.ofLp (u : W k) (idx k l.val j (by omega)) t) ∧
          (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k), ∀ᵐ t : ℝ ∂volume,
            t ∉ tsupport χ → WithLp.ofLp (Cut k u : W k) (idx k i j h) t = 0) ∧
          ∀ b k, ∃ D : S (k + 1) →L[ℝ] S k,
            D = (P b k).comp (Cut (k + 1)) - (Cut k).comp (P b k) ∧
            IsCompactOperator (D : S (k + 1) → S k) ∧
            (∀ (u : S (k + 1)) (i j : ℕ) (h : i + j ≤ k),
              (fun t : ℝ => WithLp.ofLp (D u : W k) (idx k i j h) t) =ᵐ[volume]
                fun t => ∑ l : Fin (i + 1),
                  ((i.choose l.val : ℝ) * (sign b * derivN (i - l.val + 1) t)) •
                    WithLp.ofLp (u : W (k + 1)) (idx (k + 1) l.val j (by omega)) t) ∧
            let Lcut := (R b k).comp (Cut k)
            let Rcut := (Cut (k + 1)).comp (R b k)
            let EL := -((R b k).comp D)
            let ER := D.comp (R b k)
            Lcut.comp (P b k) = Cut (k + 1) + EL ∧
            (P b k).comp Rcut = Cut k + ER ∧
            IsCompactOperator (EL : S (k + 1) → S (k + 1)) ∧
            IsCompactOperator (ER : S k → S k)

private theorem two_sign_from_slot_pair
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hT : IsSelfAdjoint T) (σ coeff : ℝ)
    (hslot₀ : SignedSlotE E T σ coeff)
    (hslot₁ : SignedSlotE E T (-σ) coeff) :
    TargetConclusionE E T σ coeff := by
  rcases hslot₀ with ⟨S₀, hS₀, J₀, P₀, R₀, hJ₀_inj, hJ₀_val, hP₀, hPR₀, _, _, hCut₀_all⟩
  rcases hslot₁ with ⟨S₁, hS₁, _J₁, P₁, R₁, _, _, hP₁, hPR₁, _, _, hCut₁_all⟩
  have hBuild := build_two_sign_adjoints_and_lifts E T hT σ coeff
    S₀ hS₀ J₀ P₀ R₀ hJ₀_inj hJ₀_val hP₀ hPR₀
    S₁ hS₁ P₁ R₁ hP₁ hPR₁
  obtain ⟨e, he_val, P, R, hP_false, hP_true, hJ0_surj, hP_eval, hPR,
    hGreen, hAdj, hLift⟩ := hBuild
  refine ⟨S₀, hS₀, J₀, P, R,
    hJ₀_inj, hJ0_surj, hJ₀_val, hP_eval, hPR, hGreen, hAdj, hLift, ?_⟩
  intro χ hχ hcχ hχsupp
  rcases hCut₀_all χ hχ hcχ hχsupp with ⟨Cut₀, hCut₀_ae, hCut₀_supp, hD₀_all⟩
  rcases hCut₁_all χ hχ hcχ hχsupp with ⟨Cut₁, hCut₁_ae, _, hD₁_all⟩
  exact two_sign_cutoffs_and_left_right_defects E σ S₀ S₁ e he_val
    P₀ P₁ P hP_false hP_true R hPR χ Cut₀ hCut₀_ae hCut₀_supp
    (fun k => by
      rcases hD₀_all k with ⟨D, hDeq, hDcomp, hDae, _⟩
      exact ⟨D, hDeq, hDcomp, hDae⟩)
    Cut₁ hCut₁_ae
    (fun k => by
      rcases hD₁_all k with ⟨D, hDeq, hDcomp, hDae, _⟩
      exact ⟨D, hDeq, hDcomp, hDae⟩)

set_option backward.isDefEq.respectTransparency false in
theorem the_actual_rc_end_graphs_have_their_closed_adjoint_higher_lifts_and_left_defects :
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
  let L := TimeL2 E
  ∃ eta : ℝ, 0 < eta ∧
  ∀ (δ : ℝ), 0 < δ → δ < eta / 2 →
  ∀ (s : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let shift := if s then (0 : ℝ) else -δ
  let gap := if s then eta else δ
  let a : ℝ := 0
  let Words := fun k : ℕ => Σ i : Fin (k + 1), Fin (k + 1 - i.val)
  let W := fun k : ℕ => PiLp 2 (fun _ : Words k => L)
  let idx := fun (k i j : ℕ) (h : i + j ≤ k) =>
    (⟨⟨i, by omega⟩, ⟨j, by change j < k + 1 - i; omega⟩⟩ : Words k)
  let jet := fun (k : ℕ) (w : W k) =>
    (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
      Task0606GenericRegularity.WeakTimeDerivative E
        (WithLp.ofLp w (idx k i j (by omega))) (WithLp.ofLp w (idx k (i + 1) j h))) ∧
    (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
        (WithLp.ofLp w (idx k i j (by omega)) r,
          WithLp.ofLp w (idx k i (j + 1) h) r) ∈ (T s).graph)
  let sign := fun dual : Bool => if dual then -σ else σ
  ∃ S : ∀ k : ℕ, ClosedSubmodule ℝ (W k),
    (∀ k w, w ∈ (S k).toSubmodule ↔ jet k w) ∧
    ∃ (J : ∀ k : ℕ, S k →L[ℝ] L)
      (P : Bool → ∀ k : ℕ, S (k + 1) →L[ℝ] S k)
      (R : Bool → ∀ k : ℕ, S k →L[ℝ] S (k + 1)),
      (∀ k, Function.Injective (J k)) ∧ Function.Surjective (J 0) ∧
      (∀ k u, J k u = WithLp.ofLp (u : W k) (idx k 0 0 (by omega))) ∧
      (∀ b k (u : S (k + 1)) i j (h : i + j ≤ k),
        WithLp.ofLp (P b k u : W k) (idx k i j h) =
          (sign b) • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) (i + 1) j (by omega)) +
          WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i (j + 1) (by omega)) +
          (shift - a) • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i j (by omega))) ∧
      (∀ b k, (R b k).comp (P b k) = ContinuousLinearMap.id ℝ (S (k + 1)) ∧
        (P b k).comp (R b k) = ContinuousLinearMap.id ℝ (S k)) ∧
      (∀ (u v : S 1),
        inner ℝ (J 0 (P false 0 u)) (J 1 v) = inner ℝ (J 1 u) (J 0 (P true 0 v))) ∧
      (∀ b (f g : L),
        (∀ u : S 1, inner ℝ (J 0 (P (!b) 0 u)) f = inner ℝ (J 1 u) g) ↔
          ∃ v : S 1, J 1 v = f ∧ J 0 (P b 0 v) = g) ∧
      (∀ k, ∃ C > (0 : ℝ), ∀ b (f : L) (g : S k),
        (∀ u : S 1, inner ℝ (J 0 (P (!b) 0 u)) f = inner ℝ (J 1 u) (J k g)) →
          J (k + 1) (R b k g) = f ∧ ‖R b k g‖ ≤ C * ‖g‖) ∧
      ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioi 1 →
        let derivN : ℕ → ℝ → ℝ := fun i => Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) i
        ∃ Cut : ∀ k : ℕ, S k →L[ℝ] S k,
          (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k),
            (fun t : ℝ => WithLp.ofLp (Cut k u : W k) (idx k i j h) t) =ᵐ[volume]
              fun t => ∑ l : Fin (i + 1),
                ((i.choose l.val : ℝ) * derivN (i - l.val) t) •
                  WithLp.ofLp (u : W k) (idx k l.val j (by omega)) t) ∧
          (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k), ∀ᵐ t : ℝ ∂volume,
            t ∉ tsupport χ → WithLp.ofLp (Cut k u : W k) (idx k i j h) t = 0) ∧
          ∀ b k, ∃ D : S (k + 1) →L[ℝ] S k,
            D = (P b k).comp (Cut (k + 1)) - (Cut k).comp (P b k) ∧
            IsCompactOperator (D : S (k + 1) → S k) ∧
            (∀ (u : S (k + 1)) (i j : ℕ) (h : i + j ≤ k),
              (fun t : ℝ => WithLp.ofLp (D u : W k) (idx k i j h) t) =ᵐ[volume]
                fun t => ∑ l : Fin (i + 1),
                  ((i.choose l.val : ℝ) * (sign b * derivN (i - l.val + 1) t)) •
                    WithLp.ofLp (u : W (k + 1)) (idx (k + 1) l.val j (by omega)) t) ∧
            let Lcut := (R b k).comp (Cut k)
            let Rcut := (Cut (k + 1)).comp (R b k)
            let EL := -((R b k).comp D)
            let ER := D.comp (R b k)
            Lcut.comp (P b k) = Cut (k + 1) + EL ∧
            (P b k).comp Rcut = Cut k + ER ∧
            IsCompactOperator (EL : S (k + 1) → S (k + 1)) ∧
            IsCompactOperator (ER : S k → S k) := by
  intro m hm n hnu hlarge z₀ lambda hlo
  dsimp only
  have h76 := OriginalASDTwoEndsHaveAllOrderRightCompactCutoffGraphDefects.the_same_original_rc_end_inverses_have_all_order_compact_right_cutoff_defects
    m hm n hnu hlarge z₀ lambda hlo
  have h18 := OriginalASDEndHessianCylinderParametrix.original_rc_normalized_native_hessian_has_its_maximal_domain_and_kernel
    m hm n hnu hlarge z₀ lambda hlo
  let eta : ℝ := Classical.choose h76
  have heta : 0 < eta := (Classical.choose_spec h76).1
  have h76_body := (Classical.choose_spec h76).2
  refine ⟨eta, heta, ?_⟩
  intro δ hδ hδsmall s σ hσ
  have hnegσ : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by norm_num)
  exact two_sign_from_slot_pair
    (H (SourceMarkedFamilyAlignment.sourceRepresentative m) (n : ℝ))
    (minimalHessian (SourceMarkedFamilyAlignment.sourceRepresentative m) hnu z₀
      ((if s then SourceOriginalCollarGaugeNormalization.residueB m hm lambda
        else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val).form)
      ((if s then SourceOriginalCollarGaugeNormalization.residueB m hm lambda
        else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val).mem_su2)
      ((if s then SourceOriginalCollarGaugeNormalization.residueB m hm lambda
        else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val).smooth))
    (h18.1 s).1 σ ((if s then (0 : ℝ) else -δ) - 0)
    (h76_body δ hδ hδsmall s σ hσ)
    (h76_body δ hδ hδsmall s (-σ) hnegσ)

end KnotHolonomy.ProofExecution20261113.OriginalASDTwoEndsHaveTheSameHigherAdjointsAndLeftCutoffDefects
