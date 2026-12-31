import KnotHolonomy.Unknotting.DiagramEquivalence.SingleCrossingDiagramChambers
import KnotHolonomy.Unknotting.DiagramEquivalence.CircleTangentComparison
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Transversality of the actual tracked crossing height gap

Actual moving source points need only be differentiable at the crossing time.
Their source velocities are scalar multiples of the canonical circle direction.
The tracked planar equality therefore converts ambient event transversality into
a nonzero derivative of the actual third-coordinate gap.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace KnotHolonomy.Unknotting.DiagramEquivalence.CrossingGapTransversality
open DiagramReparametrization CircleTangentComparison DiagramStability
open SingleCrossingDiagramChambers

/-- The actual time velocity at the central time and a fixed source point. -/
def timeVelocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × Circle → E) (p : Circle) : E := deriv (fun t : ℝ => F (t, p)) 0

/-- Differentiating a locally differentiable moving source adds its actual
angular velocity with a scalar coefficient determined by its tangent. -/
theorem exists_tracked_velocity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × Circle → E} {η : ℝ → Circle}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hη : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) η 0) :
    ∃ a : ℝ, HasDerivAt (fun t : ℝ => F (t, η t))
      (timeVelocity F (η 0) + a • angularVelocity (fun x => F (0, x)) (η 0)) 0 := by
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  let w : TangentSpace (𝓡 1) (η 0) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) η 0 e
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 1) (η 0)) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hdim (angularDirection_ne_zero (η 0)) w
  have hFd := hF.mdifferentiable (by simp) (0, η 0)
  have hpair := (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ))).prodMk hη
  have hprod : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (fun t : ℝ => (t, η t)) 0 =
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))).prod
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) η 0) := by
    simpa only [mfderiv_id, id_eq] using
      (mfderiv_prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ))) hη)
  have heval : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (fun t : ℝ => (t, η t)) 0 e = (e, w) := by
    rw [hprod]
    rfl
  have hchain : deriv (fun t : ℝ => F (t, η t)) 0 =
      mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) F (0, η 0) (e, w) := by
    have h := mvfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ).prod (𝓡 1))
      (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) hFd hpair rfl e
    dsimp only [Function.comp_def, id_eq] at h
    rw [heval] at h
    simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      fderiv_apply_one_eq_deriv, e] using h
  have hsplit : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) F (0, η 0) (e, w) =
      mvfderiv 𝓘(ℝ, ℝ) (fun t : ℝ => F (t, η 0)) 0 e +
      mvfderiv (𝓡 1) (fun x => F (0, x)) (η 0) w := by
    exact mfderiv_prod_eq_add_apply hFd
  have ht : mvfderiv 𝓘(ℝ, ℝ) (fun t : ℝ => F (t, η 0)) 0 e =
      timeVelocity F (η 0) := by
    simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, e,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      fderiv_apply_one_eq_deriv, timeVelocity]
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => F (0, x)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hang : angularVelocity (fun x => F (0, x)) (η 0) =
      mvfderiv (𝓡 1) (fun x => F (0, x)) (η 0) (angularDirection (η 0)) :=
    deriv_comp_angularCurve hs (η 0)
  refine ⟨a, ?_⟩
  have hd := (hFd.comp 0 hpair).differentiableAt.hasDerivAt
  dsimp only [Function.comp_def, id_eq] at hd
  rw [hchain, hsplit, ht, ← ha, map_smul, ← hang] at hd
  exact hd

/-- The full tracked spatial gap has derivative with vanishing first two
coordinates. Both angular correction coefficients come from the moving nodes. -/
theorem exists_gap_velocity {D : Diagram} {F : ℝ × Circle → Space}
    (T : Tracking D (planeFamily F) 0)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (c : OrderedDouble D.curve) :
    ∃ a b κ : ℝ, HasDerivAt (gap T c) κ 0 ∧
      (timeVelocity F c.val.1 + a • angularVelocity (fun x => F (0, x)) c.val.1) -
        (timeVelocity F c.val.2 + b • angularVelocity (fun x => F (0, x)) c.val.2) =
        ![0, 0, κ] := by
  have hn (d : OrderedDouble D.curve) :
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (T.node d) 0 :=
    ((T.node_smooth d).contMDiffAt (T.open_domain.mem_nhds T.base_mem)).mdifferentiableAt (by simp)
  obtain ⟨a, ha⟩ := exists_tracked_velocity hF (hn c)
  obtain ⟨b, hb⟩ := exists_tracked_velocity hF (hn (swapDouble c))
  simp only [T.node_base, swapDouble_fst] at ha hb
  let V : Space :=
    (timeVelocity F c.val.1 + a • angularVelocity (fun x => F (0, x)) c.val.1) -
      (timeVelocity F c.val.2 + b • angularVelocity (fun x => F (0, x)) c.val.2)
  have hd : HasDerivAt (fun t : ℝ => F (t, T.node c t) - F (t, T.node (swapDouble c) t)) V 0 :=
    ha.sub hb
  have hp := PlanarLift.projection.hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (fun t : ℝ => PlanarLift.projection
      (F (t, T.node c t) - F (t, T.node (swapDouble c) t))) =ᶠ[𝓝 0]
      (fun _ => (0 : Plane)) := by
    filter_upwards [T.open_domain.mem_nhds T.base_mem] with t ht
    rw [map_sub]
    exact sub_eq_zero.mpr (T.pairAt t ht c).property.2
  have hp0 : PlanarLift.projection V = 0 :=
    (hp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 (0 : Plane))
  have hv : V = ![0, 0, V 2] := by
    funext i
    fin_cases i
    · exact congrFun hp0 0
    · exact congrFun hp0 1
    · rfl
  refine ⟨a, b, V 2, ?_, hv⟩
  have hh := (ContinuousLinearMap.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [gap, heightFamily, Function.comp_def, Pi.sub_apply, ContinuousLinearMap.proj_apply] using! hh

/-- Ambient crossing transversality forces a nonzero derivative of the literal
tracked height gap. No normalization or sign of that derivative is assumed. -/
theorem exists_gap_deriv_ne_zero {D : Diagram} {F : ℝ × Circle → Space}
    (T : Tracking D (planeFamily F) 0)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (c : OrderedDouble D.curve)
    (hli : LinearIndependent ℝ
      ![angularVelocity (fun x => F (0, x)) c.val.1,
        angularVelocity (fun x => F (0, x)) c.val.2,
        timeVelocity F c.val.1 - timeVelocity F c.val.2]) :
    ∃ κ : ℝ, HasDerivAt (gap T c) κ 0 ∧ κ ≠ 0 := by
  obtain ⟨a, b, κ, hd, hv⟩ := exists_gap_velocity T hF c
  refine ⟨κ, hd, ?_⟩
  intro hk
  have hzero : a • angularVelocity (fun x => F (0, x)) c.val.1 +
      (-b) • angularVelocity (fun x => F (0, x)) c.val.2 +
      (1 : ℝ) • (timeVelocity F c.val.1 - timeVelocity F c.val.2) = 0 := by
    calc
      _ = (timeVelocity F c.val.1 + a • angularVelocity (fun x => F (0, x)) c.val.1) -
          (timeVelocity F c.val.2 + b • angularVelocity (fun x => F (0, x)) c.val.2) := by module
      _ = 0 := by
        have hzv : (![0, 0, 0] : Space) = 0 := by ext i; fin_cases i <;> rfl
        simpa only [hk, hzv] using hv
  have hc := Fintype.linearIndependent_iff.mp hli (![a, -b, 1] : Fin 3 → ℝ)
    (by simpa [Fin.sum_univ_succ, add_assoc] using hzero) (2 : Fin 3)
  norm_num at hc

private theorem signs_of_positive_deriv {g : ℝ → ℝ} {κ : ℝ}
    (hd : HasDerivAt g κ 0) (hzero : g 0 = 0) (hk : 0 < κ) :
    (∀ᶠ t in 𝓝[<] (0 : ℝ), g t < 0) ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t) := by
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope g 0 t :=
    hd.tendsto_slope (Ioi_mem_nhds hk)
  constructor
  · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE 0), eventually_mem_nhdsWithin] with t ht hneg
    have hr : 0 < g t / t := by simpa [slope_def_field, hzero] using ht
    rcases div_pos_iff.mp hr with ⟨_, h⟩ | ⟨h, _⟩
    · exact False.elim (not_lt_of_ge (show t ≤ 0 from le_of_lt hneg) h)
    · exact h
  · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE 0), eventually_mem_nhdsWithin] with t ht hpos
    have hr : 0 < g t / t := by simpa [slope_def_field, hzero] using ht
    rcases div_pos_iff.mp hr with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact False.elim (not_lt_of_ge (show 0 ≤ t from le_of_lt hpos) h)

/-- At an actual spatial coincidence, the two punctured time sides have
opposite tracked height signs; either orientation is allowed. -/
theorem gap_opposite_signs {D : Diagram} {F : ℝ × Circle → Space}
    (T : Tracking D (planeFamily F) 0)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (c : OrderedDouble D.curve)
    (hcentral : F (0, c.val.1) = F (0, c.val.2))
    (hli : LinearIndependent ℝ
      ![angularVelocity (fun x => F (0, x)) c.val.1,
        angularVelocity (fun x => F (0, x)) c.val.2,
        timeVelocity F c.val.1 - timeVelocity F c.val.2]) :
    ((∀ᶠ t in 𝓝[<] (0 : ℝ), gap T c t < 0) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < gap T c t)) ∨
    ((∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < gap T c t) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), gap T c t < 0)) := by
  obtain ⟨κ, hd, hk⟩ := exists_gap_deriv_ne_zero T hF c hli
  have hz : gap T c 0 = 0 := by
    rw [gap_base]
    exact sub_eq_zero.mpr (congrFun hcentral 2)
  rcases lt_or_gt_of_ne hk with hn | hp
  · right
    have h := signs_of_positive_deriv hd.neg (by change -(gap T c 0) = 0; simp only [hz, neg_zero]) (neg_pos.mpr hn)
    simpa only [Pi.neg_apply, neg_lt_zero, neg_pos] using h
  · exact Or.inl (signs_of_positive_deriv hd hz hp)

end KnotHolonomy.Unknotting.DiagramEquivalence.CrossingGapTransversality



