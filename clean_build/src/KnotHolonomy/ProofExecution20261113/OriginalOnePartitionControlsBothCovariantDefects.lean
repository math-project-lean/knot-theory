import KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCurvatureSuppliesASmoothUnitEquivariantGauge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Raw Smooth D from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCurvatureSuppliesASmoothUnitEquivariantGauge
open private polar_smooth residual from
  KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCurvatureSuppliesASmoothUnitEquivariantGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects

universe u

private def spin (a v : ℍ) := a * v * star a

private theorem unitarity {a : ℍ} (ha : ‖a‖ = 1) : star a * a = 1 ∧ a * star a = 1 := by
  rw [Quaternion.self_mul_star,Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self,ha]
  simp

private theorem spin_norm {a : ℍ} (ha : ‖a‖ = 1) (v : ℍ) : ‖spin a v‖ = ‖v‖ := by
  simp [spin,norm_mul,ha]

private theorem spin_star (a v : ℍ) : star (spin a v) = spin a (star v) := by
  simp only [spin,star_mul,star_star,mul_assoc]

section

variable {K : Representative} {p : Complement K}

private def δ (A B : Raw K) (F : Complement K → ℍ) : Raw K :=
  fun q v => mvfderiv (𝓡 3) F q v + A q v * F q - F q * B q v

private def patch (A : Raw K) (V : Complement K → ℍ) : Raw K :=
  fun q v => star (V q) * (mvfderiv (𝓡 3) V q v + A q v * V q)

private theorem mul_sm {F G : Complement K → ℍ} (hF : Smooth F p) (hG : Smooth G p) :
    Smooth (fun q => F q * G q) p := by
  have h : ContDiff ℝ ∞ (fun z : ℍ × ℍ => z.1 * z.2) :=
    contDiff_fst.mul contDiff_snd
  exact h.contMDiff.contMDiffAt.comp p (hF.prodMk_space hG)

private theorem star_sm {F : Complement K → ℍ} (hF : Smooth F p) :
    Smooth (fun q => star (F q)) p := by
  let L : ℍ →L[ℝ] ℍ := {
    toFun := star
    map_add' := fun a b => star_add a b
    map_smul' := fun r a => Quaternion.star_smul r a
    cont := continuous_star }
  exact L.contMDiffAt.comp p hF

private theorem spin_sm {F G : Complement K → ℍ} (hF : Smooth F p) (hG : Smooth G p) :
    Smooth (fun q => spin (F q) (G q)) p := mul_sm (mul_sm hF hG) (star_sm hF)

private theorem spin_re {a : ℍ} (ha : ‖a‖ = 1) (x : ℍ) : (spin a x).re = x.re := by
  have h (b c : ℍ) : (b*c).re = (c*b).re := by simp only [Quaternion.re_mul]; ring
  rw [spin,h _ (star a),← mul_assoc,(unitarity ha).1,one_mul]

private theorem spin_add (a x y : ℍ) : spin a (x+y) = spin a x + spin a y := by
  simp only [spin,mul_add,add_mul]

private theorem spin_sub (a x y : ℍ) : spin a (x-y) = spin a x - spin a y := by
  simp only [spin,mul_sub,sub_mul]

private theorem spin_smul (a x : ℍ) (r : ℝ) : spin a (r • x) = r • spin a x := by
  simp only [spin,mul_smul_comm,smul_mul_assoc]

private theorem spin_mul (a b x : ℍ) : spin (a*b) x = spin a (spin b x) := by
  simp only [spin,star_mul,mul_assoc]

private theorem unspin {a : ℍ} (ha : ‖a‖ = 1) (x : ℍ) :
    spin (star a) (spin a x) = x := by
  rw [← spin_mul,(unitarity ha).1]
  simp [spin]

private theorem spin_un {a : ℍ} (ha : ‖a‖ = 1) (x : ℍ) :
    spin a (spin (star a) x) = x := by
  rw [← spin_mul,(unitarity ha).2]
  simp [spin]

private theorem mv_mul {F G : Complement K → ℍ} (hF : Smooth F p) (hG : Smooth G p)
    (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (fun q => F q * G q) p v =
      mvfderiv (𝓡 3) F p v * G p + F p * mvfderiv (𝓡 3) G p v := by
  have hf := hF.mdifferentiableAt (by simp)
  have hg := hG.mdifferentiableAt (by simp)
  have hd := (differentiableAt_chart_of_mdifferentiableAt (𝓡 3) hf).hasFDerivAt.mul'
    (differentiableAt_chart_of_mdifferentiableAt (𝓡 3) hg).hasFDerivAt
  let e := extChartAt (𝓡 3) p
  have he : fderiv ℝ (fun x => F (e.symm x) * G (e.symm x)) (e p) v =
      F (e.symm (e p)) * fderiv ℝ (fun x => G (e.symm x)) (e p) v +
      fderiv ℝ (fun x => F (e.symm x)) (e p) v * G (e.symm (e p)) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ => L v) hd.fderiv
  simp only [e,extChartAt_to_inv] at he
  rw [mvfderiv_eq_chart_fderiv (𝓡 3) ((mul_sm hF hG).mdifferentiableAt (by simp)),
    mvfderiv_eq_chart_fderiv (𝓡 3) hf,mvfderiv_eq_chart_fderiv (𝓡 3) hg]
  exact he.trans (add_comm _ _)

private theorem δ_mul (A B C : Raw K) {F G : Complement K → ℍ}
    (hF : Smooth F p) (hG : Smooth G p) (v : TangentSpace (𝓡 3) p) :
    δ A C (fun q => F q * G q) p v =
      δ A B F p v * G p + F p * δ B C G p v := by
  unfold δ
  rw [mv_mul hF hG]
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_assoc]
  abel

private theorem δ_sub (A B : Raw K) {F G : Complement K → ℍ}
    (hF : Smooth F p) (hG : Smooth G p) (v : TangentSpace (𝓡 3) p) :
    δ A B (fun q => F q - G q) p v = δ A B F p v - δ A B G p v := by
  unfold δ
  rw [mvfderiv_fun_sub (hF.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp)),
    _root_.sub_apply]
  simp only [mul_sub,sub_mul]
  abel

private theorem δ_germ (A B : Raw K) {F G : Complement K → ℍ}
    (h : F =ᶠ[𝓝 p] G) (v : TangentSpace (𝓡 3) p) :
    δ A B F p v = δ A B G p v := by
  unfold δ
  rw [mvfderiv_eq_of_eventuallyEq (𝓡 3) h,h.eq_of_nhds]

private theorem δ_patch (A : Raw K) {V : Complement K → ℍ}
    (hV : ‖V p‖ = 1) (v : TangentSpace (𝓡 3) p) :
    δ A (patch A V) V p v = 0 := by
  unfold δ patch
  rw [← mul_assoc,(unitarity hV).2,one_mul,sub_self]

private theorem patch_from_δ (A B : Raw K) (V : Complement K → ℍ)
    (hV : ‖V p‖ = 1) (v : TangentSpace (𝓡 3) p) :
    patch A V p v - B p v = star (V p) * δ A B V p v := by
  unfold δ patch
  rw [mul_sub,← mul_assoc (star (V p)) (V p),(unitarity hV).1,one_mul]

private theorem patch_eq (A B : Raw K) (H U V : Complement K → ℍ)
    (hH : Smooth H p) (hV : Smooth V p) (hu : ‖U p‖ = 1) (hv : ‖V p‖ = 1)
    (he : U =ᶠ[𝓝 p] fun q => H q * V q)
    (v : TangentSpace (𝓡 3) p) (hd : δ A B H p v = 0) :
    patch A U p v = patch B V p v := by
  apply sub_eq_zero.mp
  rw [patch_from_δ _ _ U hu,δ_germ _ _ he,δ_mul A B _ hH hV,hd,
    δ_patch _ hv,zero_mul,mul_zero,add_zero,mul_zero]

/-- Covariance by differentiating X V = V Y. This avoids an inverse derivative. -/
private theorem intertwine (A B : Raw K) (V X Y : Complement K → ℍ)
    (hV : Smooth V p) (hX : Smooth X p) (hY : Smooth Y p) (hv : ‖V p‖ = 1)
    (he : (fun q => X q * V q) =ᶠ[𝓝 p] fun q => V q * Y q)
    (v : TangentSpace (𝓡 3) p) (hd : δ A B V p v = 0) :
    D A X p v = spin (V p) (D B Y p v) := by
  have h := δ_germ A B he v
  rw [δ_mul A A B hX hV,δ_mul A B B hV hY,hd,mul_zero,zero_mul,add_zero,zero_add] at h
  have h' := congrArg (fun z => z * star (V p)) h

  rw [mul_assoc,(unitarity hv).2,mul_one] at h'
  exact h'

private theorem spin_grad (A B : Raw K) {V Y : Complement K → ℍ}
    (hV : Smooth V p) (hY : Smooth Y p) (hv : ∀ᶠ q in 𝓝 p, ‖V q‖ = 1)
    (v : TangentSpace (𝓡 3) p) (hd : δ A B V p v = 0) :
    D A (fun q => spin (V q) (Y q)) p v = spin (V p) (D B Y p v) := by
  refine intertwine A B V (fun q => spin (V q) (Y q)) Y hV (spin_sm hV hY) hY hv.self_of_nhds ?_ v hd
  filter_upwards [hv] with q hq

  rw [spin,mul_assoc _ (star (V q)),(unitarity hq).1,mul_one]

private theorem inv_spin_grad (A B : Raw K) {V X : Complement K → ℍ}
    (hV : Smooth V p) (hX : Smooth X p) (hv : ∀ᶠ q in 𝓝 p, ‖V q‖ = 1)
    (v : TangentSpace (𝓡 3) p) (hd : δ A B V p v = 0) :
    D B (fun q => spin (star (V q)) (X q)) p v = spin (star (V p)) (D A X p v) := by
  have he : (fun q => X q * V q) =ᶠ[𝓝 p] fun q => V q * spin (star (V q)) (X q) := by
    filter_upwards [hv] with q hq

    rw [spin,star_star,← mul_assoc,← mul_assoc,(unitarity hq).2,one_mul]
  rw [intertwine A B V X (fun q => spin (star (V q)) (X q)) hV hX (spin_sm (star_sm hV) hX) hv.self_of_nhds he v hd,
    unspin hv.self_of_nhds]

private theorem normalize_smooth {N : Complement K → ℍ} (hn : Smooth N p) (h0 : N p ≠ 0) :
    Smooth (fun q => normalize (N q)) p :=
  (polar_smooth id (N p) contDiffAt_id h0).contMDiffAt.comp p hn

private theorem normalize_bound (A B : Raw K) (N : Complement K → ℍ) (hN : Smooth N p)
    (h0 : N p ≠ 0) (v : TangentSpace (𝓡 3) p)
    (ha : (A p v).re = 0) (hb : (B p v).re = 0) :
    ‖N p‖ * ‖patch A (fun q => normalize (N q)) p v - B p v‖ ≤ ‖δ A B N p v‖ := by
  let V := fun q => normalize (N q)
  have hu : ‖V p‖ = 1 := norm_normalize h0
  have hf := hN.mdifferentiableAt (by simp)
  rw [patch_from_δ A B V hu,norm_mul,norm_star,hu,one_mul]
  unfold δ
  rw [mvfderiv_eq_chart_fderiv (𝓡 3) ((normalize_smooth hN h0).mdifferentiableAt (by simp)),
    mvfderiv_eq_chart_fderiv (𝓡 3) hf]
  have hr := residual (fun x => N ((extChartAt (𝓡 3) p).symm x)) (extChartAt (𝓡 3) p p)
    (differentiableAt_chart_of_mdifferentiableAt (𝓡 3) hf)
    (by simpa only [extChartAt_to_inv] using h0) v (B p v) (A p v) hb ha
  simp only [extChartAt_to_inv] at hr
  exact hr

end

variable {K : Representative} {I : Type u}

private structure Partition (K : Representative) (I : Type u) [Fintype I] where
  U : I → Set (Complement K)
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ p, ∃ i, p ∈ U i
  χ : I → Complement K → ℝ
  sm : ∀ i p, Smooth (χ i) p
  nn : ∀ i p, 0 ≤ χ i p
  mass : ∀ p, ∑ i, χ i p = 1
  supported : ∀ i p, p ∉ U i → χ i =ᶠ[𝓝 p] fun _ => (0 : ℝ)

private theorem spinL (a : ℍ) : ∃ L : ℍ →ₗ[ℝ] ℍ, ∀ z, L z = spin a z := by
  let L : ℍ →ₗ[ℝ] ℍ := {
    toFun := spin a
    map_add' := spin_add a
    map_smul' := fun r x => spin_smul a x r }
  exact ⟨L, fun _ => rfl⟩

private theorem sum_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : I → Complement K → E) (s : Finset I) {p : Complement K} (h : ∀ j, Smooth (f j) p) :
    Smooth (fun q => ∑ j ∈ s, f j q) p ∧ ∀ v,
      mvfderiv (𝓡 3) (fun q => ∑ j ∈ s, f j q) p v =
        ∑ j ∈ s, mvfderiv (𝓡 3) (f j) p v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      refine ⟨contMDiffAt_const,?_⟩
      intro v
      rw [mvfderiv_const, _root_.zero_apply]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(h i).add ih.1,?_⟩
      intro v
      rw [mvfderiv_fun_add ((h i).mdifferentiableAt (by simp))
        (ih.1.mdifferentiableAt (by simp)),_root_.add_apply,ih.2]

private theorem scale_rule (A B : Raw K) {p : Complement K}
    {c : Complement K → ℝ} {f : Complement K → ℍ} (hc : Smooth c p)
    (hf : Smooth f p ∨ c =ᶠ[𝓝 p] fun _ => (0 : ℝ)) :
    Smooth (fun q => c q • f q) p ∧ ∀ v, δ A B (fun q => c q • f q) p v =
      mvfderiv (𝓡 3) c p v • f p + c p • δ A B f p v := by
  rcases hf with h|h
  · refine ⟨hc.smul h,?_⟩
    intro v
    unfold δ
    rw [mvfderiv_fun_smul (hc.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp))]
    simp only [_root_.add_apply,_root_.smul_apply,
      ContinuousLinearMap.smulRight_apply,mul_smul_comm,smul_mul_assoc,smul_sub,smul_add]
    abel
  · have he : (fun q => c q • f q) =ᶠ[𝓝 p] fun _ => (0 : ℍ) := by
      filter_upwards [h] with q hq
      rw [hq,zero_smul]
    refine ⟨contMDiffAt_const.congr_of_eventuallyEq he,?_⟩
    intro v
    rw [δ_germ _ _ he,mvfderiv_eq_of_eventuallyEq (𝓡 3) h,h.eq_of_nhds]
    simp [δ,mvfderiv_const]

namespace Partition

variable [Fintype I] (P : Partition K I) {p : Complement K}

private def mix (F : I → Complement K → ℍ) (q : Complement K) := ∑ j, P.χ j q • F j q
private def cost (q : Complement K) (v : TangentSpace (𝓡 3) q) :=
  ∑ j, ‖mvfderiv (𝓡 3) (P.χ j) q v‖

private theorem off (i : I) (hi : p ∉ P.U i) (v : TangentSpace (𝓡 3) p) :
    P.χ i p = 0 ∧ mvfderiv (𝓡 3) (P.χ i) p v = 0 := by
  have he := P.supported i p hi
  refine ⟨he.eq_of_nhds,?_⟩
  rw [mvfderiv_eq_of_eventuallyEq (𝓡 3) he,mvfderiv_const, _root_.zero_apply]

private theorem diff_mass (v : TangentSpace (𝓡 3) p) :
    ∑ j, mvfderiv (𝓡 3) (P.χ j) p v = 0 := by
  rw [← (sum_smooth P.χ Finset.univ (fun j => P.sm j p)).2 v,
    show (fun q => ∑ j, P.χ j q) = fun _ => (1 : ℝ) from funext P.mass,mvfderiv_const, _root_.zero_apply]

private theorem mix_affine (F G : I → Complement K → ℍ) (x : ℍ) (L : ℍ →ₗ[ℝ] ℍ)
    (h : ∀ j, p ∈ P.U j → F j p = x + L (G j p)) :
    P.mix F p = x + L (P.mix G p) := by
  calc
    _ = ∑ j, P.χ j p • (x + L (G j p)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p ∈ P.U j
      · rw [h j hj]
      · simp [(P.supported j p hj).eq_of_nhds]
    _ = _ := by
      simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,P.mass,one_smul,
        mix,map_sum,map_smul]

private theorem mix_pure (F : I → Complement K → ℍ)
    (h : ∀ j, p ∈ P.U j → (F j p).re = 0) :
    (P.mix F p).re = 0 := by
  let L : ℍ →ₗ[ℝ] ℝ := {
    toFun := fun x => x.re
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  change L (P.mix F p) = 0
  unfold mix
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : p ∈ P.U j
  · change (P.χ j p • F j p).re = 0
    rw [Quaternion.re_smul,h j hj,smul_zero]
  · simp [(P.supported j p hj).eq_of_nhds]

private theorem mix_close (F : I → Complement K → ℍ) (z : ℍ) (d : ℝ)
    (h : ∀ j, p ∈ P.U j → ‖F j p - z‖ ≤ d) :
    ‖P.mix F p - z‖ ≤ d := by
  have he : P.mix F p - z = ∑ j, P.χ j p • (F j p - z) := by
    simp only [mix,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,P.mass,one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, P.χ j p * d := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : p ∈ P.U j
      · rw [norm_smul,Real.norm_of_nonneg (P.nn j p)]
        exact mul_le_mul_of_nonneg_left (h j hj) (P.nn j p)
      · simp [(P.supported j p hj).eq_of_nhds]
    _ = d := by rw [← Finset.sum_mul,P.mass,one_mul]

private theorem mix_rule (A B : Raw K) (F : I → Complement K → ℍ) (z : ℍ)
    (hF : ∀ j, p ∈ P.U j → Smooth (F j) p) :
    Smooth (P.mix F) p ∧ ∀ v, δ A B (P.mix F) p v =
      ∑ j, (mvfderiv (𝓡 3) (P.χ j) p v • (F j p - z) +
        P.χ j p • δ A B (F j) p v) := by
  let G := fun j q => P.χ j q • F j q
  have hs (j : I) : Smooth (G j) p ∧ ∀ v, δ A B (G j) p v =
      mvfderiv (𝓡 3) (P.χ j) p v • F j p + P.χ j p • δ A B (F j) p v := by
    apply scale_rule A B (f := F j) (P.sm j p)
    by_cases hj : p ∈ P.U j
    · exact Or.inl (hF j hj)
    · exact Or.inr (P.supported j p hj)
  have h := sum_smooth G Finset.univ (fun j => (hs j).1)
  refine ⟨h.1,?_⟩
  intro v
  calc
    _ = ∑ j, δ A B (G j) p v := by
      change δ A B (fun q => ∑ j, G j q) p v = _
      unfold δ
      rw [h.2 v]
      simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    _ = _ := by
      have hh (j : I) := (hs j).2 v
      simp only [hh,smul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        ← Finset.sum_smul,P.diff_mass,zero_smul,sub_zero]

private theorem mix_estimate (A B : Raw K) (F : I → Complement K → ℍ)
    (z : ℍ) (d M : ℝ) (v : TangentSpace (𝓡 3) p)
    (h : ∀ j, p ∈ P.U j → Smooth (F j) p ∧
      ‖F j p - z‖ ≤ d ∧ ‖δ A B (F j) p v‖ ≤ M) :
    ‖δ A B (P.mix F) p v‖ ≤ P.cost p v * d + M := by
  rw [(P.mix_rule A B F z (fun j hj => (h j hj).1)).2 v]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, (‖mvfderiv (𝓡 3) (P.χ j) p v‖ * d + P.χ j p * M) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : p ∈ P.U j
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (P.nn j p)]
        exact add_le_add (mul_le_mul_of_nonneg_left (h j hj).2.1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (h j hj).2.2 (P.nn j p))
      · simp [(P.off j hj v).1,(P.off j hj v).2]
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,P.mass,one_mul,cost]

end Partition

theorem partition_covariant_bound :
    ∀ {K : Representative} {I : Type u} [Fintype I]
      (U : I → Set (Complement K)) (χ : I → Complement K → ℝ),
      (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
      (∀ i p, Smooth (χ i) p) → (∀ i p, 0 ≤ χ i p) →
      (∀ p, ∑ i, χ i p = 1) →
      (∀ i p, p ∉ U i → χ i =ᶠ[𝓝 p] fun _ => (0 : ℝ)) →
      ∀ (p : Complement K) (A B : Raw K) (F : I → Complement K → ℍ) (z : ℍ),
      let N := fun q => ∑ j, χ j q • F j q
      let E := fun (f : Complement K → ℍ) (v : TangentSpace (𝓡 3) p) =>
        mvfderiv (𝓡 3) f p v + A p v * f p - f p * B p v
      ((∀ j, p ∈ U j → Smooth (F j) p) →
        Smooth N p ∧ ∀ v, E N v = ∑ j,
          (mvfderiv (𝓡 3) (χ j) p v • (F j p - z) + χ j p • E (F j) v)) ∧
      ∀ (d M : ℝ) (v : TangentSpace (𝓡 3) p),
        (∀ j, p ∈ U j → Smooth (F j) p ∧ ‖F j p - z‖ ≤ d ∧ ‖E (F j) v‖ ≤ M) →
        ‖E N v‖ ≤ (∑ j, ‖mvfderiv (𝓡 3) (χ j) p v‖) * d + M := by
  intro K I inst U χ ho hcov hs hn hm hsup p A B F z N E
  let P : Partition K I := ⟨U,ho,hcov,χ,hs,hn,hm,hsup⟩
  exact ⟨P.mix_rule A B F z, P.mix_estimate A B F z⟩

private theorem checkedExpected :
  ∀ {K : Representative} {I : Type u} [Fintype I]
      (U : I → Set (Complement K)) (χ : I → Complement K → ℝ),
      (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
      (∀ i p, Smooth (χ i) p) → (∀ i p, 0 ≤ χ i p) →
      (∀ p, ∑ i, χ i p = 1) →
      (∀ i p, p ∉ U i → χ i =ᶠ[𝓝 p] fun _ => (0 : ℝ)) →
      ∀ (p : Complement K) (A B : Raw K) (F : I → Complement K → ℍ) (z : ℍ),
      let N := fun q => ∑ j, χ j q • F j q
      let E := fun (f : Complement K → ℍ) (v : TangentSpace (𝓡 3) p) =>
        mvfderiv (𝓡 3) f p v + A p v * f p - f p * B p v
      ((∀ j, p ∈ U j → Smooth (F j) p) →
        Smooth N p ∧ ∀ v, E N v = ∑ j,
          (mvfderiv (𝓡 3) (χ j) p v • (F j p - z) + χ j p • E (F j) v)) ∧
      ∀ (d M : ℝ) (v : TangentSpace (𝓡 3) p),
        (∀ j, p ∈ U j → Smooth (F j) p ∧ ‖F j p - z‖ ≤ d ∧ ‖E (F j) v‖ ≤ M) →
        ‖E N v‖ ≤ (∑ j, ‖mvfderiv (𝓡 3) (χ j) p v‖) * d + M := partition_covariant_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
