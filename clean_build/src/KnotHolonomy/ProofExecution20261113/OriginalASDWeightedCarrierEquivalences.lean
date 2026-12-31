import KnotHolonomy.ProofExecution20261113.OriginalTwoEndWeightedASDOperator
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences
universe u v w z

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY15:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY15_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem rescale_eLpNorm {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → ℝ) (hφ : Measurable φ) (hp : ∀ x, 0 < φ x)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => φ x • f x) 2 (μ.withDensity (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2))) =
      eLpNorm f 2 μ := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2))
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hmeas : AEStronglyMeasurable (fun x => φ x • f x) ν :=
    (hφ.aestronglyMeasurable.mono_ac hνμ).smul (hf.mono_ac hνμ)
  have hρ : Measurable (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2)) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable μ hρ
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal ((φ x)⁻¹ ^ 2) * ‖φ x • f x‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ (2 : ℝ)
  have hcancel : ENNReal.ofReal ((φ x)⁻¹ ^ 2) * (ENNReal.ofReal ‖φ x‖) ^ 2 = 1 := by
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    simp [Real.norm_eq_abs,abs_of_pos (hp x),inv_pow,(hp x).ne']
  rw [enorm_smul, ← ofReal_norm, ENNReal.rpow_two, ENNReal.rpow_two, mul_pow,
    ← mul_assoc, hcancel, one_mul]

private theorem rescale_memLp {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → ℝ) (hφ : Measurable φ) (hp : ∀ x, 0 < φ x)
    {f : E → F} (hf : MemLp f 2 μ) :
    MemLp (fun x => φ x • f x) 2 (μ.withDensity (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2))) := by
  have he := rescale_eLpNorm μ φ hφ hp hf.aestronglyMeasurable
  change eLpNorm (fun x => φ x • f x) 2 (μ.withDensity (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2))) < (⊤ : ℝ≥0∞)
  rw [he]
  exact hf.eLpNorm_lt_top

private theorem rescale_restore_measure {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (φ : E → ℝ) (hφ : Measurable φ) (hp : ∀ x, 0 < φ x) :
    (μ.withDensity (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2))).withDensity
      (fun x => ENNReal.ofReal (((φ x)⁻¹)⁻¹ ^ 2)) = μ := by
  have hρ : Measurable (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2)) := by fun_prop
  have hInv : (fun x => ENNReal.ofReal (((φ x)⁻¹)⁻¹ ^ 2)) =
      fun x => (ENNReal.ofReal ((φ x)⁻¹ ^ 2))⁻¹ := by
    funext x
    simp only [inv_inv,inv_pow,ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (hp x))]
  rw [hInv]
  exact withDensity_inv_same hρ
    (Eventually.of_forall fun x => ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos (inv_pos.mpr (hp x))))
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)

private theorem rescale_norm {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → ℝ) (hφ : Measurable φ) (hp : ∀ x, 0 < φ x)
    {f : E → F} (hf : MemLp f 2 μ)
    (hw : MemLp (fun x => φ x • f x) 2 (μ.withDensity (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2)))) :
    ‖hw.toLp (fun x => φ x • f x)‖ = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp,Lp.norm_toLp,rescale_eLpNorm μ φ hφ hp hf.aestronglyMeasurable]

private theorem bounded_mul_norm {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E → ℝ} (ha : Measurable a) {D : ℝ} (hD : ∀ x, |a x| ≤ D)
    {u : E → F} (hu : MemLp u 2 μ) :
    ∃ h : MemLp (fun x => a x • u x) 2 μ,
      ‖h.toLp (fun x => a x • u x)‖ ≤ D * ‖hu.toLp u‖ := by
  have hp (x : E) : ‖a x • u x‖ ≤ D * ‖u x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)
  have h : MemLp (fun x => a x • u x) 2 μ := hu.of_le_mul (ha.aestronglyMeasurable.smul hu.aestronglyMeasurable) (Eventually.of_forall hp)
  refine ⟨h,Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [h.coeFn_toLp,hu.coeFn_toLp] with x hx hy
  rw [hx,hy]
  exact hp x


run_cmd recordBoundary "AGY15_DECL_0_BEGIN"

 theorem two_end_weighted_l2_rescaling_is_actual_linear_isometry :
  ∀ (E : Type u) [MeasurableSpace E] (μ : Measure E)
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → ℝ), Measurable φ → (∀ x, 0 < φ x) →
    let ν := μ.withDensity (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2));
    let L := Lp F 2 μ;
    let Lw := Lp F 2 ν;
    ν ≪ μ ∧ μ ≪ ν ∧
      ∃ M : L ≃ₗᵢ[ℝ] Lw,
        (∀ u : L, (fun x => (M u) x) =ᵐ[ν] fun x => φ x • u x) ∧
        (∀ u : Lw, (fun x => (M.symm u) x) =ᵐ[μ] fun x => (φ x)⁻¹ • u x)
 := by
  intro E mE μ F iF sF φ hφ hp ν L Lw
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hρ : Measurable (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2)) := by fun_prop
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous' hρ.aemeasurable
    (Eventually.of_forall fun x => ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos (inv_pos.mpr (hp x))))
  let m : L → Lw := fun u => (rescale_memLp μ φ hφ hp (Lp.memLp u)).toLp (fun x => φ x • u x)
  have hm (u : L) : (fun x => (m u) x) =ᵐ[ν] fun x => φ x • u x :=
    (rescale_memLp μ φ hφ hp (Lp.memLp u)).coeFn_toLp
  let fwd : L →ₗᵢ[ℝ] Lw := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hm (u+v),hm u,hm v,Lp.coeFn_add (m u) (m v),
        hνμ.ae_eq (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
      change m (u+v) x = (m u + m v) x
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h4,h5,h2,h3,smul_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hm (c • u),hm u,Lp.coeFn_smul c (m u),
        hνμ.ae_eq (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
      change m (c • u) x = (c • m u) x
      simp only [Pi.smul_apply] at h3 h4
      rw [h1,h3,h4,h2,smul_smul,smul_smul,mul_comm]
    norm_map' := by
      intro u
      change ‖(rescale_memLp μ φ hφ hp (Lp.memLp u)).toLp (fun x => φ x • u x)‖ = ‖u‖
      rw [Lp.norm_toLp,rescale_eLpNorm μ φ hφ hp (Lp.aestronglyMeasurable u)]
      exact (Lp.norm_def u).symm }
  have hsurj : Function.Surjective fwd := by
    intro u
    have hrestore := rescale_restore_measure μ φ hφ hp
    have hq : MemLp (fun x => (φ x)⁻¹ • u x) 2 μ := by
      have he := rescale_memLp ν (fun x => (φ x)⁻¹) hφ.inv (fun x => inv_pos.mpr (hp x)) (Lp.memLp u)
      rw [hrestore] at he
      exact he
    refine ⟨hq.toLp _,?_⟩
    apply Lp.ext
    filter_upwards [hm (hq.toLp _),hνμ.ae_eq hq.coeFn_toLp] with x h1 h2
    change m (hq.toLp _) x = u x
    rw [h1,h2,smul_smul,mul_inv_cancel₀ (hp x).ne',one_smul]
  let M := LinearIsometryEquiv.ofSurjective fwd hsurj
  refine ⟨hνμ,hμν,M,hm,?_⟩
  intro u
  have he := hm (M.symm u)
  change (fun x => (M (M.symm u)) x) =ᵐ[ν] fun x => φ x • (M.symm u) x at he
  rw [M.apply_symm_apply] at he
  filter_upwards [hμν.ae_eq he] with x hx
  rw [hx,smul_smul,inv_mul_cancel₀ (hp x).ne',one_smul]


run_cmd recordBoundary "AGY15_DECL_1_BEGIN"

 theorem physical_first_order_graph_rescaling_is_actual_closed_isometric_transport :
  ∀ (E : Type u) [MeasurableSpace E] (μ : Measure E)
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → ℝ), Measurable φ → (∀ x, 0 < φ x) →
    let ν := μ.withDensity (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2));
    let L := Lp F 2 μ;
    let Lw := Lp F 2 ν;
    let J := WithLp 2 (L × PiLp 2 (fun _ : Fin 4 => L));
    let Jw := WithLp 2 (Lw × PiLp 2 (fun _ : Fin 4 => Lw));
    ∀ (S : Submodule ℝ J), IsClosed (S : Set J) →
      ∃ M : J ≃ₗᵢ[ℝ] Jw,
        (∀ u : J, (fun x => (WithLp.ofLp (M u)).1 x) =ᵐ[ν]
          fun x => φ x • (WithLp.ofLp u).1 x) ∧
        (∀ (u : J) (i : Fin 4), (fun x => (WithLp.ofLp (M u)).2 i x) =ᵐ[ν]
          fun x => φ x • (WithLp.ofLp u).2 i x) ∧
        (∀ u : Jw, (fun x => (WithLp.ofLp (M.symm u)).1 x) =ᵐ[μ]
          fun x => (φ x)⁻¹ • (WithLp.ofLp u).1 x) ∧
        (∀ (u : Jw) (i : Fin 4), (fun x => (WithLp.ofLp (M.symm u)).2 i x) =ᵐ[μ]
          fun x => (φ x)⁻¹ • (WithLp.ofLp u).2 i x) ∧
        let Sw := S.map M.toLinearEquiv.toLinearMap;
        IsClosed (Sw : Set Jw) ∧
        ∃ R : S ≃ₗᵢ[ℝ] Sw, (∀ u : S, (R u).1 = M u.1) ∧
          (∀ v : Sw, (R.symm v).1 = M.symm v.1)
 := by
  intro E mE μ F iF sF φ hφ hp ν L Lw J Jw S hS
  obtain ⟨hνμ,hμν,m,hm,hmInv⟩ := two_end_weighted_l2_rescaling_is_actual_linear_isometry E μ F φ hφ hp
  let d := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 4 => m)
  let M : J ≃ₗᵢ[ℝ] Jw := LinearIsometryEquiv.withLpProdCongr 2 m d
  refine ⟨M,?_,?_,?_,?_,?_⟩
  · intro u
    exact hm (WithLp.ofLp u).1
  · intro u i
    exact hm ((WithLp.ofLp u).2 i)
  · intro u
    exact hmInv (WithLp.ofLp u).1
  · intro u i
    exact hmInv ((WithLp.ofLp u).2 i)
  · intro Sw
    have hclosed : IsClosed (Sw : Set Jw) := M.toHomeomorph.isClosedMap _ hS
    let R : S ≃ₗᵢ[ℝ] Sw := LinearIsometryEquiv.submoduleMap S M
    refine ⟨hclosed,R,fun u => rfl,?_⟩
    intro v
    apply M.injective
    change (R (R.symm v)).1 = M (M.symm v.1)
    rw [R.apply_symm_apply,M.apply_symm_apply]


run_cmd recordBoundary "AGY15_DECL_2_BEGIN"

 theorem same_weight_rescaling_has_concrete_ordered_smooth_derivatives_and_norms :
  let E := EuclideanSpace ℝ (Fin 4);
  let d := fun (i : Fin 4) => EuclideanSpace.single i (1 : ℝ);
  ∀ (μ : Measure E) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → ℝ), ContDiff ℝ ∞ φ → (∀ x, 0 < φ x) →
    let ν := μ.withDensity (fun x => ENNReal.ofReal ((φ x)⁻¹ ^ 2));
    let a := fun (i : Fin 4) x => fderiv ℝ φ x (d i) / φ x;
    ∀ (D : ℝ), 0 ≤ D → (∀ i x, |a i x| ≤ D) →
      ∀ (u : E → F) (hu : MemLp u 2 μ)
        (hg : ∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (d i)) 2 μ),
        ContDiff ℝ ∞ u →
        let v := fun x => φ x • u x;
        let gu := fun (i : Fin 4) x => fderiv ℝ u x (d i);
        let gv := fun (i : Fin 4) x => fderiv ℝ v x (d i);
        ∃ (hv : MemLp v 2 ν) (hg' : ∀ i : Fin 4, MemLp (gv i) 2 ν),
          (∀ i x, gv i x = φ x • (gu i x + a i x • u x)) ∧
          ‖hv.toLp v‖ = ‖hu.toLp u‖ ∧
          (∀ i, ‖(hg' i).toLp (gv i)‖ ≤ ‖(hg i).toLp (gu i)‖ + D * ‖hu.toLp u‖) ∧
          (∀ i, ‖(hg i).toLp (gu i)‖ ≤ ‖(hg' i).toLp (gv i)‖ + D * ‖hv.toLp v‖)
 := by
  intro E d μ F iF sF φ hφ hp ν a D hD ha u hu hg hsu v gu gv
  have hφm : Measurable φ := hφ.continuous.measurable
  have ham (i : Fin 4) : Measurable (a i) := by
    have hc : Continuous (a i) :=
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).div hφ.continuous
        (fun x => (hp x).ne'))
    exact hc.measurable
  have hformula (i : Fin 4) (x : E) : gv i x = φ x • (gu i x + a i x • u x) := by
    have hprod : fderiv ℝ (fun y => φ y • u y) x (d i) =
        φ x • fderiv ℝ u x (d i) + fderiv ℝ φ x (d i) • u x := by
      rw [fderiv_fun_smul ((hφ.differentiable (by simp)) x) ((hsu.differentiable (by simp)) x)]
      rfl
    change fderiv ℝ (fun y => φ y • u y) x (d i) = _
    rw [hprod,smul_add,smul_smul]
    congr 1
    dsimp only [a]
    congr 1
    field_simp [(hp x).ne']
  have hcoef (i : Fin 4) : ∃ hm : MemLp (fun x => a i x • u x) 2 μ,
      ‖hm.toLp (fun x => a i x • u x)‖ ≤ D * ‖hu.toLp u‖ :=
    bounded_mul_norm (ham i) (ha i) hu
  choose hc hcn using hcoef
  let j := fun (i : Fin 4) x => gu i x + a i x • u x
  have hj (i : Fin 4) : MemLp (j i) 2 μ := (hg i).add (hc i)
  have hv : MemLp v 2 ν := rescale_memLp μ φ hφm hp hu
  have hgv (i : Fin 4) : MemLp (gv i) 2 ν := by
    change eLpNorm (gv i) 2 ν < (⊤ : ℝ≥0∞)
    rw [eLpNorm_congr_ae (Eventually.of_forall (hformula i))]
    exact (rescale_memLp μ φ hφm hp (hj i)).eLpNorm_lt_top
  have hvN : ‖hv.toLp v‖ = ‖hu.toLp u‖ := rescale_norm μ φ hφm hp hu hv
  have hjN (i : Fin 4) : ‖(hgv i).toLp (gv i)‖ = ‖(hj i).toLp (j i)‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp]
    congr 1
    rw [eLpNorm_congr_ae (Eventually.of_forall (hformula i))]
    exact rescale_eLpNorm μ φ hφm hp (hj i).aestronglyMeasurable
  have hjLp (i : Fin 4) : (hj i).toLp (j i) = (hg i).toLp (gu i) + (hc i).toLp (fun x => a i x • u x) :=
    (hg i).toLp_add (hc i)
  refine ⟨hv,hgv,hformula,hvN,?_,?_⟩
  · intro i
    rw [hjN,hjLp]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hcn i))
  · intro i
    rw [hvN,hjN,hjLp]
    have he := norm_le_norm_add_norm_sub
      ((hg i).toLp (gu i) + (hc i).toLp (fun x => a i x • u x)) ((hg i).toLp (gu i))
    simp only [add_sub_cancel_left] at he
    exact he.trans (add_le_add le_rfl (hcn i))




run_cmd recordBoundary "AGY15_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences
